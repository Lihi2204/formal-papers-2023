module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hilbert-Space Gradient Flows, Ginzburg--Landau Energy, and Mobility Operators

This module formalizes the continuous Hilbert-space gradient-flow framework, Grönwall trajectory
uniqueness under one-sided Lipschitz gradients, the quartic double-well bulk potential, the
Ginzburg--Landau free energy and chemical-potential variational structure on periodic tori, and the
Allen--Cahn ($L^2$) and Cahn--Hilliard ($H^{-1}$) mobility operators from Sections 1, 2, and 4.1 of
Dianming Hou, Lili Ju, and Zhonghua Qiao, *Energy-Dissipative Spectral Renormalization Exponential
Integrator Method for Gradient Flow Problems* (`arXiv:2310.00824`,
`ETD-TDSR.tex`).

## Main declarations

* **Abstract Hilbert-space gradient flows and Grönwall uniqueness**:
  * `IsGradientFlowOn`, `isGradientFlowOn_def`, `isGradientFlowOn_iff`, `IsGradientFlowOn.mono`:
    gradient-flow trajectory predicate $\phi'(t) = -\mathrm{grad}_H E[\phi(t)]$.
  * `HasVariationalGradOn`, `hasVariationalGradOn_def`, `hasVariationalGradOn_iff`,
    `hasVariationalGradOn_of_hasFDerivAt_on`, `hasVariationalGradOn_of_hasFDerivAt`:
    variational chain-rule compatibility and Fréchet Riesz-gradient bridge.
  * `hasDerivAt_energy_of_isGradientFlowOn`, `deriv_energy_eq_neg_norm_sq_of_isGradientFlowOn`,
    `deriv_energy_nonpos_of_isGradientFlowOn`, `energy_le_of_hasDerivAt_neg_norm_sq`,
    `energy_le_of_isGradientFlowOn`:
    instantaneous energy dissipation law $\frac{d}{dt} E[\phi(t)] = -\|\mathrm{grad}_H E[\phi]\|_H^2
    \le 0$ and monotone energy decay over compact intervals.
  * `gradientFlow_unique_of_oneSidedLipschitz`, `gradientFlow_unique_of_lipschitzWith`:
    callback-free Grönwall uniqueness of Hilbert gradient-flow trajectories under one-sided
    Lipschitz (or metric Lipschitz) bounds on $\mathrm{grad}_H E$.
* **Double-well potential, Ginzburg--Landau energy, chemical potential, and mobilities**:
  * `doubleWellPotential`, `doubleWellDeriv`, `doubleWellPotential_nonneg`,
    `doubleWellPotential_eq_zero_iff`, `doubleWellPotential_hasDerivAt`:
    quartic double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ and bulk derivative
    $f(u) = u(u^2 - 1)$.
  * `ginzburgLandauEnergy`, `ginzburgLandauEnergy_lower_bound`, `ginzburgLandauEnergy_add_pot`,
    `integrable_quad_bulk_periodicBoxMeasure`, `ginzburgLandauEnergy_quad_pot`,
    `ginzburgLandauEnergy_unit_quad_eq_half_norm_sq`:
    Ginzburg--Landau energy $E[\phi] = \frac{\varepsilon^2}{2}\int |\nabla\phi|^2 + \int F(\phi)$
    with explicit integrability guards and quadratic-potential identities.
  * `chemicalPotentialL2`, `inner_chemicalPotentialL2_toL2`, `linearStabilization_splitting`:
    chemical potential $\mu = -\varepsilon^2 \Delta \phi + f(\phi)$, exact $L^2$ variational
    pairing with $\nabla$, and linear stabilization $(\varepsilon^2 \Delta - s)\phi -
    (f(\phi) - s\phi) = -\mu$.
  * `MobilityKind`, `mobilityAction`, `inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy`,
    `inner_toL2_mobilityAction_nonpos`, `periodicHMinusOneInner_periodicLaplacianL_self`,
    `periodicMean_toL2_periodicLaplacianL`, `integral_periodicLaplacianL_eq_zero`,
    `integral_eq_of_cahnHilliard_trajectory`, `periodicMean_eq_of_cahnHilliard_trajectory`:
    $L^2$ and $H^{-1}$ mobility operators $\mathcal{G}_H \in \{-I, \Delta\}$, Dirichlet dissipation,
    exact $H^{-1}$ norm identity $\|\Delta \mu\|_{H^{-1}}^2 = \|\nabla \mu\|_{L^2}^2$, and
    continuous Cahn--Hilliard mass conservation.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 1, `\label{EDlaw}` (lines 59--72):
    `IsGradientFlowOn`, `HasVariationalGradOn`, `hasVariationalGradOn_of_hasFDerivAt`,
    `hasDerivAt_energy_of_isGradientFlowOn`, `deriv_energy_nonpos_of_isGradientFlowOn`,
    `energy_le_of_isGradientFlowOn`, `gradientFlow_unique_of_oneSidedLipschitz`.
  * Section 2 & Section 4.1,
    `\label{ex2}` (lines 91--116, 140--143, 584--595):
    `doubleWellPotential`, `doubleWellDeriv`, `doubleWellPotential_hasDerivAt`,
    `ginzburgLandauEnergy`, `chemicalPotentialL2`, `inner_chemicalPotentialL2_toL2`,
    `linearStabilization_splitting`, `MobilityKind`, `mobilityAction`,
    `inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy`,
    `periodicHMinusOneInner_periodicLaplacianL_self`, `periodicMean_eq_of_cahnHilliard_trajectory`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Abstract Hilbert-Space Gradient Flows and Grönwall Uniqueness -/

section GradientFlowDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Trajectory `φ : ℝ → H` evolves by the gradient flow `φ'(t) = -gradE(φ(t))` on `I ⊆ ℝ`. -/
def IsGradientFlowOn (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt φ (-gradE (φ t)) t

/-- Definitional unfolding of `IsGradientFlowOn`. -/
theorem isGradientFlowOn_def (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) :
    IsGradientFlowOn gradE φ I = ∀ t ∈ I, HasDerivAt φ (-gradE (φ t)) t := by rfl

@[simp, grind =]
theorem isGradientFlowOn_iff (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) :
    IsGradientFlowOn gradE φ I ↔ ∀ t ∈ I, HasDerivAt φ (-gradE (φ t)) t := by rfl

/-- Restriction of `IsGradientFlowOn` to a smaller time set `I ⊆ J`. -/
theorem IsGradientFlowOn.mono {gradE : H → H} {φ : ℝ → H} {I J : Set ℝ}
    (h : IsGradientFlowOn gradE φ J) (hIJ : I ⊆ J) :
    IsGradientFlowOn gradE φ I :=
  fun t ht ↦ h t (hIJ ht)

end GradientFlowDefs

section GradientFlowEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational chain-rule compatibility of an energy functional `E : H → ℝ` and its Hilbert
gradient `gradE : H → H` along a trajectory `φ : ℝ → H` on `I ⊆ ℝ`: whenever `φ` has time
derivative `v` at `t ∈ I`, `E ∘ φ` has time derivative `⟪gradE (φ t), v⟫_ℝ` at `t`. -/
def HasVariationalGradOn (E : H → ℝ) (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ v : H, HasDerivAt φ v t → HasDerivAt (E ∘ φ) ⟪gradE (φ t), v⟫_ℝ t

/-- Definitional unfolding of `HasVariationalGradOn`. -/
theorem hasVariationalGradOn_def (E : H → ℝ) (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) :
    HasVariationalGradOn E gradE φ I =
      ∀ t ∈ I, ∀ v : H, HasDerivAt φ v t → HasDerivAt (E ∘ φ) ⟪gradE (φ t), v⟫_ℝ t := by rfl

@[simp, grind =]
theorem hasVariationalGradOn_iff (E : H → ℝ) (gradE : H → H) (φ : ℝ → H) (I : Set ℝ) :
    HasVariationalGradOn E gradE φ I ↔
      ∀ t ∈ I, ∀ v : H, HasDerivAt φ v t → HasDerivAt (E ∘ φ) ⟪gradE (φ t), v⟫_ℝ t := by rfl

/-- Pointwise Fréchet differentiability `HasFDerivAt E (innerSL ℝ (gradE (φ t))) (φ t)` along
`t ∈ I` implies `HasVariationalGradOn E gradE φ I`. -/
theorem hasVariationalGradOn_of_hasFDerivAt_on {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {I : Set ℝ} (hE : ∀ t ∈ I, HasFDerivAt E (innerSL ℝ (gradE (φ t))) (φ t)) :
    HasVariationalGradOn E gradE φ I :=
  fun t ht v hφ ↦ by simpa only [innerSL_apply_apply] using (hE t ht).comp_hasDerivAt t hφ

/-- Global Fréchet Riesz differentiability `∀ u, HasFDerivAt E (innerSL ℝ (gradE u)) u` implies
`HasVariationalGradOn E gradE φ I` for every trajectory `φ : ℝ → H` and time set `I ⊆ ℝ`. -/
theorem hasVariationalGradOn_of_hasFDerivAt {E : H → ℝ} {gradE : H → H}
    (hE : ∀ u, HasFDerivAt E (innerSL ℝ (gradE u)) u) (φ : ℝ → H) (I : Set ℝ) :
    HasVariationalGradOn E gradE φ I :=
  hasVariationalGradOn_of_hasFDerivAt_on fun t _ ↦ hE (φ t)

/-- **Continuous energy dissipation law**: along any trajectory `φ` satisfying
`IsGradientFlowOn gradE φ I` and `HasVariationalGradOn E gradE φ I`, the composite energy `E ∘ φ`
is differentiable at every `t ∈ I` with derivative `-‖gradE (φ t)‖ ^ 2`. -/
theorem hasDerivAt_energy_of_isGradientFlowOn {E : H → ℝ} {gradE : H → H} {φ : ℝ → H} {I : Set ℝ}
    (hflow : IsGradientFlowOn gradE φ I) (hvar : HasVariationalGradOn E gradE φ I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (E ∘ φ) (-‖gradE (φ t)‖ ^ 2) t := by
  have h := hvar t ht (-gradE (φ t)) (hflow t ht)
  rwa [inner_neg_right, real_inner_self_eq_norm_sq] at h

/-- Exact derivative formula `deriv (E ∘ φ) t = -‖gradE (φ t)‖ ^ 2` along a Hilbert gradient
flow. -/
theorem deriv_energy_eq_neg_norm_sq_of_isGradientFlowOn {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {I : Set ℝ} (hflow : IsGradientFlowOn gradE φ I) (hvar : HasVariationalGradOn E gradE φ I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (E ∘ φ) t = -‖gradE (φ t)‖ ^ 2 :=
  (hasDerivAt_energy_of_isGradientFlowOn hflow hvar ht).deriv

/-- Nonpositivity `deriv (E ∘ φ) t ≤ 0` of the instantaneous energy rate along a Hilbert gradient
flow. -/
theorem deriv_energy_nonpos_of_isGradientFlowOn {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {I : Set ℝ} (hflow : IsGradientFlowOn gradE φ I) (hvar : HasVariationalGradOn E gradE φ I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (E ∘ φ) t ≤ 0 := by
  rw [deriv_energy_eq_neg_norm_sq_of_isGradientFlowOn hflow hvar ht]
  exact neg_nonpos.2 (sq_nonneg _)

end GradientFlowEnergy

section MonotoneDecayAndUniqueness

/-- **Monotone energy decay**: if `t₁ ≤ t₂`, `E ∘ φ` is continuous on `[t₁, t₂]`, and `E ∘ φ` has
derivative `-‖gradE (φ t)‖ ^ 2` at every `t ∈ (t₁, t₂)`, then `E (φ t₂) ≤ E (φ t₁)`. -/
theorem energy_le_of_hasDerivAt_neg_norm_sq {H : Type*} [NormedAddCommGroup H] {E : H → ℝ}
    {gradE : H → H} {φ : ℝ → H} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hcont : ContinuousOn (E ∘ φ) (Set.Icc t₁ t₂))
    (hderiv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt (E ∘ φ) (-‖gradE (φ t)‖ ^ 2) t) :
    E (φ t₂) ≤ E (φ t₁) := by
  have hant : AntitoneOn (E ∘ φ) (Set.Icc t₁ t₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont
      (f' := fun t ↦ -‖gradE (φ t)‖ ^ 2) (fun t ht_int ↦ ?_) (fun t _ ↦ neg_nonpos.2 (sq_nonneg _))
    rw [interior_Icc] at ht_int
    exact (hderiv t ht_int).hasDerivWithinAt
  exact hant (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht

/-- Monotone energy decay `E (φ t₂) ≤ E (φ t₁)` for a Hilbert gradient flow on `(t₁, t₂)` that is
energy-continuous on `[t₁, t₂]`. -/
theorem energy_le_of_isGradientFlowOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : H → ℝ} {gradE : H → H} {φ : ℝ → H} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hcont : ContinuousOn (E ∘ φ) (Set.Icc t₁ t₂))
    (hflow : IsGradientFlowOn gradE φ (Set.Ioo t₁ t₂))
    (hvar : HasVariationalGradOn E gradE φ (Set.Ioo t₁ t₂)) :
    E (φ t₂) ≤ E (φ t₁) :=
  energy_le_of_hasDerivAt_neg_norm_sq ht hcont fun _ ht_ioo ↦
    hasDerivAt_energy_of_isGradientFlowOn hflow hvar ht_ioo

/-- Time derivative of `s ↦ (1 / 2) * ‖γ s‖ ^ 2` in any real inner product space. -/
theorem hasDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖γ s‖ ^ 2) ⟪γ t, v⟫_ℝ t := by
  have hinn := (hγ.inner ℝ hγ).const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ⟪γ s, γ s⟫_ℝ) = fun s ↦ (1 / 2 : ℝ) * ‖γ s‖ ^ 2 := by
    funext s; rw [real_inner_self_eq_norm_sq]
  have hval : (1 / 2 : ℝ) * (⟪γ t, v⟫_ℝ + ⟪v, γ t⟫_ℝ) = ⟪γ t, v⟫_ℝ := by
    rw [real_inner_comm v (γ t)]; ring
  rwa [hfun, hval] at hinn

/-- **Grönwall trajectory uniqueness for Hilbert-space gradient flows**: if `gradE : H → H`
satisfies the one-sided Lipschitz (monotone-with-shift) bound
`-K * ‖u - v‖ ^ 2 ≤ ⟪gradE u - gradE v, u - v⟫_ℝ` for all `u, v : H`, then any two trajectories
`w, φ : ℝ → H` continuous on `[0, T]` solving `IsGradientFlowOn gradE · (Set.Ioo 0 T)` from the
same initial value `w 0 = φ 0` coincide identically on `[0, T]`. -/
theorem gradientFlow_unique_of_oneSidedLipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {gradE : H → H} {K T : ℝ}
    (hLip : ∀ u v : H, -K * ‖u - v‖ ^ 2 ≤ ⟪gradE u - gradE v, u - v⟫_ℝ)
    {w φ : ℝ → H} (hw0 : w 0 = φ 0)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hw_flow : IsGradientFlowOn gradE w (Set.Ioo 0 T))
    (hφ_flow : IsGradientFlowOn gradE φ (Set.Ioo 0 T)) :
    ∀ t ∈ Set.Icc 0 T, w t = φ t := by
  intro t ht
  have h0T : 0 ≤ T := ht.1.trans ht.2
  let z : ℝ → H := fun s ↦ w s - φ s
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * K * s) * ((1 / 2 : ℝ) * ‖z s‖ ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.mul ((hw_cont.sub hφ_cont).norm.pow 2))
  have hg_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt g (Real.exp (-2 * K * s) *
        (-K * ‖z s‖ ^ 2 - ⟪gradE (w s) - gradE (φ s), z s⟫_ℝ)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * K * r))
        (Real.exp (-2 * K * s) * (-2 * K)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-2 * K)).exp
    have hz : HasDerivAt z (-(gradE (w s) - gradE (φ s))) s := by
      convert (hw_flow s hs).sub (hφ_flow s hs) using 1
      abel
    have hnorm := hasDerivAt_half_norm_sq hz
    rw [inner_neg_right, real_inner_comm] at hnorm
    convert hexp.mul hnorm using 1
    ring
  have hant : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
      (fun s hs ↦ (hg_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hLip (w s) (φ s)]))
  have hle := hant (Set.left_mem_Icc.2 h0T) ht ht.1
  have hg0 : g 0 = 0 := by simp [g, z, hw0]
  rw [hg0] at hle
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖z t‖ ^ 2 := by positivity
  have hprod_le : Real.exp (-2 * K * t) * ((1 / 2 : ℝ) * ‖z t‖ ^ 2) ≤ 0 := hle
  have hsq0 : ‖z t‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖z t‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hp : 0 < Real.exp (-2 * K * t) * ((1 / 2 : ℝ) * ‖z t‖ ^ 2) :=
      mul_pos (Real.exp_pos _) (by positivity)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

/-- Metric `LipschitzWith K gradE` implies trajectory uniqueness for Hilbert gradient flows via
`gradientFlow_unique_of_oneSidedLipschitz`. -/
theorem gradientFlow_unique_of_lipschitzWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {gradE : H → H} {K : ℝ≥0} {T : ℝ}
    (hLip : LipschitzWith K gradE) {w φ : ℝ → H} (hw0 : w 0 = φ 0)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hw_flow : IsGradientFlowOn gradE w (Set.Ioo 0 T))
    (hφ_flow : IsGradientFlowOn gradE φ (Set.Ioo 0 T)) :
    ∀ t ∈ Set.Icc 0 T, w t = φ t := by
  refine gradientFlow_unique_of_oneSidedLipschitz (K := K) (fun u v ↦ ?_)
    hw0 hw_cont hφ_cont hw_flow hφ_flow
  have hcs : |⟪gradE u - gradE v, u - v⟫_ℝ| ≤ ‖gradE u - gradE v‖ * ‖u - v‖ :=
    abs_real_inner_le_norm _ _
  have hlip_norm : ‖gradE u - gradE v‖ ≤ (K : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul u v
  have hmul : ‖gradE u - gradE v‖ * ‖u - v‖ ≤ (K : ℝ) * ‖u - v‖ ^ 2 := by
    calc ‖gradE u - gradE v‖ * ‖u - v‖
        ≤ ((K : ℝ) * ‖u - v‖) * ‖u - v‖ := mul_le_mul_of_nonneg_right hlip_norm (norm_nonneg _)
      _ = (K : ℝ) * ‖u - v‖ ^ 2 := by ring
  linarith [neg_abs_le ⟪gradE u - gradE v, u - v⟫_ℝ]

end MonotoneDecayAndUniqueness

/-! ### 2. Double-Well Bulk Potential and Ginzburg--Landau Free Energy -/

section DoubleWellAndGinzburgLandau

/-- Quartic double-well bulk potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ (`ETD-TDSR.tex`, Section 4.1,
Example 4.1, line 585). -/
def doubleWellPotential (u : ℝ) : ℝ := (u ^ 2 - 1) ^ 2 / 4

/-- Definitional unfolding of `doubleWellPotential`. -/
theorem doubleWellPotential_def (u : ℝ) : doubleWellPotential u = (u ^ 2 - 1) ^ 2 / 4 := by rfl

/-- Pointwise nonnegativity $0 \le F(u)$ of `doubleWellPotential`. -/
theorem doubleWellPotential_nonneg (u : ℝ) : 0 ≤ doubleWellPotential u := by
  rw [doubleWellPotential_def]; positivity

@[simp, grind =]
theorem doubleWellPotential_eq_zero_iff (u : ℝ) : doubleWellPotential u = 0 ↔ u = 1 ∨ u = -1 := by
  rw [doubleWellPotential_def, div_eq_zero_iff, or_iff_left (by norm_num : (4 : ℝ) ≠ 0),
    sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]

/-- Cubic bulk derivative $f(u) = F'(u) = u(u^2 - 1)$ of `doubleWellPotential` (`ETD-TDSR.tex`,
`\eqref{ex2}`, line 589). -/
def doubleWellDeriv (u : ℝ) : ℝ := u * (u ^ 2 - 1)

/-- Definitional unfolding of `doubleWellDeriv`. -/
theorem doubleWellDeriv_def (u : ℝ) : doubleWellDeriv u = u * (u ^ 2 - 1) := by rfl

@[simp, grind =]
theorem doubleWellDeriv_zero : doubleWellDeriv 0 = 0 := by simp [doubleWellDeriv_def]

/-- Exact derivative $F'(u) = f(u)$ for `doubleWellPotential` and `doubleWellDeriv`. -/
theorem doubleWellPotential_hasDerivAt (u : ℝ) :
    HasDerivAt doubleWellPotential (doubleWellDeriv u) u := by
  rw [funext doubleWellPotential_def, doubleWellDeriv_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const 1
  convert (show HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 / 4)
      ((2 * (u ^ 2 - 1) * (2 * u)) / 4) u by simpa [pow_one] using (h1.pow 2).div_const 4) using 1
  ring

/-- **Ginzburg--Landau free energy functional**
`E[φ] = (ε² / 2) ∫_{[0, L]^d} |∇φ|² + ∫_{[0, L]^d} F(φ(x)) dx` (`\eqref{EF}`, line 93)
for interfacial parameter `ε : ℝ`, bulk potential `F : ℝ → ℝ`, and periodic phase field
`φ : PeriodicSobolev d L 1` on `[0, L]^d` (`0 < L`). Propositions comparing bulk integrals require
explicit `Integrable` hypotheses on `x ↦ F (φ.val x)`. -/
def ginzburgLandauEnergy (d : ℕ) (L ε : ℝ) (F : ℝ → ℝ)
    (φ : PeriodicSobolev d L 1) : ℝ :=
  (ε ^ 2 / 2) * periodicGradEnergy d L φ + ∫ x, F (φ.val x) ∂(periodicBoxMeasure d L)

/-- Definitional unfolding of `ginzburgLandauEnergy`. -/
theorem ginzburgLandauEnergy_def (d : ℕ) (L ε : ℝ) (F : ℝ → ℝ)
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L ε F φ =
      (ε ^ 2 / 2) * periodicGradEnergy d L φ +
        ∫ x, F (φ.val x) ∂(periodicBoxMeasure d L) := by rfl

@[simp, grind =]
theorem ginzburgLandauEnergy_zero_eps (d : ℕ) (L : ℝ) (F : ℝ → ℝ)
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L 0 F φ = ∫ x, F (φ.val x) ∂(periodicBoxMeasure d L) := by
  simp [ginzburgLandauEnergy_def]

@[simp, grind =]
theorem ginzburgLandauEnergy_neg_eps (d : ℕ) (L ε : ℝ) (F : ℝ → ℝ)
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L (-ε) F φ = ginzburgLandauEnergy d L ε F φ := by
  simp [ginzburgLandauEnergy_def]

@[simp, grind =]
theorem ginzburgLandauEnergy_zero_pot (d : ℕ) (L ε : ℝ)
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L ε 0 φ = (ε ^ 2 / 2) * periodicGradEnergy d L φ := by
  simp [ginzburgLandauEnergy_def]

/-- At the zero field `0`, `ginzburgLandauEnergy d L ε F 0 = 0` whenever `F 0 = 0`. -/
theorem ginzburgLandauEnergy_at_zero (d : ℕ) (L ε : ℝ) [hL : Fact (0 < L)] {F : ℝ → ℝ}
    (hF0 : F 0 = 0) :
    ginzburgLandauEnergy d L ε F 0 = 0 := by
  rw [ginzburgLandauEnergy_def]
  have hgrad : periodicGradEnergy d L 0 = 0 := by
    rw [periodicGradEnergy_def, PeriodicSobolev.val_zero]
    have hz : (fun k : Fin d → ℤ ↦ L ^ d * periodicFreqSq L k *
        (torusCosCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k ^ 2 +
          torusSinCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k ^ 2)) = fun _ ↦ 0 := by
      funext k
      rw [torusCosCoeff_zero_periodic hL.out, torusSinCoeff_zero_periodic hL.out]
      ring
    rw [hz, tsum_zero]
  have hint0 : ∫ x, F ((0 : PeriodicSobolev d L 1).val x) ∂(periodicBoxMeasure d L) = 0 := by
    rw [PeriodicSobolev.val_zero]
    have hae : (fun x ↦ F ((0 : Lp ℝ 2 (periodicBoxMeasure d L)) x)) =ᵐ[
        periodicBoxMeasure d L] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx
      rw [hx, Pi.zero_apply, hF0]
    rw [integral_congr_ae hae, integral_zero]
  rw [hgrad, hint0, mul_zero, add_zero]

/-- **Lower bound on `ginzburgLandauEnergy`** under an explicit integrability guard: if
`x ↦ F (φ.val x)` is integrable on `periodicBoxMeasure d L` and `F` is bounded below by `c : ℝ`,
then `c * L ^ d + (ε ^ 2 / 2) * periodicGradEnergy d L φ ≤ ginzburgLandauEnergy d L ε F φ`
(in particular `c * L ^ d ≤ ginzburgLandauEnergy d L ε F φ`). -/
theorem ginzburgLandauEnergy_lower_bound {d : ℕ} {L ε c : ℝ} [hL : Fact (0 < L)] {F : ℝ → ℝ}
    {φ : PeriodicSobolev d L 1}
    (hInt : Integrable (fun x ↦ F (φ.val x)) (periodicBoxMeasure d L))
    (hF : ∀ u, c ≤ F u) :
    c * L ^ d + (ε ^ 2 / 2) * periodicGradEnergy d L φ ≤ ginzburgLandauEnergy d L ε F φ ∧
      c * L ^ d ≤ ginzburgLandauEnergy d L ε F φ := by
  have hconst_int : Integrable (fun _ : UnitAddTorus (Fin d) ↦ c)
      (periodicBoxMeasure d L) := integrable_const c
  have hmono : ∫ _ : UnitAddTorus (Fin d), c ∂(periodicBoxMeasure d L) ≤
      ∫ x, F (φ.val x) ∂(periodicBoxMeasure d L) :=
    integral_mono hconst_int hInt fun x ↦ hF (φ.val x)
  rw [integral_const, periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul, mul_comm] at hmono
  have hgrad_nn : 0 ≤ (ε ^ 2 / 2) * periodicGradEnergy d L φ :=
    mul_nonneg (by positivity) (periodicGradEnergy_nonneg φ)
  rw [ginzburgLandauEnergy_def]
  exact ⟨by linarith, by linarith⟩

/-- Additivity of `ginzburgLandauEnergy` in the bulk potential under explicit integrability
guards. -/
theorem ginzburgLandauEnergy_add_pot {d : ℕ} {L ε : ℝ} {F₁ F₂ : ℝ → ℝ}
    {φ : PeriodicSobolev d L 1}
    (hInt₁ : Integrable (fun x ↦ F₁ (φ.val x)) (periodicBoxMeasure d L))
    (hInt₂ : Integrable (fun x ↦ F₂ (φ.val x)) (periodicBoxMeasure d L)) :
    ginzburgLandauEnergy d L ε (fun u ↦ F₁ u + F₂ u) φ =
      ginzburgLandauEnergy d L ε F₁ φ + ∫ x, F₂ (φ.val x) ∂(periodicBoxMeasure d L) := by
  rw [ginzburgLandauEnergy_def, ginzburgLandauEnergy_def, integral_add hInt₁ hInt₂, add_assoc]

/-- Quadratic bulk density `x ↦ (α / 2) * (u x) ^ 2` is unconditionally integrable on
`periodicBoxMeasure d L` for every `u : Lp ℝ 2 (periodicBoxMeasure d L)` and `α : ℝ`. -/
theorem integrable_quad_bulk_periodicBoxMeasure {d : ℕ} {L : ℝ} (α : ℝ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    Integrable (fun x ↦ (α / 2) * (u x) ^ 2) (periodicBoxMeasure d L) :=
  (Lp.memLp u).integrable_sq.const_mul (α / 2)

/-- Exact formula for `ginzburgLandauEnergy` with quadratic bulk potential `F(u) = (α / 2) * u ^ 2`
in terms of `periodicGradEnergy` and the squared $L^2$ norm. -/
theorem ginzburgLandauEnergy_quad_pot (d : ℕ) (L ε α : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L ε (fun u ↦ (α / 2) * u ^ 2) φ =
      (ε ^ 2 / 2) * periodicGradEnergy d L φ + (α / 2) * ‖PeriodicSobolev.toL2 φ‖ ^ 2 := by
  rw [ginzburgLandauEnergy_def, integral_const_mul, PeriodicSobolev.toL2_apply,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

/-- At `ε = 1` and quadratic potential `F(u) = u ^ 2 / 2`, `ginzburgLandauEnergy` equals one half
of the squared $H^1_{\mathrm{per}}([0, L]^d)$ Hilbert norm `‖φ‖ ^ 2`. -/
theorem ginzburgLandauEnergy_unit_quad_eq_half_norm_sq (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 1) :
    ginzburgLandauEnergy d L 1 (fun u ↦ u ^ 2 / 2) φ = (1 / 2 : ℝ) * ‖φ‖ ^ 2 := by
  have hfun : (fun u : ℝ ↦ u ^ 2 / 2) = fun u ↦ (1 / 2 : ℝ) * u ^ 2 := by funext u; ring
  rw [hfun, ginzburgLandauEnergy_quad_pot, norm_sq_one_eq_L2_add_periodicGradEnergy]
  ring

end DoubleWellAndGinzburgLandau

/-! ### 3. Chemical Potential and $L^2$ / $H^{-1}$ Mobility Operators on Periodic Tori -/

section ChemicalPotentialAndMobility

/-- **Chemical potential** `μ = -ε² Δφ + nlin` in `L²([0, L]^d)` (`\eqref{prob}`, line 102) for
interfacial width `ε : ℝ`, phase field `φ : PeriodicSobolev d L 2`, and bulk derivative term
`nlin : Lp ℝ 2 (periodicBoxMeasure d L)`. -/
def chemicalPotentialL2 (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L)) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  -(ε ^ 2) • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ) + nlin

/-- Definitional unfolding of `chemicalPotentialL2`. -/
theorem chemicalPotentialL2_def (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L)) :
    chemicalPotentialL2 d L ε φ nlin =
      -(ε ^ 2) • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ) + nlin := by rfl

@[simp, grind =]
theorem chemicalPotentialL2_zero (d : ℕ) (L ε : ℝ) [Fact (0 < L)] :
    chemicalPotentialL2 d L ε 0 0 = 0 := by simp [chemicalPotentialL2_def]

@[simp, grind =]
theorem chemicalPotentialL2_zero_eps (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L)) :
    chemicalPotentialL2 d L 0 φ nlin = nlin := by simp [chemicalPotentialL2_def]

@[simp, grind =]
theorem chemicalPotentialL2_neg_eps (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L)) :
    chemicalPotentialL2 d L (-ε) φ nlin = chemicalPotentialL2 d L ε φ nlin := by
  simp [chemicalPotentialL2_def]

/-- **Exact $L^2$ variational pairing identity** on `[0, L]^d`: pairing `chemicalPotentialL2`
against any test field `v ∈ H^1_{\mathrm{per}}([0, L]^d)` equals
`ε ^ 2 * periodicGradInner d L (toLower _ φ) v + ⟪nlin, toL2 v⟫_ℝ`. -/
theorem inner_chemicalPotentialL2_toL2 (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L))
    (v : PeriodicSobolev d L 1) :
    ⟪chemicalPotentialL2 d L ε φ nlin, PeriodicSobolev.toL2 v⟫_ℝ =
      ε ^ 2 * periodicGradInner d L (PeriodicSobolev.toLower (by omega) φ) v +
        ⟪nlin, PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [chemicalPotentialL2_def, inner_add_left, neg_smul, ← smul_neg, inner_smul_left,
    RCLike.conj_to_real, inner_neg_periodicLaplacianL_eq_periodicGradInner]

/-- **Linear stabilization splitting identity** (`\eqref{prob1a}`, line 141): for every stabilizing
parameter `s : ℝ`, `(ε² Δφ - s φ) - (nlin - s φ) = -chemicalPotentialL2 d L ε φ nlin` in
`L²([0, L]^d)`. -/
theorem linearStabilization_splitting (d : ℕ) (L ε s : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 2) (nlin : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ((ε ^ 2) • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ) - s • PeriodicSobolev.toL2 φ) -
      (nlin - s • PeriodicSobolev.toL2 φ) = -chemicalPotentialL2 d L ε φ nlin := by
  rw [chemicalPotentialL2_def, neg_smul]
  abel

/-- Gradient-flow mobility geometry selector (`\eqref{ef}`, line 106) distinguishing non-conserved
$L^2$ (Allen--Cahn, $\mathcal{G}_H = -I$) and mass-conserving $H^{-1}$ (Cahn--Hilliard,
$\mathcal{G}_H = \Delta$) dynamics. -/
inductive MobilityKind : Type
  /-- Non-conserved $L^2$ Allen--Cahn mobility $\mathcal{G}_{L^2} = -I$. -/
  | l2
  /-- Mass-conserving $H^{-1}$ Cahn--Hilliard mobility $\mathcal{G}_{H^{-1}} = \Delta$. -/
  | hMinusOne
  deriving DecidableEq, Repr

/-- Continuous linear mobility operator $\mathcal{G}_H : H^2_{\mathrm{per}}([0, L]^d) \to
L^2([0, L]^d)$ mapping `μ` to `-toL2 μ` for `.l2` and to `toL2 (periodicLaplacianL d L 0 μ)` for
`.hMinusOne`. -/
def mobilityAction (kind : MobilityKind) (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    PeriodicSobolev d L 2 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  match kind with
  | .l2 => -PeriodicSobolev.toL2
  | .hMinusOne => PeriodicSobolev.toL2.comp (periodicLaplacianL d L 0)

/-- Definitional unfolding of `mobilityAction`. -/
theorem mobilityAction_def (kind : MobilityKind) (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    mobilityAction kind d L =
      match kind with
      | .l2 => -PeriodicSobolev.toL2
      | .hMinusOne => PeriodicSobolev.toL2.comp (periodicLaplacianL d L 0) := by rfl

@[simp, grind =]
theorem mobilityAction_l2_apply (d : ℕ) (L : ℝ) [Fact (0 < L)] (μ : PeriodicSobolev d L 2) :
    mobilityAction .l2 d L μ = -PeriodicSobolev.toL2 μ := by rfl

@[simp, grind =]
theorem mobilityAction_hMinusOne_apply (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    mobilityAction .hMinusOne d L μ = PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ) := by rfl

/-- **Cahn--Hilliard Dirichlet dissipation identity**: on the periodic torus `[0, L]^d`,
`⟪toL2 μ, toL2 (Δ μ)⟫_ℝ = -periodicGradEnergy d L (toLower _ μ)` for every
`μ ∈ H^2_{\mathrm{per}}([0, L]^d)`. -/
theorem inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    ⟪PeriodicSobolev.toL2 μ, PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ)⟫_ℝ =
      -periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) μ) := by
  have hibp := inner_neg_periodicLaplacianL_eq_periodicGradInner μ
    (PeriodicSobolev.toLower (by omega) μ)
  rw [PeriodicSobolev.toL2_toLower, inner_neg_left, real_inner_comm] at hibp
  have hself : periodicGradInner d L (PeriodicSobolev.toLower (by omega) μ)
      (PeriodicSobolev.toLower (by omega) μ) =
      periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) μ) := by
    rw [periodicGradEnergy_def, periodicGradInner_def]
    simp only [sq]
  linarith

/-- For both Allen--Cahn (`.l2`) and Cahn--Hilliard (`.hMinusOne`) mobilities, the $L^2$ pairing
`⟪toL2 μ, mobilityAction kind d L μ⟫_ℝ` is nonpositive. -/
theorem inner_toL2_mobilityAction_nonpos (kind : MobilityKind) (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    ⟪PeriodicSobolev.toL2 μ, mobilityAction kind d L μ⟫_ℝ ≤ 0 := by
  cases kind with
  | l2 =>
    rw [mobilityAction_l2_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.2 (sq_nonneg _)
  | hMinusOne =>
    rw [mobilityAction_hMinusOne_apply, inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy]
    exact neg_nonpos.2 (periodicGradEnergy_nonneg _)

/-- **Exact $H^{-1}$ norm identity for Cahn--Hilliard mobility**: for every
`μ ∈ H^2_{\mathrm{per}}([0, L]^d)`, the $H^{-1}$ quadratic form `periodicHMinusOneInner` evaluated
on `Δ μ` equals the Dirichlet gradient energy `‖∇ μ‖_{L²}²`. -/
theorem periodicHMinusOneInner_periodicLaplacianL_self (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    periodicHMinusOneInner d L (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ))
        (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ)) =
      periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) μ) := by
  have h1 := hasSum_periodicHMinusOneInner (d := d) (L := L)
    (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ))
    (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ))
  have h2 := hasSum_periodicGradEnergy (PeriodicSobolev.toLower (m₁ := 1) (by omega) μ)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower,
    torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hpos : periodicFreqSq L k ≠ 0 := (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne'
    field_simp [hpos]

/-- Zero spatial mean of `Δ μ` on the periodic torus `[0, L]^d`. -/
@[scoped simp]
theorem periodicMean_val_periodicLaplacianL (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    periodicMean (periodicLaplacianL d L 0 μ).val = 0 := by
  rw [periodicMean_def, torusCosCoeff_periodicLaplacianL, periodicFreqSq_zero, zero_mul, neg_zero]

/-- Zero spatial mean of `toL2 (Δ μ)` on the periodic torus `[0, L]^d`. -/
theorem periodicMean_toL2_periodicLaplacianL (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    periodicMean (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ)) = 0 := by
  simp

/-- Zero total integral `∫_{[0, L]^d} Δ μ = 0` of the periodic Laplacian on `[0, L]^d`. -/
@[scoped simp]
theorem integral_periodicLaplacianL_eq_zero (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    ∫ x, (periodicLaplacianL d L 0 μ).val x ∂(periodicBoxMeasure d L) = 0 := by
  have hm := periodicMean_eq_inv_mul_integral hL.out
    (PeriodicSobolev.toL2 (periodicLaplacianL d L 0 μ))
  rw [periodicMean_toL2_periodicLaplacianL, PeriodicSobolev.toL2_apply] at hm
  exact (mul_eq_zero.1 hm.symm).resolve_left (inv_ne_zero (pow_pos hL.out d).ne')

private theorem integral_eq_inner_const_one {d : ℕ} {L : ℝ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ∫ x, u x ∂(periodicBoxMeasure d L) =
      ⟪Lp.const 2 (periodicBoxMeasure d L) (1 : ℝ), u⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (periodicBoxMeasure d L) (1 : ℝ)] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, mul_one]

/-- **Continuous Cahn--Hilliard total mass conservation**: along any $L^2$-valued trajectory `φ`
continuous on `[0, T]` satisfying `φ'(t) = Δ(μ(t))` on `(0, T)`, the box integral
`∫_{[0, L]^d} φ(t)` equals `∫_{[0, L]^d} φ(0)` for every `t ∈ [0, T]`. -/
theorem integral_eq_of_cahnHilliard_trajectory {d : ℕ} {L T : ℝ} [Fact (0 < L)]
    {φ : ℝ → Lp ℝ 2 (periodicBoxMeasure d L)} {μ : ℝ → PeriodicSobolev d L 2}
    (hcont : ContinuousOn φ (Set.Icc 0 T))
    (hflow : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (mobilityAction .hMinusOne d L (μ t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x, φ t x ∂(periodicBoxMeasure d L) = ∫ x, φ 0 x ∂(periodicBoxMeasure d L) := by
  let L1 : Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] ℝ :=
    innerSL ℝ (Lp.const 2 (periodicBoxMeasure d L) (1 : ℝ))
  have hM_eq (s : ℝ) : (L1 ∘ φ) s = ∫ x, φ s x ∂(periodicBoxMeasure d L) := by
    change ⟪Lp.const 2 (periodicBoxMeasure d L) (1 : ℝ), φ s⟫_ℝ = _
    exact (integral_eq_inner_const_one (φ s)).symm
  have hM_cont : ContinuousOn (L1 ∘ φ) (Set.Icc 0 T) := L1.continuous.comp_continuousOn hcont
  have hM_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 T) : HasDerivAt (L1 ∘ φ) 0 s := by
    have hd := L1.hasFDerivAt.comp_hasDerivAt s (hflow s hs)
    have hval : L1 (mobilityAction .hMinusOne d L (μ s)) = 0 := by
      rw [mobilityAction_hMinusOne_apply]
      simp only [L1, innerSL_apply_apply, PeriodicSobolev.toL2_apply,
        ← integral_eq_inner_const_one, integral_periodicLaplacianL_eq_zero]
    rwa [hval] at hd
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have hant : AntitoneOn (L1 ∘ φ) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hM_cont
      (fun s hs ↦ (hM_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn (L1 ∘ φ) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hM_cont
      (fun s hs ↦ (hM_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hle1 := hant (Set.left_mem_Icc.2 h0T) ht ht.1
  have hle2 := hmono (Set.left_mem_Icc.2 h0T) ht ht.1
  rw [← hM_eq t, ← hM_eq 0]
  linarith

/-- **Continuous Cahn--Hilliard spatial mean conservation**: `periodicMean (φ t) = periodicMean
(φ 0)` for every `t ∈ [0, T]` along a continuous $L^2$ trajectory driven by `Δ(μ(t))`. -/
theorem periodicMean_eq_of_cahnHilliard_trajectory {d : ℕ} {L T : ℝ} [hL : Fact (0 < L)]
    {φ : ℝ → Lp ℝ 2 (periodicBoxMeasure d L)} {μ : ℝ → PeriodicSobolev d L 2}
    (hcont : ContinuousOn φ (Set.Icc 0 T))
    (hflow : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (mobilityAction .hMinusOne d L (μ t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    periodicMean (φ t) = periodicMean (φ 0) := by
  rw [periodicMean_eq_inv_mul_integral hL.out (φ t),
    periodicMean_eq_inv_mul_integral hL.out (φ 0),
    integral_eq_of_cahnHilliard_trajectory hcont hflow ht]

end ChemicalPotentialAndMobility

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Nontrivial positive and negative witnesses for `IsGradientFlowOn` on any nontrivial real inner
product space `H` over `(0, T)` (`0 < T`). -/
theorem exists_isGradientFlowOn_and_not_isGradientFlowOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {T : ℝ} (hT : 0 < T) :
    ∃ (φPos φNeg : ℝ → H),
      φPos 0 ≠ 0 ∧ IsGradientFlowOn id φPos (Set.Ioo 0 T) ∧
      φNeg 0 ≠ 0 ∧ ¬ IsGradientFlowOn id φNeg (Set.Ioo 0 T) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  let φPos : ℝ → H := fun t ↦ Real.exp (-t) • u₀
  let φNeg : ℝ → H := fun t ↦ Real.exp t • u₀
  refine ⟨φPos, φNeg, by simpa [φPos] using hu₀, fun t _ ↦ ?_, by simpa [φNeg] using hu₀, ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa only [φPos, id_eq, neg_smul] using hexp.smul_const u₀
  · intro hbad
    have ht_mem : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
    have hd1 : HasDerivAt φNeg (Real.exp (T / 2) • u₀) (T / 2) :=
      (Real.hasDerivAt_exp (T / 2)).smul_const u₀
    have hd2 : HasDerivAt φNeg (-(Real.exp (T / 2) • u₀)) (T / 2) := hbad (T / 2) ht_mem
    have heq := hd1.unique hd2
    have h2 : ((2 : ℝ) * Real.exp (T / 2)) • u₀ = 0 := by
      calc ((2 : ℝ) * Real.exp (T / 2)) • u₀
          = Real.exp (T / 2) • u₀ + Real.exp (T / 2) • u₀ := by rw [← add_smul]; ring_nf
        _ = -(Real.exp (T / 2) • u₀) + Real.exp (T / 2) • u₀ := by nth_rw 1 [heq]
        _ = 0 := neg_add_cancel _
    exact (smul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero _)) hu₀) h2

/-- Nontrivial positive and negative witnesses for `HasVariationalGradOn` on any nontrivial real
inner product space `H` over `(0, T)` (`0 < T`). -/
theorem exists_hasVariationalGradOn_and_not_hasVariationalGradOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] {T : ℝ} (hT : 0 < T) :
    ∃ (E : H → ℝ) (gradPos gradNeg : H → H) (φ : ℝ → H),
      HasVariationalGradOn E gradPos φ (Set.Ioo 0 T) ∧
      ¬ HasVariationalGradOn E gradNeg φ (Set.Ioo 0 T) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  let E : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let φ : ℝ → H := fun t ↦ t • u₀
  refine ⟨E, id, 0, φ, fun t _ v hφ ↦ hasDerivAt_half_norm_sq hφ, fun hbad ↦ ?_⟩
  have ht_mem : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hφ_deriv : HasDerivAt φ u₀ (T / 2) := by
    simpa only [φ, one_smul] using (hasDerivAt_id' (T / 2)).smul_const u₀
  have hd1 := hasDerivAt_half_norm_sq hφ_deriv
  have hd2 := hbad (T / 2) ht_mem u₀ hφ_deriv
  simp only [Pi.zero_apply, inner_zero_left] at hd2
  have heq : ⟪(T / 2) • u₀, u₀⟫_ℝ = 0 := hd1.unique hd2
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at heq
  have hT2 : T / 2 ≠ 0 := by linarith
  have hnorm : ‖u₀‖ ^ 2 ≠ 0 := sq_pos_of_pos (norm_pos_iff.2 hu₀) |>.ne'
  exact mul_ne_zero hT2 hnorm heq

end Witnesses

end Papers.arxiv_2310_00824
