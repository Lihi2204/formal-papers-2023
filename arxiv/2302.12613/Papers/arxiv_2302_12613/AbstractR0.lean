module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.AbstractSpectral
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Basic Reproduction Numbers and Stability Thresholds for Abstract Autonomous Linear FDEs

This module formalizes Section 3 (Part 2: basic reproduction number $\mathcal{R}_0$, Theorem 3.3,
Remark 3.1, and Theorem 3.4) of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction
Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`), together with an infinite-dimensional
intended-domain witness on `C(OnePoint ℕ, ℝ)`, under standard Lean axioms.

## Main declarations

* `abstractInternalSemigroup`, `abstractFullSemigroup`, `abstractScaledSemigroup`: solution
  semigroups $\Psi(t)$, $U(t)$, and $U_\mu(t)$ on $E = C([-\tau, 0], X)$.
* `abstractNextGenOp`, `abstractBasicReprodNumber`: next-generation operator
  $\hat{\mathcal{F}} \circ \hat{\mathcal{V}}^{-1}$ and basic reproduction number $\mathcal{R}_0$,
  with invertibility, positivity, compactness, nonnegativity, and scaling laws.
* `growthBound_abstractFullSemigroup_lt_zero_iff`,
  `growthBound_abstractFullSemigroup_eq_zero_iff`,
  `zero_lt_growthBound_abstractFullSemigroup_iff`,
  `sign_growthBound_abstractFullSemigroup_eq`,
  `realSign_growthBound_abstractFullSemigroup_eq`: Theorem 3.3.
* `growthBound_abstractFullSemigroup_eq_log_gelfandRadius_div`,
  `sign_growthBound_abstractFullSemigroup_eq_sign_gelfandRadius_sub_one`,
  `gelfandRadius_abstractFullSemigroup_{lt,eq}_one_iff`,
  `one_lt_gelfandRadius_abstractFullSemigroup_iff`: Remark 3.1.
* `growthBound_abstractScaledSemigroup_eq_zero_iff`,
  `gelfandRadius_abstractScaledSemigroup_eq_one_iff`,
  `existsUnique_pos_growthBound_abstractScaledSemigroup_eq_zero`,
  `existsUnique_pos_gelfandRadius_abstractScaledSemigroup_eq_one`:
  Theorem 3.4.
* `exists_infiniteDimensional_abstractR0_witness`: joint infinite-dimensional witness on
  `C(OnePoint ℕ, ℝ)` instantiating Theorems 3.2–3.4 with $\mathcal{R}_0 = 8 / 3 > 1$.

## Source correspondence

* `main.tex`, Section 3 (lines 491–593):
  equations `\eqref{Abs3}`–`\eqref{Abs4}`, `(H1)`–`(H2)`, Theorem 3.3,
  Remark 3.1, equation `\eqref{Abseqn2}`, and Theorem 3.4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open scoped Papers.arxiv_2302_12613
open TauCeti TauCeti.Semigroups

/-! ### Semigroups, next-generation operator, and basic reproduction number -/

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Next-generation operator `F̂ ∘ V̂⁻¹ : X →L[ℝ] X`, where `-V̂ := N + L̂` is
`(abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator` and `V̂⁻¹ = (-V̂).resolvent 0`. -/
@[expose] def abstractNextGenOp (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) : X →L[ℝ] X :=
  abstractConstEval F * ((abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator).resolvent 0

/-- Basic reproduction number `R₀ = r(F̂ ∘ V̂⁻¹)` for the abstract linear FDE `\eqref{Abs3}`. -/
@[expose] def abstractBasicReprodNumber (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) : ℝ :=
  gelfandRadius (abstractNextGenOp T_N L F)

/-- The basic reproduction number `R₀ = r(F̂ ∘ V̂⁻¹)` is nonnegative. -/
theorem abstractBasicReprodNumber_nonneg (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) : 0 ≤ abstractBasicReprodNumber T_N L F :=
  gelfandRadius_nonneg _

/-- Scaling `F` scales `abstractNextGenOp` linearly. -/
@[simp]
theorem abstractNextGenOp_smul_right (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (c : ℝ) :
    abstractNextGenOp T_N L (c • F) = c • abstractNextGenOp T_N L F := by
  rw [abstractNextGenOp, abstractNextGenOp, abstractConstEval_smul, smul_mul_assoc]

/-- Inverse-parameter scaling law `R₀(μ) = μ⁻¹ R₀` (`main.tex` line 569) for `μ > 0`. -/
theorem abstractBasicReprodNumber_smul_right (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) {μ : ℝ} (hμ : 0 < μ) :
    abstractBasicReprodNumber T_N L (μ⁻¹ • F) = μ⁻¹ * abstractBasicReprodNumber T_N L F := by
  rw [abstractBasicReprodNumber, abstractBasicReprodNumber, abstractNextGenOp_smul_right,
    gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]

variable [CompleteSpace X]

/-- Internal-transition solution semigroup `Ψ(t)` of `du/dt = N u(t) + L(u_t)` (`\eqref{Abs4}`). -/
@[expose] def abstractInternalSemigroup (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    StronglyContinuousSemigroup C(Set.Icc (-τ) 0, X) :=
  abstractFdeSemigroup T_N hτ L

/-- Full solution semigroup `U(t)` of `du/dt = N u(t) + L(u_t) + F(u_t)` (`\eqref{Abs3}`). -/
@[expose] def abstractFullSemigroup (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    StronglyContinuousSemigroup C(Set.Icc (-τ) 0, X) :=
  abstractFdeSemigroup T_N hτ (L + F)

/-- Scaled solution semigroup `U_μ(t)` of `du/dt = μ⁻¹ F(u_t) + N u(t) + L(u_t)`
(`\eqref{Abseqn2}`). -/
@[expose] def abstractScaledSemigroup (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (μ : ℝ) :
    StronglyContinuousSemigroup C(Set.Icc (-τ) 0, X) :=
  abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F)

/-- Unfolding lemma for `abstractInternalSemigroup`. -/
@[simp]
theorem abstractInternalSemigroup_eq (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractInternalSemigroup T_N hτ L = abstractFdeSemigroup T_N hτ L := rfl

/-- Unfolding lemma for `abstractFullSemigroup`. -/
@[simp]
theorem abstractFullSemigroup_eq (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    abstractFullSemigroup T_N hτ L F = abstractFdeSemigroup T_N hτ (L + F) := rfl

/-- Unfolding lemma for `abstractScaledSemigroup`. -/
@[simp]
theorem abstractScaledSemigroup_eq (T_N : StronglyContinuousSemigroup X) {τ : ℝ}
    (hτ : 0 ≤ τ) (L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (μ : ℝ) :
    abstractScaledSemigroup T_N hτ L F μ = abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F) := rfl

end Definitions

/-! ### Invertibility, positivity, and compactness of `V̂⁻¹` and `F̂ ∘ V̂⁻¹` -/

section NextGenProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]
  (hnorm : IsNormalCone X) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
  (T_N : StronglyContinuousSemigroup X) (hTN_pos : T_N.IsPositive)
  (hTN_comp : T_N.IsImmediatelyCompact) {τ : ℝ} (hτ : 0 ≤ τ)
  {L : C(Set.Icc (-τ) 0, X) →L[ℝ] X} (hL_pos : IsPositiveLinearMap L)
  (hΨ_neg : (abstractFdeSemigroup T_N hτ L).growthBound < 0)

include hnorm he hTN_pos hTN_comp hL_pos hΨ_neg

private lemma exists_internalPerturbedSemigroup :
    ∃ S_L : StronglyContinuousSemigroup X,
      S_L.generator = (abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator ∧
        S_L.IsPositive ∧ S_L.IsImmediatelyCompact ∧ S_L.growthBound < 0 := by
  obtain ⟨ω, M, hb⟩ := T_N.existsGrowthBound
  obtain ⟨S_L, hgen_L, _⟩ := T_N.exists_generator_eq_vadd hb (abstractConstEval L)
  have hSL_pos : S_L.IsPositive :=
    isPositive_of_generator_eq_vadd hTN_pos (IsPositiveLinearMap.abstractConstEval hL_pos) hgen_L
  have hSL_comp : S_L.IsImmediatelyCompact :=
    isImmediatelyCompact_of_generator_eq_vadd hTN_comp hgen_L
  have hsp_neg : spectralBound ((abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator) < 0 :=
    (growthBound_abstractFdeSemigroup_lt_zero_iff
      hnorm T_N hTN_pos hTN_comp he hτ hL_pos).mp hΨ_neg
  have hsp_eq : spectralBound S_L.generator = S_L.growthBound :=
    spectralBound_generator_eq_growthBound_of_generator_eq_vadd
      he hTN_pos hTN_comp (IsPositiveLinearMap.abstractConstEval hL_pos) hgen_L
  rw [← hgen_L, hsp_eq] at hsp_neg
  exact ⟨S_L, hgen_L, hSL_pos, hSL_comp, hsp_neg⟩

/-- Under `(H2)` and immediate compactness of `T_N`, `0` belongs to the resolvent set of
`-V̂ = N + L̂`, so `V̂ = -(N + L̂)` is boundedly invertible. -/
theorem zero_mem_resolventSet_vadd_constEval :
    (0 : ℝ) ∈ ((abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator).resolventSet := by
  obtain ⟨S_L, hgen_L, _, _, hSL_neg⟩ :=
    exists_internalPerturbedSemigroup hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  rw [← hgen_L]
  exact zero_mem_resolventSet_generator_of_growthBound_lt_zero hSL_neg

/-- Under `(H2)` and immediate compactness of `T_N`, `V̂⁻¹ = (N + L̂).resolvent 0` is a positive
bounded linear operator on `X`. -/
theorem isPositiveLinearMap_resolvent_zero_vadd_constEval :
    IsPositiveLinearMap (((abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator).resolvent 0) := by
  obtain ⟨S_L, hgen_L, hSL_pos, _, hSL_neg⟩ :=
    exists_internalPerturbedSemigroup hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  rw [S_L.growthBound_def] at hSL_neg
  obtain ⟨_, ⟨ω, ⟨M, hb⟩, rfl⟩, hω⟩ := sInf_lt_iff.mp hSL_neg
  have hω_neg : ω < 0 := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_zero] using hω)
  rw [← hgen_L]
  exact fun _ hx ↦
    StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hSL_pos hb hω_neg hx

/-- Under `(H2)` and immediate compactness of `T_N`, `V̂⁻¹ = (N + L̂).resolvent 0` is compact. -/
theorem isCompactOperator_resolvent_zero_vadd_constEval :
    IsCompactOperator
      ((((abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator).resolvent 0 : X →L[ℝ] X) : X → X) := by
  obtain ⟨S_L, hgen_L, _, hSL_comp, hSL_neg⟩ :=
    exists_internalPerturbedSemigroup hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  rw [← hgen_L]
  exact hSL_comp.hasCompactResolvent_generator.isCompactOperator_resolvent
    (zero_mem_resolventSet_generator_of_growthBound_lt_zero hSL_neg)

/-- Under `(H1)`, `(H2)`, and immediate compactness of `T_N`, the next-generation operator
`abstractNextGenOp T_N L F = F̂ ∘ V̂⁻¹` is a positive bounded linear operator on `X`. -/
theorem isPositiveLinearMap_abstractNextGenOp {F : C(Set.Icc (-τ) 0, X) →L[ℝ] X}
    (hF_pos : IsPositiveLinearMap F) : IsPositiveLinearMap (abstractNextGenOp T_N L F) :=
  fun _ hx ↦ by
    rw [abstractNextGenOp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact IsPositiveLinearMap.abstractConstEval hF_pos
      (isPositiveLinearMap_resolvent_zero_vadd_constEval
        hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg hx)

/-- Under `(H2)` and immediate compactness of `T_N`, the next-generation operator
`abstractNextGenOp T_N L F = F̂ ∘ V̂⁻¹` is compact. -/
theorem isCompactOperator_abstractNextGenOp (F : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    IsCompactOperator ((abstractNextGenOp T_N L F : X →L[ℝ] X) : X → X) := by
  rw [abstractNextGenOp, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_resolvent_zero_vadd_constEval
    hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg).clm_comp (abstractConstEval F)

end NextGenProperties

/-! ### Theorem 3.3, Remark 3.1, and Theorem 3.4 -/

section MainTheorems

section Remark31Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T_N : StronglyContinuousSemigroup E) {τ : ℝ} (hτ : 0 ≤ τ)
  (L F : C(Set.Icc (-τ) 0, E) →L[ℝ] E) {t₀ : ℝ} (ht₀ : 0 < t₀)

include ht₀

/-- **Remark 3.1 (logarithmic formula)**: for `t₀ > 0`, whenever `r(U(t₀)) ≠ 0`,
`ω(U) = ln r(U(t₀)) / t₀` in `EReal`. -/
theorem growthBound_abstractFullSemigroup_eq_log_gelfandRadius_div
    (hr : gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) ≠ 0) :
    (abstractFdeSemigroup T_N hτ (L + F)).growthBound =
      ((Real.log (gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀)) /
        t₀ : ℝ) : EReal) := by
  let U := abstractFdeSemigroup T_N hτ (L + F)
  have hbot : U.growthBound ≠ ⊥ := fun h ↦
    hr ((gelfandRadius_realOperator_eq_zero_iff U ht₀).mpr h)
  rw [← growthBound_eq_log_gelfandRadius_div hbot ht₀,
    EReal.coe_toReal U.growthBound_lt_top.ne hbot]

/-- **Remark 3.1 (`< 0` branch)**: for `t₀ > 0`, `ω(U) < 0 ↔ r(U(t₀)) < 1`. -/
theorem growthBound_abstractFullSemigroup_lt_zero_iff_gelfandRadius_lt_one :
    (abstractFdeSemigroup T_N hτ (L + F)).growthBound < 0 ↔
      gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) < 1 :=
  growthBound_lt_zero_iff_gelfandRadius_lt_one (abstractFdeSemigroup T_N hτ (L + F)) ht₀

/-- **Remark 3.1 (`= 0` branch)**: for `t₀ > 0`, `ω(U) = 0 ↔ r(U(t₀)) = 1`. -/
theorem growthBound_abstractFullSemigroup_eq_zero_iff_gelfandRadius_eq_one :
    (abstractFdeSemigroup T_N hτ (L + F)).growthBound = 0 ↔
      gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) = 1 :=
  growthBound_eq_zero_iff_gelfandRadius_eq_one (abstractFdeSemigroup T_N hτ (L + F)) ht₀

/-- **Remark 3.1 (`> 0` branch)**: for `t₀ > 0`, `0 < ω(U) ↔ 1 < r(U(t₀))`. -/
theorem zero_lt_growthBound_abstractFullSemigroup_iff_one_lt_gelfandRadius :
    0 < (abstractFdeSemigroup T_N hτ (L + F)).growthBound ↔
      1 < gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) :=
  zero_lt_growthBound_iff_one_lt_gelfandRadius (abstractFdeSemigroup T_N hτ (L + F)) ht₀

/-- **Remark 3.1 (`SignType.sign` form)**: for `t₀ > 0`, `sign(ω(U)) = sign(r(U(t₀)) - 1)`. -/
theorem sign_growthBound_abstractFullSemigroup_eq_sign_gelfandRadius_sub_one :
    SignType.sign (abstractFdeSemigroup T_N hτ (L + F)).growthBound =
      SignType.sign
        (gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) - 1) := by
  let U := abstractFdeSemigroup T_N hτ (L + F)
  rcases lt_trichotomy (gelfandRadius (U.realOperator t₀)) 1 with hlt | heq | hgt
  · rw [sign_neg ((growthBound_lt_zero_iff_gelfandRadius_lt_one U ht₀).mpr hlt),
      sign_neg (sub_neg.mpr hlt)]
  · rw [(growthBound_eq_zero_iff_gelfandRadius_eq_one U ht₀).mpr heq, heq, sub_self,
      sign_zero, sign_zero]
  · rw [sign_pos ((zero_lt_growthBound_iff_one_lt_gelfandRadius U ht₀).mpr hgt),
      sign_pos (sub_pos.mpr hgt)]

end Remark31Basic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]
  (hnorm : IsNormalCone X) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
  (T_N : StronglyContinuousSemigroup X) (hTN_pos : T_N.IsPositive)
  (hTN_comp : T_N.IsImmediatelyCompact) {τ : ℝ} (hτ : 0 ≤ τ)
  {L F : C(Set.Icc (-τ) 0, X) →L[ℝ] X} (hL_pos : IsPositiveLinearMap L)
  (hF_pos : IsPositiveLinearMap F)
  (hΨ_neg : (abstractFdeSemigroup T_N hτ L).growthBound < 0)

include hnorm he hTN_pos hTN_comp hL_pos hΨ_neg in
private lemma exists_coupledPerturbedSemigroups :
    ∃ S_L S_full : StronglyContinuousSemigroup X,
      S_L.generator = (abstractConstEval L : X →ₗ[ℝ] X) +ᵥ T_N.generator ∧
        S_L.IsPositive ∧ S_L.IsImmediatelyCompact ∧ S_L.growthBound < 0 ∧
        S_full.generator = (abstractConstEval F : X →ₗ[ℝ] X) +ᵥ S_L.generator ∧
        S_full.generator = (abstractConstEval (L + F) : X →ₗ[ℝ] X) +ᵥ T_N.generator := by
  obtain ⟨S_L, hgen_L, hSL_pos, hSL_comp, hSL_neg⟩ :=
    exists_internalPerturbedSemigroup hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  obtain ⟨ω, M, hb⟩ := S_L.existsGrowthBound
  obtain ⟨S_full, hgen_full, _⟩ := S_L.exists_generator_eq_vadd hb (abstractConstEval F)
  have hgen_sum : S_full.generator = (abstractConstEval (L + F) : X →ₗ[ℝ] X) +ᵥ T_N.generator := by
    rw [hgen_full, hgen_L, ← add_vadd, abstractConstEval_add,
      ContinuousLinearMap.toLinearMap_add, add_comm]
  exact ⟨S_L, S_full, hgen_L, hSL_pos, hSL_comp, hSL_neg, hgen_full, hgen_sum⟩

include hnorm he hTN_pos hTN_comp hL_pos hF_pos hΨ_neg

/-- **Theorem 3.3 (`\label{AbsTh1R0}`, `< 0` branch)**: under `(H1)`–`(H2)` and immediate
compactness of `T_N`, `ω(U) < 0 ↔ R₀ < 1`. -/
theorem growthBound_abstractFullSemigroup_lt_zero_iff :
    (abstractFdeSemigroup T_N hτ (L + F)).growthBound < 0 ↔
      abstractBasicReprodNumber T_N L F < 1 := by
  obtain ⟨S_L, S_full, hgen_L, hSL_pos, hSL_comp, hSL_neg, hgen_full, hgen_sum⟩ :=
    exists_coupledPerturbedSemigroups hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  have hLF_pos : IsPositiveLinearMap (L + F) := fun _ hφ ↦ add_nonneg (hL_pos hφ) (hF_pos hφ)
  rw [growthBound_abstractFdeSemigroup_lt_zero_iff hnorm T_N hTN_pos hTN_comp he hτ hLF_pos,
    ← hgen_sum, abstractBasicReprodNumber, abstractNextGenOp, ← hgen_L]
  exact spectralBound_lt_zero_iff_gelfandRadius_resolvent_lt_one hnorm he hSL_pos hSL_comp
    hSL_neg (IsPositiveLinearMap.abstractConstEval hF_pos) hgen_full

/-- **Theorem 3.3 (`\label{AbsTh1R0}`, `= 0` branch)**: under `(H1)`–`(H2)` and immediate
compactness of `T_N`, `ω(U) = 0 ↔ R₀ = 1`. -/
theorem growthBound_abstractFullSemigroup_eq_zero_iff :
    (abstractFdeSemigroup T_N hτ (L + F)).growthBound = 0 ↔
      abstractBasicReprodNumber T_N L F = 1 := by
  obtain ⟨S_L, S_full, hgen_L, hSL_pos, hSL_comp, hSL_neg, hgen_full, hgen_sum⟩ :=
    exists_coupledPerturbedSemigroups hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  have hLF_pos : IsPositiveLinearMap (L + F) := fun _ hφ ↦ add_nonneg (hL_pos hφ) (hF_pos hφ)
  rw [growthBound_abstractFdeSemigroup_eq_zero_iff hnorm T_N hTN_pos hTN_comp he hτ hLF_pos,
    ← hgen_sum, abstractBasicReprodNumber, abstractNextGenOp, ← hgen_L]
  exact spectralBound_eq_zero_iff_gelfandRadius_resolvent_eq_one hnorm he hSL_pos hSL_comp
    hSL_neg (IsPositiveLinearMap.abstractConstEval hF_pos) hgen_full

/-- **Theorem 3.3 (`\label{AbsTh1R0}`, `> 0` branch)**: under `(H1)`–`(H2)` and immediate
compactness of `T_N`, `0 < ω(U) ↔ 1 < R₀`. -/
theorem zero_lt_growthBound_abstractFullSemigroup_iff :
    0 < (abstractFdeSemigroup T_N hτ (L + F)).growthBound ↔
      1 < abstractBasicReprodNumber T_N L F := by
  obtain ⟨S_L, S_full, hgen_L, hSL_pos, hSL_comp, hSL_neg, hgen_full, hgen_sum⟩ :=
    exists_coupledPerturbedSemigroups hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  have hLF_pos : IsPositiveLinearMap (L + F) := fun _ hφ ↦ add_nonneg (hL_pos hφ) (hF_pos hφ)
  rw [zero_lt_growthBound_abstractFdeSemigroup_iff hnorm T_N hTN_pos hTN_comp he hτ hLF_pos,
    ← hgen_sum, abstractBasicReprodNumber, abstractNextGenOp, ← hgen_L]
  exact zero_lt_spectralBound_iff_one_lt_gelfandRadius_resolvent hnorm he hSL_pos hSL_comp
    hSL_neg (IsPositiveLinearMap.abstractConstEval hF_pos) hgen_full

/-- **Theorem 3.3 (`\label{AbsTh1R0}`, `SignType.sign` form on `EReal`)**: under `(H1)`–`(H2)` and
immediate compactness of `T_N`, `sign(ω(U)) = sign(R₀ - 1)` unconditionally. -/
theorem sign_growthBound_abstractFullSemigroup_eq :
    SignType.sign (abstractFdeSemigroup T_N hτ (L + F)).growthBound =
      SignType.sign (abstractBasicReprodNumber T_N L F - 1) := by
  obtain ⟨S_L, S_full, hgen_L, hSL_pos, hSL_comp, hSL_neg, hgen_full, hgen_sum⟩ :=
    exists_coupledPerturbedSemigroups hnorm he T_N hTN_pos hTN_comp hτ hL_pos hΨ_neg
  have hLF_pos : IsPositiveLinearMap (L + F) := fun _ hφ ↦ add_nonneg (hL_pos hφ) (hF_pos hφ)
  rw [sign_growthBound_abstractFdeSemigroup_eq hnorm T_N hTN_pos hTN_comp he hτ hLF_pos,
    ← hgen_sum, abstractBasicReprodNumber, abstractNextGenOp, ← hgen_L]
  exact sign_spectralBound_eq_sign_gelfandRadius_resolvent_sub_one hnorm he hSL_pos hSL_comp
    hSL_neg (IsPositiveLinearMap.abstractConstEval hF_pos) hgen_full

/-- **Theorem 3.3 (`\label{AbsTh1R0}`, `Real.sign` form)**: when `ω(U) ≠ ⊥`,
`Real.sign ω(U).toReal = Real.sign (R₀ - 1)`. -/
theorem realSign_growthBound_abstractFullSemigroup_eq
    (hU_ne : (abstractFdeSemigroup T_N hτ (L + F)).growthBound ≠ ⊥) :
    Real.sign (abstractFdeSemigroup T_N hτ (L + F)).growthBound.toReal =
      Real.sign (abstractBasicReprodNumber T_N L F - 1) := by
  rcases lt_trichotomy (abstractBasicReprodNumber T_N L F) 1 with hlt | heq | hgt
  · have hU := (growthBound_abstractFullSemigroup_lt_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg).mpr hlt
    rw [Real.sign_of_neg (EReal.toReal_neg hU hU_ne), Real.sign_of_neg (sub_neg.mpr hlt)]
  · have hU := (growthBound_abstractFullSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg).mpr heq
    rw [hU, EReal.toReal_zero, heq, sub_self, Real.sign_zero]
  · have hU := (zero_lt_growthBound_abstractFullSemigroup_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg).mpr hgt
    rw [Real.sign_of_pos
        (EReal.toReal_pos hU (abstractFdeSemigroup T_N hτ (L + F)).growthBound_lt_top.ne),
      Real.sign_of_pos (sub_pos.mpr hgt)]

/-- **Remark 3.1 (combined `< 1` threshold)**: for `t₀ > 0`, `r(U(t₀)) < 1 ↔ R₀ < 1`. -/
theorem gelfandRadius_abstractFullSemigroup_lt_one_iff {t₀ : ℝ} (ht₀ : 0 < t₀) :
    gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) < 1 ↔
      abstractBasicReprodNumber T_N L F < 1 :=
  (growthBound_lt_zero_iff_gelfandRadius_lt_one _ ht₀).symm.trans
    (growthBound_abstractFullSemigroup_lt_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg)

/-- **Remark 3.1 (combined `= 1` threshold)**: for `t₀ > 0`, `r(U(t₀)) = 1 ↔ R₀ = 1`. -/
theorem gelfandRadius_abstractFullSemigroup_eq_one_iff {t₀ : ℝ} (ht₀ : 0 < t₀) :
    gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) = 1 ↔
      abstractBasicReprodNumber T_N L F = 1 :=
  (growthBound_eq_zero_iff_gelfandRadius_eq_one _ ht₀).symm.trans
    (growthBound_abstractFullSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg)

/-- **Remark 3.1 (combined `> 1` threshold)**: for `t₀ > 0`, `1 < r(U(t₀)) ↔ 1 < R₀`. -/
theorem one_lt_gelfandRadius_abstractFullSemigroup_iff {t₀ : ℝ} (ht₀ : 0 < t₀) :
    1 < gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) ↔
      1 < abstractBasicReprodNumber T_N L F :=
  (zero_lt_growthBound_iff_one_lt_gelfandRadius _ ht₀).symm.trans
    (zero_lt_growthBound_abstractFullSemigroup_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg)

/-- **Remark 3.1 (combined `SignType.sign` form)**: for `t₀ > 0`,
`sign(r(U(t₀)) - 1) = sign(R₀ - 1)`. -/
theorem sign_gelfandRadius_abstractFullSemigroup_sub_one_eq {t₀ : ℝ} (ht₀ : 0 < t₀) :
    SignType.sign (gelfandRadius ((abstractFdeSemigroup T_N hτ (L + F)).realOperator t₀) - 1) =
      SignType.sign (abstractBasicReprodNumber T_N L F - 1) :=
  (sign_growthBound_abstractFullSemigroup_eq_sign_gelfandRadius_sub_one T_N hτ L F ht₀).symm.trans
    (sign_growthBound_abstractFullSemigroup_eq
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg)

/-- **Theorem 3.4 (`\label{AbsCompute}`, growth-bound characterization)**: for `μ > 0`,
`ω(U_μ) = 0 ↔ μ = R₀`. -/
theorem growthBound_abstractScaledSemigroup_eq_zero_iff :
    ∀ μ : ℝ, 0 < μ →
      ((abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F)).growthBound = 0 ↔
        μ = abstractBasicReprodNumber T_N L F) := fun μ hμ ↦ by
  have hμF_pos : IsPositiveLinearMap (μ⁻¹ • F) := fun _ hφ ↦
    smul_nonneg (inv_pos.mpr hμ).le (hF_pos hφ)
  rw [growthBound_abstractFullSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hμF_pos hΨ_neg,
    abstractBasicReprodNumber_smul_right T_N L F hμ, inv_mul_eq_one₀ hμ.ne', eq_comm]

/-- **Theorem 3.4 (`\label{AbsCompute}`, spectral-radius characterization)**: for `t₀ > 0` and
`μ > 0`, `r(U_μ(t₀)) = 1 ↔ μ = R₀`. -/
theorem gelfandRadius_abstractScaledSemigroup_eq_one_iff {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ μ : ℝ, 0 < μ →
      (gelfandRadius ((abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F)).realOperator t₀) = 1 ↔
        μ = abstractBasicReprodNumber T_N L F) := fun μ hμ ↦
  (growthBound_eq_zero_iff_gelfandRadius_eq_one _ ht₀).symm.trans
    (growthBound_abstractScaledSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg μ hμ)

/-- **Theorem 3.4 (`\label{AbsCompute}`, unique positive solution for `ω(U_μ) = 0`)**: if
`0 < R₀`, then `μ = R₀` is the unique positive solution of `ω(U_μ) = 0`. -/
theorem existsUnique_pos_growthBound_abstractScaledSemigroup_eq_zero
    (hR₀_pos : 0 < abstractBasicReprodNumber T_N L F) :
    ∃! μ : ℝ, 0 < μ ∧ (abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F)).growthBound = 0 :=
  ⟨abstractBasicReprodNumber T_N L F,
    ⟨hR₀_pos, (growthBound_abstractScaledSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg _ hR₀_pos).mpr rfl⟩,
    fun μ ⟨hμ, hω⟩ ↦ (growthBound_abstractScaledSemigroup_eq_zero_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg μ hμ).mp hω⟩

/-- **Theorem 3.4 (`\label{AbsCompute}`, unique positive solution for `r(U_μ(t₀)) = 1`)**: if
`0 < R₀`, then for any `t₀ > 0`, `μ = R₀` is the unique positive solution of `r(U_μ(t₀)) = 1`. -/
theorem existsUnique_pos_gelfandRadius_abstractScaledSemigroup_eq_one
    (hR₀_pos : 0 < abstractBasicReprodNumber T_N L F) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃! μ : ℝ, 0 < μ ∧
      gelfandRadius ((abstractFdeSemigroup T_N hτ (L + μ⁻¹ • F)).realOperator t₀) = 1 :=
  ⟨abstractBasicReprodNumber T_N L F,
    ⟨hR₀_pos, (gelfandRadius_abstractScaledSemigroup_eq_one_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg ht₀ _ hR₀_pos).mpr rfl⟩,
    fun μ ⟨hμ, hr⟩ ↦ (gelfandRadius_abstractScaledSemigroup_eq_one_iff
      hnorm he T_N hTN_pos hTN_comp hτ hL_pos hF_pos hΨ_neg ht₀ μ hμ).mp hr⟩

end MainTheorems

/-! ### Genuine infinite-dimensional intended-domain non-vacuity witness on `C(OnePoint ℕ, ℝ)` -/

section InfiniteDimensionalWitness

private lemma isCompactOperator_of_norm_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} {P : ℕ → E →L[ℝ] E}
    (hcomp : ∀ n, IsCompactOperator (P n : E → E))
    (hlim : Tendsto (fun n ↦ ‖T - P n‖) atTop (𝓝 0)) : IsCompactOperator (T : E → E) :=
  isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [norm_sub_rev] using hlim)) (Eventually.of_forall hcomp)

private def delayEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (θ : Set.Icc (-(1 : ℝ)) 0) : C(Set.Icc (-(1 : ℝ)) 0, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ c • φ θ
      map_add' := fun _ _ ↦ smul_add c _ _
      map_smul' := fun r φ ↦ by rw [RingHom.id_apply, ContinuousMap.smul_apply, smul_comm] }
    |c|
    (fun φ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm θ) (abs_nonneg c))

private lemma delayEval_constEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (θ : Set.Icc (-(1 : ℝ)) 0) :
    abstractConstEval (delayEval (E := E) c θ) = c • ContinuousLinearMap.id ℝ E := by
  ext x; rfl

private def witnessDelta (n : ℕ) : C(OnePoint ℕ, ℝ) :=
  OnePoint.continuousMapMkNat (fun k : ℕ ↦ if k = n then (1 : ℝ) else 0) 0 <|
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by simp [Nat.ne_of_gt hk]

@[simp] private lemma witnessDelta_apply_infty (n : ℕ) : witnessDelta n OnePoint.infty = 0 := rfl

@[simp] private lemma witnessDelta_apply_coe (n k : ℕ) :
    witnessDelta n (k : OnePoint ℕ) = if k = n then 1 else 0 := rfl

private lemma not_finiteDimensional_witness : ¬ FiniteDimensional ℝ C(OnePoint ℕ, ℝ) := by
  intro hfin
  have hli : LinearIndependent ℝ witnessDelta := by
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hev := congrArg (fun f : C(OnePoint ℕ, ℝ) ↦ f (n : OnePoint ℕ)) hsum
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, witnessDelta_apply_coe, mul_ite, mul_one, mul_zero,
      ContinuousMap.zero_apply] at hev
    simpa [hn] using hev
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

private def witnessUnit : C(OnePoint ℕ, ℝ) := ContinuousMap.const (OnePoint ℕ) (1 : ℝ)

private lemma isNormalCone_witness : IsNormalCone C(OnePoint ℕ, ℝ) :=
  ⟨1, zero_lt_one, fun f g hf hfg ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ ?_
    have hfx : 0 ≤ f x := hf x
    rw [Real.norm_eq_abs, abs_of_nonneg hfx]
    exact (hfg x).trans ((le_abs_self _).trans (g.norm_coe_le_norm x))⟩

private lemma witnessUnit_mem_interior :
    witnessUnit ∈ interior {f : C(OnePoint ℕ, ℝ) | 0 ≤ f} := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, zero_lt_one, fun g hg x ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hg
  have h1 : |g x - 1| < 1 := by
    simpa [witnessUnit, Real.norm_eq_abs] using (g - witnessUnit).norm_coe_le_norm x |>.trans_lt hg
  change 0 ≤ g x; linarith [(abs_lt.mp h1).1]

private def witnessEval (x : OnePoint ℕ) : C(OnePoint ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      C(OnePoint ℕ, ℝ) →ₗ[ℝ] ℝ)
    1 (fun f ↦ by rw [one_mul]; exact f.norm_coe_le_norm x)

private lemma abs_sub_infty_le (f : C(OnePoint ℕ, ℝ)) (n : ℕ) :
    |f n - f OnePoint.infty| ≤ 2 * ‖f‖ := by
  calc |f n - f OnePoint.infty| ≤ |f n| + |f OnePoint.infty| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm n) (f.norm_coe_le_norm OnePoint.infty)
    _ = 2 * ‖f‖ := by ring

private def witnessApplyFun (t : ℝ≥0) (f : C(OnePoint ℕ, ℝ)) : OnePoint ℕ → ℝ :=
  fun x ↦ x.elim (Real.exp (-(t : ℝ)) * f OnePoint.infty) fun n : ℕ ↦
    Real.exp (-(t : ℝ)) *
      (f OnePoint.infty + Real.exp (-(((n : ℝ) + 1) * (t : ℝ))) * (f n - f OnePoint.infty))

private lemma continuous_witnessApplyFun (t : ℝ≥0) (f : C(OnePoint ℕ, ℝ)) :
    Continuous (witnessApplyFun t f) := by
  rw [OnePoint.continuous_iff_from_nat]
  have hf_lim : Tendsto (fun n : ℕ ↦ f n - f OnePoint.infty) atTop (𝓝 0) := by
    simpa only [sub_self] using ((OnePoint.continuous_iff_from_nat f).mp f.continuous).sub
      (tendsto_const_nhds (x := f OnePoint.infty))
  have hterm : Tendsto
      (fun n : ℕ ↦ Real.exp (-(((n : ℝ) + 1) * (t : ℝ))) * (f n - f OnePoint.infty))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) t.coe_nonneg))))
      (tendsto_zero_iff_norm_tendsto_zero.mp hf_lim)
  simpa only [witnessApplyFun, OnePoint.elim_infty, OnePoint.elim_some, add_zero] using
    (tendsto_const_nhds.add hterm).const_mul (Real.exp (-(t : ℝ)))

private def witnessOp (t : ℝ≥0) : C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨witnessApplyFun t f, continuous_witnessApplyFun t f⟩
       map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ by
         induction x using OnePoint.rec with
         | infty =>
           simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, witnessApplyFun,
             OnePoint.elim_infty]; ring
         | coe n =>
           simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, witnessApplyFun,
             OnePoint.elim_some]; ring
       map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ by
         induction x using OnePoint.rec with
         | infty =>
           simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
             smul_eq_mul, witnessApplyFun, OnePoint.elim_infty]; ring
         | coe n =>
           simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
             smul_eq_mul, witnessApplyFun, OnePoint.elim_some]; ring } :
      C(OnePoint ℕ, ℝ) →ₗ[ℝ] C(OnePoint ℕ, ℝ))
    (Real.exp (-(t : ℝ)))
    (fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg f))).mpr
      fun x ↦ by
        induction x using OnePoint.rec with
        | infty =>
          change |Real.exp (-(t : ℝ)) * f OnePoint.infty| ≤ Real.exp (-(t : ℝ)) * ‖f‖
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm OnePoint.infty) (Real.exp_nonneg _)
        | coe n =>
          set a : ℝ := Real.exp (-(((n : ℝ) + 1) * (t : ℝ)))
          have ha1 : a ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) t.coe_nonneg))
          change |Real.exp (-(t : ℝ)) * (f OnePoint.infty + a * (f n - f OnePoint.infty))| ≤
            Real.exp (-(t : ℝ)) * ‖f‖
          rw [show f OnePoint.infty + a * (f n - f OnePoint.infty) =
              (1 - a) * f OnePoint.infty + a * f n by ring,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          calc |(1 - a) * f OnePoint.infty + a * f n|
              ≤ |(1 - a) * f OnePoint.infty| + |a * f n| := abs_add_le _ _
            _ = (1 - a) * |f OnePoint.infty| + a * |f n| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1),
                  abs_of_nonneg (Real.exp_nonneg _)]
            _ ≤ (1 - a) * ‖f‖ + a * ‖f‖ := add_le_add
                (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm OnePoint.infty) (sub_nonneg.mpr ha1))
                (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (Real.exp_nonneg _))
            _ = ‖f‖ := by ring)

@[simp] private lemma witnessOp_apply_infty (t : ℝ≥0) (f : C(OnePoint ℕ, ℝ)) :
    witnessOp t f OnePoint.infty = Real.exp (-(t : ℝ)) * f OnePoint.infty := rfl

@[simp] private lemma witnessOp_apply_coe (t : ℝ≥0) (f : C(OnePoint ℕ, ℝ)) (n : ℕ) :
    witnessOp t f n = Real.exp (-(t : ℝ)) *
      (f OnePoint.infty + Real.exp (-(((n : ℝ) + 1) * (t : ℝ))) * (f n - f OnePoint.infty)) := rfl

private lemma witnessOp_zero (f : C(OnePoint ℕ, ℝ)) : witnessOp 0 f = f :=
  ContinuousMap.ext fun x ↦ by induction x using OnePoint.rec <;> simp

private def witnessSemigroup : StronglyContinuousSemigroup C(OnePoint ℕ, ℝ) where
  toFun := witnessOp
  map_zero' := ContinuousLinearMap.ext witnessOp_zero
  map_add' s t := ContinuousLinearMap.ext fun f ↦ ContinuousMap.ext fun x ↦ by
    change witnessOp (s + t) f x = witnessOp s (witnessOp t f) x
    induction x using OnePoint.rec with
    | infty => simp only [witnessOp_apply_infty, NNReal.coe_add, neg_add, Real.exp_add]; ring
    | coe n =>
      simp only [witnessOp_apply_coe, witnessOp_apply_infty, NNReal.coe_add]
      have h1 : Real.exp (-(((n : ℝ) + 1) * ((s : ℝ) + (t : ℝ)))) =
          Real.exp (-(((n : ℝ) + 1) * (s : ℝ))) * Real.exp (-(((n : ℝ) + 1) * (t : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-((s : ℝ) + (t : ℝ))) = Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]; ring
  continuousAt_zero' f := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hf_lim : Tendsto (fun n : ℕ ↦ f n - f OnePoint.infty) atTop (𝓝 0) := by
      simpa only [sub_self] using ((OnePoint.continuous_iff_from_nat f).mp f.continuous).sub
        (tendsto_const_nhds (x := f OnePoint.infty))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hf_lim.eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / 4)))
    have ht1 : Tendsto (fun t : ℝ≥0 ↦ |Real.exp (-(t : ℝ)) - 1| * ‖f‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 ↦ |Real.exp (-(t : ℝ)) - 1| * ‖f‖) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ≥0))).tendsto
    have ht2 : Tendsto
        (fun t : ℝ≥0 ↦ |Real.exp (-((M : ℝ) * (t : ℝ))) - 1| * (2 * ‖f‖)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 ↦ |Real.exp (-((M : ℝ) * (t : ℝ))) - 1| * (2 * ‖f‖)) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ≥0))).tendsto
    filter_upwards [ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
      ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with t ht1' ht2'
    rw [witnessOp_zero, dist_eq_norm]
    refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_).trans_lt
      (by linarith : ε / 2 < ε)
    induction x using OnePoint.rec with
    | infty =>
      rw [ContinuousMap.sub_apply, witnessOp_apply_infty, Real.norm_eq_abs,
        show Real.exp (-(t : ℝ)) * f OnePoint.infty - f OnePoint.infty =
          (Real.exp (-(t : ℝ)) - 1) * f OnePoint.infty by ring, abs_mul]
      calc |Real.exp (-(t : ℝ)) - 1| * |f OnePoint.infty|
          ≤ |Real.exp (-(t : ℝ)) - 1| * ‖f‖ :=
            mul_le_mul_of_nonneg_left (f.norm_coe_le_norm OnePoint.infty) (abs_nonneg _)
        _ ≤ ε / 2 := by linarith
    | coe n =>
      set a : ℝ := Real.exp (-(((n : ℝ) + 1) * (t : ℝ)))
      have ha1 : a ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) t.coe_nonneg))
      have he1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
      rw [ContinuousMap.sub_apply, witnessOp_apply_coe, Real.norm_eq_abs,
        show Real.exp (-(t : ℝ)) * (f OnePoint.infty + a * (f n - f OnePoint.infty)) - f n =
          (Real.exp (-(t : ℝ)) - 1) * f n +
            Real.exp (-(t : ℝ)) * (a - 1) * (f n - f OnePoint.infty) by ring]
      have hp1 : |(Real.exp (-(t : ℝ)) - 1) * f n| ≤ ε / 4 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (abs_nonneg _)).trans ht1'.le
      have hp2 : |Real.exp (-(t : ℝ)) * (a - 1) * (f n - f OnePoint.infty)| ≤ ε / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos (sub_nonpos.mpr ha1),
          neg_sub]
        by_cases hnM : M ≤ n
        · have hfn : |f n - f OnePoint.infty| < ε / 4 := by simpa [Real.dist_eq] using hM n hnM
          have h1a : 1 - a ≤ 1 := by linarith [Real.exp_nonneg (-(((n : ℝ) + 1) * (t : ℝ)))]
          calc Real.exp (-(t : ℝ)) * (1 - a) * |f n - f OnePoint.infty|
              ≤ 1 * 1 * (ε / 4) := by gcongr
            _ = ε / 4 := by ring
        · push Not at hnM
          have hnM' : ((n : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnM
          have h1a : 1 - a ≤ |Real.exp (-((M : ℝ) * (t : ℝ))) - 1| := by
            have hle : Real.exp (-((M : ℝ) * (t : ℝ))) ≤ a :=
              Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hnM' t.coe_nonneg))
            have hle1 : Real.exp (-((M : ℝ) * (t : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg M) t.coe_nonneg))
            rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]; linarith
          calc Real.exp (-(t : ℝ)) * (1 - a) * |f n - f OnePoint.infty|
              ≤ 1 * |Real.exp (-((M : ℝ) * (t : ℝ))) - 1| * (2 * ‖f‖) := by
                gcongr; exact abs_sub_infty_le f n
            _ ≤ ε / 4 := by linarith
      calc |(Real.exp (-(t : ℝ)) - 1) * f n +
              Real.exp (-(t : ℝ)) * (a - 1) * (f n - f OnePoint.infty)|
          ≤ |(Real.exp (-(t : ℝ)) - 1) * f n| +
              |Real.exp (-(t : ℝ)) * (a - 1) * (f n - f OnePoint.infty)| := abs_add_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add hp1 hp2
        _ = ε / 2 := by ring

private lemma witnessSemigroup_hasGrowthBound : witnessSemigroup.HasGrowthBound (-1) 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
    rw [witnessSemigroup.realOperator_def, one_mul, neg_one_mul]
    have hnorm : ‖witnessOp t.toNNReal‖ ≤ Real.exp (-(t.toNNReal : ℝ)) :=
      LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _
    rwa [Real.coe_toNNReal t ht] at hnorm

private lemma isPositive_witnessSemigroup : witnessSemigroup.IsPositive := fun t f hf x ↦ by
  change 0 ≤ witnessOp t f x
  induction x using OnePoint.rec with
  | infty => rw [witnessOp_apply_infty]; exact mul_nonneg (Real.exp_nonneg _) (hf OnePoint.infty)
  | coe n =>
    rw [witnessOp_apply_coe]
    set a : ℝ := Real.exp (-(((n : ℝ) + 1) * (t : ℝ)))
    have ha1 : a ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) t.coe_nonneg))
    rw [show f OnePoint.infty + a * (f n - f OnePoint.infty) =
      (1 - a) * f OnePoint.infty + a * f n by ring]
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr ha1) (hf OnePoint.infty))
      (mul_nonneg (Real.exp_nonneg _) (hf n)))

private lemma isCompactOperator_smulRight_witness (ℓ : C(OnePoint ℕ, ℝ) →L[ℝ] ℝ)
    (v : C(OnePoint ℕ, ℝ)) :
    IsCompactOperator
      ((ℓ.smulRight v : C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ)) :
        C(OnePoint ℕ, ℝ) → C(OnePoint ℕ, ℝ)) := by
  change IsCompactOperator ⇑((ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ)
  rw [ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom ℓ).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ v)

private lemma isImmediatelyCompact_witnessSemigroup : witnessSemigroup.IsImmediatelyCompact := by
  rw [StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos]
  intro t ht
  let term : ℕ → C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ) := fun k ↦
    (Real.exp (-(((k : ℝ) + 1) * t)) •
      (witnessEval k - witnessEval OnePoint.infty)).smulRight (witnessDelta k)
  let P : ℕ → C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ) := fun M ↦
    Real.exp (-t) • ((witnessEval OnePoint.infty).smulRight witnessUnit +
      ∑ k ∈ Finset.range M, term k)
  have hP_comp : ∀ M : ℕ, IsCompactOperator (P M : C(OnePoint ℕ, ℝ) → C(OnePoint ℕ, ℝ)) := by
    intro M
    have hsum : IsCompactOperator
        ((∑ k ∈ Finset.range M, term k : C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ)) :
          C(OnePoint ℕ, ℝ) → C(OnePoint ℕ, ℝ)) := by
      induction M with
      | zero => simpa using (isCompactOperator_zero : IsCompactOperator (0 : C(OnePoint ℕ, ℝ) → _))
      | succ M ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (isCompactOperator_smulRight_witness _ _)
    exact ((isCompactOperator_smulRight_witness _ _).add hsum).smul (Real.exp (-t))
  have hP_bound : ∀ M : ℕ,
      ‖witnessSemigroup.realOperator t - P M‖ ≤ 2 * Real.exp (-(((M : ℝ) + 1) * t)) := fun M ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hsum_eval : ∀ y : OnePoint ℕ, (∑ k ∈ Finset.range M, term k) f y =
        ∑ k ∈ Finset.range M,
          Real.exp (-(((k : ℝ) + 1) * t)) * (f k - f OnePoint.infty) * witnessDelta k y :=
      fun y ↦ by simp [term, witnessEval]
    have hP_apply : ∀ y : OnePoint ℕ, P M f y =
        Real.exp (-t) * (f OnePoint.infty + (∑ k ∈ Finset.range M, term k) f y) := fun y ↦ by
      simp [P, witnessEval, witnessUnit, mul_add]
    induction x using OnePoint.rec with
    | infty =>
      have h0 : (witnessSemigroup.realOperator t - P M) f OnePoint.infty = 0 := by
        rw [sub_apply, ContinuousMap.sub_apply, witnessSemigroup.realOperator_def, hP_apply,
          hsum_eval]
        change witnessOp t.toNNReal f OnePoint.infty - _ = 0
        rw [witnessOp_apply_infty, Real.coe_toNNReal t ht.le]
        simp
      rw [h0, norm_zero]; positivity
    | coe n =>
      have hsum_n : (∑ k ∈ Finset.range M, term k) f n =
          if n < M then Real.exp (-(((n : ℝ) + 1) * t)) * (f n - f OnePoint.infty) else 0 := by
        rw [hsum_eval]
        simp only [witnessDelta_apply_coe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_range]
      rw [sub_apply, ContinuousMap.sub_apply, witnessSemigroup.realOperator_def, hP_apply, hsum_n]
      change ‖witnessOp t.toNNReal f n - _‖ ≤ _
      rw [witnessOp_apply_coe, Real.coe_toNNReal t ht.le]
      by_cases hnM : n < M
      · simp only [hnM, ↓reduceIte, sub_self, norm_zero]; positivity
      · simp only [hnM, ↓reduceIte, add_zero]
        rw [show Real.exp (-t) * (f OnePoint.infty + Real.exp (-(((n : ℝ) + 1) * t)) *
          (f n - f OnePoint.infty)) - Real.exp (-t) * f OnePoint.infty =
          Real.exp (-t) * (Real.exp (-(((n : ℝ) + 1) * t)) * (f n - f OnePoint.infty)) by ring,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _)]
        have hMn : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_lt hnM)
        have hexp_le : Real.exp (-(((n : ℝ) + 1) * t)) ≤ Real.exp (-(((M : ℝ) + 1) * t)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hMn ht.le))
        have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
        calc Real.exp (-t) * (Real.exp (-(((n : ℝ) + 1) * t)) * |f n - f OnePoint.infty|)
            ≤ 1 * (Real.exp (-(((M : ℝ) + 1) * t)) * (2 * ‖f‖)) := by
              gcongr; exact abs_sub_infty_le f n
          _ = 2 * Real.exp (-(((M : ℝ) + 1) * t)) * ‖f‖ := by ring
  refine isCompactOperator_of_norm_sub_tendsto_zero hP_comp <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hP_bound ?_
  have harg : Tendsto (fun M : ℕ ↦ -(((M : ℝ) + 1) * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp <|
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const ht
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul 2

/-- **Infinite-dimensional intended-domain non-vacuity witness**: on the infinite-dimensional
ordered Banach space `C(OnePoint ℕ, ℝ)`, there exist an interior cone point `e`, an immediately
compact positive `C₀`-semigroup `T_N`, and delayed positive operators `L` and `F` (`τ = 1`) jointly
satisfying every hypothesis of Theorems 3.2, 3.3, and 3.4 with `R₀ = 8 / 3 > 1`, `ω(U) > 0`, and
unique positive solution `μ = 8 / 3` of `r(U_μ(t₀)) = 1` for every `t₀ > 0`. -/
theorem exists_infiniteDimensional_abstractR0_witness :
    ¬ FiniteDimensional ℝ C(OnePoint ℕ, ℝ) ∧
      IsNormalCone C(OnePoint ℕ, ℝ) ∧
      ∃ (e : C(OnePoint ℕ, ℝ)) (T_N : StronglyContinuousSemigroup C(OnePoint ℕ, ℝ))
        (L F : C(Set.Icc (-(1 : ℝ)) 0, C(OnePoint ℕ, ℝ)) →L[ℝ] C(OnePoint ℕ, ℝ)),
        e ∈ interior {f : C(OnePoint ℕ, ℝ) | 0 ≤ f} ∧
          T_N.IsPositive ∧
          T_N.IsImmediatelyCompact ∧
          IsPositiveLinearMap L ∧
          IsPositiveLinearMap F ∧
          (abstractFdeSemigroup T_N zero_le_one L).growthBound < 0 ∧
          abstractBasicReprodNumber T_N L F = 8 / 3 ∧
          0 < abstractBasicReprodNumber T_N L F ∧
          1 < abstractBasicReprodNumber T_N L F ∧
          0 < (abstractFdeSemigroup T_N zero_le_one (L + F)).growthBound ∧
          (∀ t₀ : ℝ, 0 < t₀ →
            ∃! μ : ℝ, 0 < μ ∧
              gelfandRadius
                ((abstractFdeSemigroup T_N zero_le_one (L + μ⁻¹ • F)).realOperator t₀) = 1) := by
  let L := delayEval (E := C(OnePoint ℕ, ℝ)) (1 / 4 : ℝ) ⟨-(1 / 2), by norm_num, by norm_num⟩
  let F := delayEval (E := C(OnePoint ℕ, ℝ)) (2 : ℝ) ⟨-1, le_rfl, by norm_num⟩
  have hL_pos : IsPositiveLinearMap L := fun φ hφ ↦ by
    change 0 ≤ (1 / 4 : ℝ) • φ _; exact smul_nonneg (by norm_num) (hφ _)
  have hF_pos : IsPositiveLinearMap F := fun φ hφ ↦ by
    change 0 ≤ (2 : ℝ) • φ _; exact smul_nonneg (by norm_num) (hφ _)
  let S_L := witnessSemigroup.expShift (-(1 / 4 : ℝ))
  have hgen_L : S_L.generator = (abstractConstEval L : C(OnePoint ℕ, ℝ) →ₗ[ℝ] C(OnePoint ℕ, ℝ)) +ᵥ
      witnessSemigroup.generator := by
    dsimp only [S_L]
    rw [witnessSemigroup.generator_expShift]
    nth_rw 1 [← zero_vadd (C(OnePoint ℕ, ℝ) →ₗ[ℝ] C(OnePoint ℕ, ℝ)) witnessSemigroup.generator]
    rw [LinearPMap.subScalar_vadd]
    congr 1; ext f; rw [delayEval_constEval]; simp
  have hbSL : S_L.HasGrowthBound (-(3 / 4 : ℝ)) 1 := by
    convert witnessSemigroup_hasGrowthBound.expShift (lambda := -(1 / 4 : ℝ)) using 1
    norm_num
  have hSL_neg : S_L.growthBound < 0 :=
    (S_L.growthBound_le_of_hasGrowthBound hbSL).trans_lt
      (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num)
  have hΨ_neg : (abstractFdeSemigroup witnessSemigroup zero_le_one L).growthBound < 0 := by
    rw [growthBound_abstractFdeSemigroup_lt_zero_iff isNormalCone_witness witnessSemigroup
      isPositive_witnessSemigroup isImmediatelyCompact_witnessSemigroup witnessUnit_mem_interior
      zero_le_one hL_pos, ← hgen_L]
    exact S_L.spectralBound_generator_le_growthBound.trans_lt hSL_neg
  have h0_res : (0 : ℝ) ∈ S_L.generator.resolventSet :=
    zero_mem_resolventSet_generator_of_growthBound_lt_zero hSL_neg
  have hSL_unit : ∀ t : ℝ, 0 ≤ t →
      S_L.realOperator t witnessUnit = Real.exp (-(3 / 4 : ℝ) * t) • witnessUnit := fun t ht ↦ by
    dsimp only [S_L]
    rw [witnessSemigroup.expShift_realOperator_apply_of_nonneg (-(1 / 4 : ℝ)) t ht,
      witnessSemigroup.realOperator_def]
    ext x
    change Real.exp (-(-(1 / 4 : ℝ) * t)) * witnessOp t.toNNReal witnessUnit x = _
    induction x using OnePoint.rec with
    | infty =>
      rw [witnessOp_apply_infty, Real.coe_toNNReal t ht]
      change Real.exp (-(-(1 / 4 : ℝ) * t)) * (Real.exp (-t) * 1) = Real.exp (-(3 / 4 : ℝ) * t) * 1
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    | coe n =>
      rw [witnessOp_apply_coe, Real.coe_toNNReal t ht]
      change Real.exp (-(-(1 / 4 : ℝ) * t)) *
        (Real.exp (-t) * (1 + Real.exp (-(((n : ℝ) + 1) * t)) * (1 - 1))) =
        Real.exp (-(3 / 4 : ℝ) * t) * 1
      rw [sub_self, mul_zero, add_zero, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlim_unit : Tendsto
      (fun t : ℝ ↦ (1 / t) • (S_L.realOperator t witnessUnit - witnessUnit))
      (𝓝[>] 0) (𝓝 ((-(3 / 4 : ℝ)) • witnessUnit)) := by
    refine (((Real.tendsto_exp_mul_sub_one_div (-(3 / 4 : ℝ))).mono_left
      (nhdsGT_le_nhdsNE 0)).smul tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hSL_unit t ht.le, div_eq_inv_mul, mul_smul, sub_smul, one_smul, one_div]
  have hunit_dom : witnessUnit ∈ S_L.domain :=
    (S_L.mem_domain_iff_tendsto witnessUnit).mpr ⟨_, hlim_unit⟩
  have hunit_gen : S_L.generator
      ⟨witnessUnit, by rw [S_L.generator_domain]; exact hunit_dom⟩ =
      (-(3 / 4 : ℝ)) • witnessUnit :=
    S_L.generator_eq_of_tendsto hunit_dom hlim_unit
  have hK_unit :
      abstractNextGenOp witnessSemigroup L F witnessUnit = (8 / 3 : ℝ) • witnessUnit := by
    have hres := LinearPMap.resolvent_apply_of_apply_eq_smul h0_res
      ⟨witnessUnit, by rw [S_L.generator_domain]; exact hunit_dom⟩ hunit_gen
    rw [abstractNextGenOp, ← hgen_L, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hres, delayEval_constEval]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    norm_num
  have hK_pow : ∀ n : ℕ, ((abstractNextGenOp witnessSemigroup L F) ^ n) witnessUnit =
      (8 / 3 : ℝ) ^ n • witnessUnit := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hK_unit, smul_smul, ← pow_succ]
  have hunit_norm : ‖witnessUnit‖ = 1 := by simp [witnessUnit]
  have hR₀_ge : 8 / 3 ≤ abstractBasicReprodNumber witnessSemigroup L F := by
    refine ge_of_tendsto (tendsto_gelfandRadius (abstractNextGenOp witnessSemigroup L F)) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hle : (8 / 3 : ℝ) ^ n ≤ ‖(abstractNextGenOp witnessSemigroup L F) ^ n‖ := by
      have h1 := ((abstractNextGenOp witnessSemigroup L F) ^ n).le_opNorm witnessUnit
      rw [hK_pow n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hunit_norm,
        mul_one, mul_one] at h1
      exact h1
    have hrpow := Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) hn] at hrpow
  have hR₀_le : abstractBasicReprodNumber witnessSemigroup L F ≤ 8 / 3 := by
    calc abstractBasicReprodNumber witnessSemigroup L F
        ≤ ‖abstractNextGenOp witnessSemigroup L F‖ := gelfandRadius_le_norm _
      _ ≤ ‖abstractConstEval F‖ * ‖S_L.generator.resolvent 0‖ := by
          rw [abstractNextGenOp, ← hgen_L]; exact norm_mul_le _ _
      _ ≤ 2 * (1 / (0 - -(3 / 4 : ℝ))) := by
          refine mul_le_mul ?_ (S_L.norm_generator_resolvent_le hbSL (by norm_num))
            (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
          rw [delayEval_constEval]
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
          simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_refl]
      _ = 8 / 3 := by norm_num
  have hR₀_eq : abstractBasicReprodNumber witnessSemigroup L F = 8 / 3 :=
    le_antisymm hR₀_le hR₀_ge
  have hR₀_pos : 0 < abstractBasicReprodNumber witnessSemigroup L F := by linarith
  have hR₀_gt1 : 1 < abstractBasicReprodNumber witnessSemigroup L F := by linarith
  have hU_pos : 0 < (abstractFdeSemigroup witnessSemigroup zero_le_one (L + F)).growthBound :=
    (zero_lt_growthBound_abstractFullSemigroup_iff isNormalCone_witness
      witnessUnit_mem_interior witnessSemigroup isPositive_witnessSemigroup
      isImmediatelyCompact_witnessSemigroup zero_le_one hL_pos hF_pos hΨ_neg).mpr hR₀_gt1
  exact ⟨not_finiteDimensional_witness, isNormalCone_witness,
    witnessUnit, witnessSemigroup, L, F, witnessUnit_mem_interior, isPositive_witnessSemigroup,
    isImmediatelyCompact_witnessSemigroup, hL_pos, hF_pos, hΨ_neg, hR₀_eq, hR₀_pos, hR₀_gt1,
    hU_pos, fun t₀ ht₀ ↦
      existsUnique_pos_gelfandRadius_abstractScaledSemigroup_eq_one isNormalCone_witness
        witnessUnit_mem_interior witnessSemigroup isPositive_witnessSemigroup
        isImmediatelyCompact_witnessSemigroup zero_le_one hL_pos hF_pos hΨ_neg hR₀_pos ht₀⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2302_12613

end
