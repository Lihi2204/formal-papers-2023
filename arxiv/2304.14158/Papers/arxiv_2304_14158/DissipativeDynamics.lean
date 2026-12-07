module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_14158.LikelihoodsBipotentials

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Dissipative Hamiltonian Dynamics, Equivalent Formulations, and Energy Balance

This module formalizes Section 3 of Marius Buliga, *Dissipation and the information content of the
deviation from hamiltonian dynamics* (`arXiv:2304.14158v2`, Version: 27.04.2023): dissipative
Hamiltonian dynamics, `Gap(z, t)`, equivalent TVS formulations (`formclear_tfae`), Bastiani `C¹`
continuity (`continuousOn_partialT_of_contDiffBastianiOn`,
`continuousOn_dualitySymplecticForm_sub_symplecticGradient_of_contDiffBastianiOn`), energy balance
(`energy_balance`, `energy_balance_real`), dissipation equality, instantaneous dissipation
inequality, and minimal information/dissipation principles (`minimal_dissipation_principle`,
`minimal_dissipation_autonomous`).

## Source correspondence

* Definition 3.1, Eqs. (4)–(5) (`main.tex:350-369`):
  `isDissipativeSolution_def`, `isDissipativeSolution_iff_{components,velocity}`.
* Eq. (8) and Theorem 3.2 (`main.tex:383-422`): `mem_gapSet_iff_*`,
  `isDissipativeSolution_iff_{rightInclusion,leftInclusion,gapSet,bipotential_eq}`,
  `formclear_tfae`.
* Definition 3.3 (Eq. (14)) and Theorem 3.4 (Eqs. (15)–(18)) (`main.tex:430-490`):
  `dissipationFunctional_eq_realDissipationFunctional`, `energy_balance{,_real}`,
  `deriv_hamiltonian_sub_partialT_nonpos_of_isDissipativeSolution`,
  `infoContentGap_eq_dissipationFunctional_add_sub`, `minimal_infoContentGap`,
  `minimal_dissipation_{principle,autonomous}`.

## Formalization notes

* In Theorem 3.4(b) (Eq. (16), `main.tex:454`) and its proof (`main.tex:479, 488`), the
  `-\int_0^t \frac{\partial H}{\partial t}(c(\tau), \tau)\, d\tau` term from Eq. (15)
  (`main.tex:448`) is omitted. `minimal_dissipation_principle` restores it for time-dependent
  `H`, while `minimal_dissipation_autonomous` recovers Eq. (16) when `∂H/∂t = 0`.
* In Eq. (17) (`main.tex:474`), the momentum slot of `\dot{c} - XH(c, t)` prints
  `-\dot{p}(\tau) - \frac{\partial H}{\partial q}(c(\tau), \tau)` instead of
  `\dot{p}(\tau) + \frac{\partial H}{\partial q}(c(\tau), \tau)` (`main.tex:471, 478`).
  Formalized faithfully using `dc τ - symplecticGradient B H (c τ) τ` in `infoContentGap`.
* Bastiani `C¹` regularity (`LocallyConvex.ContDiffBastianiOn 1`), `HasDerivAt`, and
  `ContinuousOn dc` are made explicit so partial derivatives, chain rules, and integrals are
  well-defined on locally convex spaces.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open MeasureTheory TauCeti

/-! ### Dissipative Hamiltonian evolution equations -/

section DissipativeSystem

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Defining characterization of `IsDissipativeSolution`. -/
theorem isDissipativeSolution_def [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P] (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z₀ : Q × P) (T : ℝ) (c η : ℝ → Q × P) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (symplecticGradient B H (c t) t + η t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, π (c t) (symplecticGradient B H (c t) t + η t) (η t) = 1) :=
  Iff.rfl

/-- Uniqueness of `HasDerivAt` in any Hausdorff real topological vector space. -/
theorem hasDerivAt_unique_tvs {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] {g : ℝ → G} {y₀ y₁ : G} {t : ℝ}
    (h₀ : HasDerivAt g y₀ t) (h₁ : HasDerivAt g y₁ t) : y₀ = y₁ :=
  (hasDerivAt_iff_hasDirectionalDerivAt_one.mp h₀).unique
    (hasDerivAt_iff_hasDirectionalDerivAt_one.mp h₁)

/-- Component form of the dissipative Hamiltonian dynamics on real topological vector spaces:
`q'(t) = ∂H/∂p + η_q`, `p'(t) = -∂H/∂q + η_p`, and `π(c(t), c'(t), η(t)) = 1`. -/
theorem isDissipativeSolution_iff_components
    [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P] (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z₀ : Q × P) (T : ℝ)
    (c η : ℝ → Q × P) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivAt (fun τ : ℝ ↦ (c τ).1) (partialP B H (c t).1 (c t).2 t + (η t).1) t ∧
            HasDerivAt (fun τ : ℝ ↦ (c τ).2) (-partialQ B H (c t).1 (c t).2 t + (η t).2) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, π (c t) (symplecticGradient B H (c t) t + η t) (η t) = 1) := by
  simp only [isDissipativeSolution_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun t _ ↦ ?_
  simpa [symplecticGradient_apply] using
    (hasDerivAt_prod_iff (f := c) (df := symplecticGradient B H (c t) t + η t) (t := t))

/-- Given a curve `c` with velocity `dc` on `[0, T]` in real Hausdorff topological vector spaces
`Q, P`, `(c, η)` solves the dissipative Hamiltonian system if and only if `c(0) = z₀`,
`η(t) = dc(t) - XH(c(t), t)`, and `π(c(t), dc(t), dc(t) - XH(c(t), t)) = 1` for `t ∈ [0, T]`. -/
theorem isDissipativeSolution_iff_velocity
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q] [T2Space Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [T2Space P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, π (c t) (dc t) (dc t - symplecticGradient B H (c t) t) = 1) := by
  refine ⟨fun ⟨hz₀, hderiv, hpi⟩ ↦ ⟨hz₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun ⟨hz₀, heta, hpi⟩ ↦ ⟨hz₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [hasDerivAt_unique_tvs (hdc t ht) (hderiv t ht), add_sub_cancel_left]
  · rw [hasDerivAt_unique_tvs (hdc t ht) (hderiv t ht), add_sub_cancel_left]; exact hpi t ht
  · rw [show symplecticGradient B H (c t) t + η t =
    dc t by rw [heta t ht, add_sub_cancel]]; exact hdc t ht
  · rw [show symplecticGradient B H (c t) t + η t =
    dc t by rw [heta t ht, add_sub_cancel], heta t ht]; exact hpi t ht

end DissipativeSystem

/-! ### Gap sets and equivalent formulations of dissipative evolution -/

section EquivalentFormulations

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Membership characterization of `gapSet`. -/
@[simp, grind =]
theorem mem_gapSet_iff (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (z z'' : Q × P) (t : ℝ) :
    z'' ∈ gapSet B H d π z t ↔
      z'' ∈ rightSubgradient d (fun w ↦ bipotentialOf d π z w z'')
        (z'' + symplecticGradient B H z t) :=
  Iff.rfl

/-- `z'' ∈ Gap(z, t)` if and only if `b_d(z, z'' + XH(z, t), z'') = d(z'' + XH(z, t), z'')`. -/
theorem mem_gapSet_iff_bipotential_eq [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    (z z'' : Q × P) (t : ℝ) :
    z'' ∈ gapSet B H d π z t ↔
      bipotentialOf d π z (z'' + symplecticGradient B H z t) z'' =
        (d (z'' + symplecticGradient B H z t) z'' : EReal) := by
  have hb := ((isLikelihood_iff_isBipotential hdL hdR hπ.mem_Icc).1 hπ z).toIsWeakBipotential
  exact (hb.eq_duality_iff_mem_subdifferential_left
    (z'' + symplecticGradient B H z t) z'').symm

/-- `z'' ∈ Gap(z, t)` if and only if `π(z, z'' + XH(z, t), z'') = 1`. -/
theorem mem_gapSet_iff_likelihood_eq_one [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    (z z'' : Q × P) (t : ℝ) :
    z'' ∈ gapSet B H d π z t ↔ π z (z'' + symplecticGradient B H z t) z'' = 1 := by
  rw [mem_gapSet_iff_bipotential_eq (B := B) (H := H) hdL hdR hπ, bipotentialOf_def,
    infoContent3_def]
  have hiff : infoContent (π z) (z'' + symplecticGradient B H z t) z'' +
      (d (z'' + symplecticGradient B H z t) z'' : EReal) =
      (d (z'' + symplecticGradient B H z t) z'' : EReal) ↔
      infoContent (π z) (z'' + symplecticGradient B H z t) z'' = 0 := by
    induction infoContent (π z) (z'' + symplecticGradient B H z t) z'' with
    | bot => rw [EReal.bot_add]; exact iff_of_false (EReal.coe_ne_bot _).symm EReal.bot_ne_zero
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
             exact iff_of_false (EReal.coe_ne_top _).symm EReal.top_ne_zero
    | coe r =>
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, infoContent_eq_zero_iff]

/-- Duality-invariance identity: `b_d(z, z', z'') - d(z', z'') = I(z, z', z'')`. -/
theorem bipotentialOf_sub_duality_eq_infoContent (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) :
    bipotentialOf d π z z' z'' - (d z' z'' : EReal) = infoContent3 π z z' z'' := by
  rw [bipotentialOf_def]
  induction infoContent3 π z z' z'' with
  | bot => simp
  | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.top_sub_coe _
  | coe r => rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- Duality-invariance identity:
`b_d(z, z', z'') - d(z', z'') = b_ω^π(z, z', z'') - ω(z', z'')`. -/
theorem bipotentialOf_sub_duality_eq_sympBipotential
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) :
    bipotentialOf d π z z' z'' - (d z' z'' : EReal) =
      sympBipotential hB π z z' z'' - (dualitySymplecticForm hB z' z'' : EReal) := by
  rw [bipotentialOf_sub_duality_eq_infoContent, sympBipotential_def, ← bipotentialOf_def,
    bipotentialOf_sub_duality_eq_infoContent]

section TVSEquivalences

variable [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q] [T2Space Q]
  [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [T2Space P]

/-- **Equivalent formulation (a) (right dynamical inclusion)**:
`c'(t) - XH(c(t), t) ∈ ∂_d^R b_d(c(t), ·, c'(t) - XH(c(t), t))(c'(t))`. -/
theorem isDissipativeSolution_iff_rightInclusion
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, dc t - symplecticGradient B H (c t) t ∈
          rightSubgradient d
            (fun w ↦ bipotentialOf d π (c t) w (dc t -
              symplecticGradient B H (c t) t)) (dc t)) := by
  rw [isDissipativeSolution_iff_velocity hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hgap := mem_gapSet_iff_likelihood_eq_one (B := B) (H := H) hdL hdR hπ (c t)
    (dc t - symplecticGradient B H (c t) t) t
  rw [mem_gapSet_iff, sub_add_cancel] at hgap; exact hgap.symm

/-- **Equivalent formulation (b) (left dynamical inclusion)**:
`c'(t) ∈ ∂_d^L b_d(c(t), c'(t), ·)(c'(t) - XH(c(t), t))`. -/
theorem isDissipativeSolution_iff_leftInclusion
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, dc t ∈ leftSubgradient d
          (fun w ↦ bipotentialOf d π (c t) (dc t) w) (dc t - symplecticGradient B H (c t) t)) := by
  rw [isDissipativeSolution_iff_rightInclusion hdL hdR hπ hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hb := ((isLikelihood_iff_isBipotential hdL hdR hπ.mem_Icc).1 hπ (c t)).toIsWeakBipotential
  rw [rightSubgradient_def, leftSubgradient_def, ← hb.eq_duality_iff_mem_subdifferential_left,
    ← hb.eq_duality_iff_mem_subdifferential_right]

/-- **Equivalent formulation (c) (constraint with Hamiltonian drift)**:
`c'(t) - XH(c(t), t) ∈ Gap(c(t), t)`. -/
theorem isDissipativeSolution_iff_gapSet
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, dc t -
          symplecticGradient B H (c t) t ∈ gapSet B H d π (c t) t) := by
  rw [isDissipativeSolution_iff_rightInclusion hdL hdR hπ hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [mem_gapSet_iff, sub_add_cancel]

/-- **Equivalent formulation (d) (implicit bipotential evolution)**:
`b_d(c(t), c'(t), c'(t) - XH(c(t), t)) = d(c'(t), c'(t) - XH(c(t), t))`. -/
theorem isDissipativeSolution_iff_bipotential_eq
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H π z₀ T c η ↔
      c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          bipotentialOf d π (c t) (dc t) (dc t - symplecticGradient B H (c t) t) =
            (d (dc t) (dc t - symplecticGradient B H (c t) t) : EReal)) := by
  rw [isDissipativeSolution_iff_gapSet hdL hdR hπ hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hmem := mem_gapSet_iff_bipotential_eq (B := B) (H := H) hdL hdR hπ (c t)
    (dc t - symplecticGradient B H (c t) t) t
  rwa [sub_add_cancel] at hmem

/-- Five-way TFAE summarizing all equivalent formulations of the dissipative evolution problem. -/
theorem formclear_tfae
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ} {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π)
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    List.TFAE
      [ IsDissipativeSolution B H π z₀ T c η,
        c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T, dc t - symplecticGradient B H (c t) t ∈
            rightSubgradient d
              (fun w ↦ bipotentialOf d π (c t) w (dc t - symplecticGradient B H (c t) t)) (dc t)),
        c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T, dc t ∈ leftSubgradient d
            (fun w ↦ bipotentialOf d π (c t) (dc t) w) (dc t - symplecticGradient B H (c t) t)),
        c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T, dc t - symplecticGradient B H (c t) t ∈ gapSet B H d π (c t) t),
        c 0 = z₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T,
            bipotentialOf d π (c t) (dc t) (dc t - symplecticGradient B H (c t) t) =
              (d (dc t) (dc t - symplecticGradient B H (c t) t) : EReal)) ] := by
  tfae_have 1 ↔ 2 := isDissipativeSolution_iff_rightInclusion hdL hdR hπ hdc
  tfae_have 1 ↔ 3 := isDissipativeSolution_iff_leftInclusion hdL hdR hπ hdc
  tfae_have 1 ↔ 4 := isDissipativeSolution_iff_gapSet hdL hdR hπ hdc
  tfae_have 1 ↔ 5 := isDissipativeSolution_iff_bipotential_eq hdL hdR hπ hdc
  tfae_finish

end TVSEquivalences

end EquivalentFormulations

/-! ### Dissipation functional, energy balance, and minimal dissipation principle -/

section EnergyBalance

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- `dissipationFunctional` is unconditionally nonnegative. -/
theorem dissipationFunctional_nonneg {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (c dc : ℝ → Q × P) (t : ℝ) :
    0 ≤ dissipationFunctional hB H π c dc t :=
  EReal.coe_ennreal_nonneg _

/-- `infoContentGap` is unconditionally nonnegative. -/
theorem infoContentGap_nonneg (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (c dc : ℝ → Q × P) (t : ℝ) :
    0 ≤ infoContentGap B H π c dc t :=
  EReal.coe_ennreal_nonneg _

/-- For any tempered likelihood `π` and `0 ≤ t`, `realDissipationFunctional` is nonnegative. -/
theorem realDissipationFunctional_nonneg [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (H : (Q × P) → ℝ → ℝ)
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsTemperedLikelihood hB π) (c dc : ℝ → Q × P)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ realDissipationFunctional hB H π c dc t := by
  rw [realDissipationFunctional_def, intervalIntegral.integral_of_le ht]
  refine integral_nonneg fun τ ↦ EReal.toReal_nonneg ?_
  exact (isTemperedLikelihood_iff_sympBipotential_nonneg hB hπ.1).1 hπ _ _ _

/-- Fundamental Hamiltonian identity along any curve `c` with velocity `dc`:
`-ω(dc(t), dc(t) - XH(c(t), t)) = d/dt H(c(t), t) - ∂H/∂t(c(t), t)`. -/
theorem neg_dualitySymplecticForm_sub_symplecticGradient
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) {H : (Q × P) → ℝ → ℝ}
    {c dc : ℝ → Q × P} {t : ℝ} (hcr : HasHamiltonianChainRule B H c dc t) :
    -(dualitySymplecticForm hB (dc t) (dc t - symplecticGradient B H (c t) t)) =
      deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t := by
  have hlin : dualitySymplecticForm hB (dc t) (dc t - symplecticGradient B H (c t) t) =
      dualitySymplecticForm hB (dc t) (dc t) -
        dualitySymplecticForm hB (dc t) (symplecticGradient B H (c t) t) :=
    map_sub ((dualitySymplecticForm hB).toBilinForm (dc t)) (dc t) (symplecticGradient B H (c t) t)
  rw [hlin, (dualitySymplecticForm hB).self_eq_zero, zero_sub, neg_neg,
    (hcr.hasDerivAt_symplectic hB).deriv, add_sub_cancel_left]

/-- Continuity of `τ ↦ ∂H/∂t(c(τ), τ)` along a differentiable curve `c` for Bastiani `C¹` `H`. -/
theorem continuousOn_partialT_of_contDiffBastianiOn
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {c dc : ℝ → Q × P} {s : Set ℝ}
    (hc : ∀ τ ∈ s, HasDerivAt c (dc τ) τ) (hcU : ∀ τ ∈ s, (c τ, τ) ∈ U) :
    ContinuousOn (fun τ : ℝ ↦ partialT H (c τ).1 (c τ).2 τ) s := by
  have hcont_dir := (LocallyConvex.contDiffBastianiOn_zero _ _).1
    ((LocallyConvex.contDiffBastianiOn_succ _ _).1 hH).2
  have hc_cont : ContinuousOn c s := fun τ hτ ↦
    (hc τ hτ).hasFDerivAt.continuousAt.continuousWithinAt
  have hmap : ContinuousOn (fun τ : ℝ ↦ ((c τ, τ), (((0 : Q), (0 : P)), (1 : ℝ)))) s :=
    (hc_cont.prodMk continuousOn_id).prodMk continuousOn_const
  refine (hcont_dir.comp hmap fun τ hτ ↦ ⟨hcU τ hτ, Set.mem_univ _⟩).congr fun τ hτ ↦ ?_
  rw [partialT_eq_of_hasPartialT (hasPartialT_of_contDiffBastianiOn hH hU (hcU τ hτ)),
    LocallyConvex.bastianiDerivCLM_apply]; rfl

/-- Continuity of `τ ↦ ω(dc(τ), dc(τ) - XH(c(τ), τ))` along a `C¹` curve `c` for Bastiani
`C¹` `H`. -/
theorem continuousOn_dualitySymplecticForm_sub_symplecticGradient_of_contDiffBastianiOn
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {c dc : ℝ → Q × P} {s : Set ℝ}
    (hc : ∀ τ ∈ s, HasDerivAt c (dc τ) τ) (hdc_cont : ContinuousOn dc s)
    (hcU : ∀ τ ∈ s, (c τ, τ) ∈ U) :
    ContinuousOn (fun τ : ℝ ↦ dualitySymplecticForm hPair.nondegenerate (dc τ)
      (dc τ - symplecticGradient B H (c τ) τ)) s := by
  have hcont_dir := ((LocallyConvex.contDiffBastianiOn_zero _ _).1
    ((LocallyConvex.contDiffBastianiOn_succ _ _).1 hH).2).neg
  have hc_cont : ContinuousOn c s := fun τ hτ ↦
    (hc τ hτ).hasFDerivAt.continuousAt.continuousWithinAt
  have hmap : ContinuousOn (fun τ : ℝ ↦ ((c τ, τ), (dc τ, (0 : ℝ)))) s :=
    (hc_cont.prodMk continuousOn_id).prodMk (hdc_cont.prodMk continuousOn_const)
  refine (hcont_dir.comp hmap fun τ hτ ↦ ⟨hcU τ hτ, Set.mem_univ _⟩).congr fun τ hτ ↦ ?_
  have hneg := neg_dualitySymplecticForm_sub_symplecticGradient hPair.nondegenerate
    (hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hc τ hτ) (hcU τ hτ))
  let DF := LocallyConvex.bastianiDerivCLM hH hU (hcU τ hτ)
  have h1 : deriv (fun τ' : ℝ ↦ H (c τ') τ') τ = DF (dc τ, (1 : ℝ)) := by
    have hcurve : HasDerivAt (fun τ' : ℝ ↦ (c τ', τ')) (dc τ, (1 : ℝ)) τ :=
      hasDerivAt_prod_iff.mpr ⟨hc τ hτ, hasDerivAt_id τ⟩
    refine HasDerivAt.deriv ?_
    rw [hasDerivAt_iff_hasDirectionalDerivAt_one, LocallyConvex.bastianiDerivCLM_apply]
    exact (hasDerivAt_iff_hasDirectionalDerivAt_one.mp hcurve).comp hH hU (hcU τ hτ)
  have h2 : partialT H (c τ).1 (c τ).2 τ = DF (((0 : Q), (0 : P)), (1 : ℝ)) :=
    partialT_eq_of_hasPartialT (hasPartialT_of_contDiffBastianiOn hH hU (hcU τ hτ))
  have h3 : DF (dc τ, (1 : ℝ)) = DF (dc τ, (0 : ℝ)) + DF (((0 : Q), (0 : P)), (1 : ℝ)) := by
    rw [← map_add]; congr 1; ext <;> simp
  have hval : dualitySymplecticForm hPair.nondegenerate (dc τ)
      (dc τ - symplecticGradient B H (c τ) τ) = -(DF (dc τ, (0 : ℝ))) := by linarith
  rw [hval, LocallyConvex.bastianiDerivCLM_apply]; rfl

private lemma toENNReal_add_ofReal_eq (I : EReal) (ω : ℝ) (hI : 0 ≤ I) (hb : 0 ≤ I + (ω : EReal)) :
    I.toENNReal + ENNReal.ofReal ω = (I + (ω : EReal)).toENNReal + ENNReal.ofReal (-ω) := by
  induction I with
  | bot => exact absurd hI (not_le_of_gt (EReal.bot_lt_coe 0))
  | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot ω)]; simp
  | coe r =>
    rw [← EReal.coe_add] at hb ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hI hb
    have hcoe : ∀ x : ℝ, (x : EReal).toENNReal = ENNReal.ofReal x := fun x ↦ by
      simp [EReal.toENNReal, ENNReal.ofReal]
    rw [hcoe r, hcoe (r + ω)]
    rcases le_total 0 ω with hω | hω
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hω), add_zero, ← ENNReal.ofReal_add hI hω]
    · rw [ENNReal.ofReal_of_nonpos hω, add_zero, ← ENNReal.ofReal_add hb (neg_nonneg.2 hω)]
      congr 1; ring

private lemma infoContentGap_eq_dissipationFunctional_add_sub_of_integrable
    [TopologicalSpace Q] [TopologicalSpace P] {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {H : (Q × P) → ℝ → ℝ} {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hB π) {c' dc' : ℝ → Q × P} {t : ℝ} (ht0 : 0 ≤ t)
    (hcr : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasHamiltonianChainRule B H c' dc' τ)
    (hintT : IntervalIntegrable (fun τ : ℝ ↦ partialT H (c' τ).1 (c' τ).2 τ) volume 0 t)
    (hintω : IntervalIntegrable (fun τ : ℝ ↦
      dualitySymplecticForm hB (dc' τ) (dc' τ - symplecticGradient B H (c' τ) τ)) volume 0 t) :
    infoContentGap B H π c' dc' t =
      dissipationFunctional hB H π c' dc' t +
        ((H (c' t) t - H (c' 0) 0 - ∫ τ in (0 : ℝ)..t, partialT H (c' τ).1 (c' τ).2 τ : ℝ) :
          EReal) := by
  set I : ℝ → EReal := fun τ ↦
    infoContent3 π (c' τ) (dc' τ) (dc' τ - symplecticGradient B H (c' τ) τ)
  set ω : ℝ → ℝ := fun τ ↦
    dualitySymplecticForm hB (dc' τ) (dc' τ - symplecticGradient B H (c' τ) τ)
  have hae1 : AEMeasurable (fun τ : ℝ ↦ ENNReal.ofReal (ω τ)) (volume.restrict (Set.Ioc 0 t)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hintω.1.aemeasurable
  have hae2 : AEMeasurable (fun τ : ℝ ↦ ENNReal.ofReal (-ω τ)) (volume.restrict (Set.Ioc 0 t)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hintω.1.neg.aemeasurable
  have hlint : (∫⁻ τ in Set.Ioc (0 : ℝ) t, (I τ).toENNReal) +
      (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ω τ)) =
      (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        (sympBipotential hB π (c' τ) (dc' τ) (dc' τ - symplecticGradient B H (c' τ) τ)).toENNReal) +
      (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (-ω τ)) := by
    rw [← lintegral_add_right' _ hae1, ← lintegral_add_right' _ hae2]
    refine lintegral_congr fun τ ↦ ?_
    have hI : 0 ≤ I τ := infoContent_nonneg_of_le_one (hπ.1.mem_Icc _ _ _).2
    have hsymp := sympBipotential_def hB π (c' τ) (dc' τ) (dc' τ - symplecticGradient B H (c' τ) τ)
    have hb : 0 ≤ I τ + (ω τ : EReal) := by
      rw [← hsymp]; exact (isTemperedLikelihood_iff_sympBipotential_nonneg hB hπ.1).1 hπ _ _ _
    rw [hsymp]; exact toENNReal_add_ofReal_eq (I τ) (ω τ) hI hb
  have hfin1 : (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ω τ)) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun τ ↦ Real.ofReal_le_eNorm _) hintω.1.hasFiniteIntegral).ne
  have hfin2 : (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (-ω τ)) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun τ ↦ Real.ofReal_le_eNorm _)
      hintω.1.neg.hasFiniteIntegral).ne
  have hreal_diff : ((∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (-ω τ)).toReal : ℝ) -
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ω τ)).toReal : ℝ) =
      H (c' t) t - H (c' 0) 0 - ∫ τ in (0 : ℝ)..t, partialT H (c' τ).1 (c' τ).2 τ := by
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ H (c' s) s) (partialT H (c' τ).1 (c' τ).2 τ + -ω τ) τ := by
      intro τ hτ; rw [Set.uIcc_of_le ht0] at hτ
      have hneg := neg_dualitySymplecticForm_sub_symplecticGradient hB (hcr τ hτ)
      have hcr_d := ((hcr τ hτ).hasDerivAt_symplectic hB).deriv
      change -ω τ = _ at hneg
      rw [show partialT H (c' τ).1 (c' τ).2 τ + -ω τ = partialT H (c' τ).1 (c' τ).2 τ +
          dualitySymplecticForm hB (dc' τ) (symplecticGradient B H (c' τ) τ) by linarith]
      exact (hcr τ hτ).hasDerivAt_symplectic hB
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hintT.add hintω.neg)
    have hadd_int := intervalIntegral.integral_add hintT hintω.neg
    have hint_eq := intervalIntegral.integral_of_le (f := ω) (μ := volume) ht0
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hintω.1] at hint_eq
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hadd_int; linarith
  have hher : ((∫⁻ τ in Set.Ioc (0 : ℝ) t, (I τ).toENNReal : ENNReal) : EReal) +
        (((∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ω τ)).toReal : ℝ) : EReal) =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t, (sympBipotential hB π (c' τ) (dc' τ)
        (dc' τ - symplecticGradient B H (c' τ) τ)).toENNReal : ENNReal) : EReal) +
        (((∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (-ω τ)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_toReal hfin1, EReal.coe_ennreal_toReal hfin2,
      ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add, hlint]
  have hstep := congrArg (fun x : EReal ↦ x - (((∫⁻ τ in Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal (ω τ)).toReal : ℝ) : EReal)) hher
  have hcancel : ∀ x : EReal, ∀ r : ℝ, x + (r : EReal) - (r : EReal) = x := fun x r ↦ by
    induction x with
    | bot => simp
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)]; exact EReal.top_sub_coe r
    | coe s => rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  have hassoc : ∀ (L : ENNReal) (a b : ℝ),
      (L : EReal) + (a : EReal) - (b : EReal) = (L : EReal) + ((a : EReal) - (b : EReal)) := by
    intro L a b; cases (L : EReal) with
    | bot => simp
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe, ← EReal.coe_sub,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe r => rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]; ring
  rw [hcancel] at hstep
  rw [infoContentGap_def, dissipationFunctional_def, ← hreal_diff, EReal.coe_sub, hstep, hassoc]

/-- **Information content gap identity** on locally convex dual pairs (`0 ≤ t`):
`G(c', 0, t) = Diss^π(c', 0, t) + ((H(c'(t), t) - H(c'(0), 0) - ∫_0^t ∂H/∂t(c'(τ), τ) dτ : ℝ) :`
`EReal)` in `EReal`. -/
theorem infoContentGap_eq_dissipationFunctional_add_sub
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {c' dc' : ℝ → Q × P} {t : ℝ} (ht0 : 0 ≤ t)
    (hdc' : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ)
    (hdc'_cont : ContinuousOn dc' (Set.Icc (0 : ℝ) t))
    (hc'U : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U) :
    infoContentGap B H π c' dc' t =
      dissipationFunctional hPair.nondegenerate H π c' dc' t +
        ((H (c' t) t - H (c' 0) 0 - ∫ τ in (0 : ℝ)..t, partialT H (c' τ).1 (c' τ).2 τ : ℝ) :
          EReal) :=
  infoContentGap_eq_dissipationFunctional_add_sub_of_integrable hPair.nondegenerate hπ ht0
    (fun τ hτ ↦ hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hdc' τ hτ) (hc'U τ hτ))
    ((continuousOn_partialT_of_contDiffBastianiOn hH hU hdc' hc'U).intervalIntegrable_of_Icc ht0)
    ((continuousOn_dualitySymplecticForm_sub_symplecticGradient_of_contDiffBastianiOn
      hPair hH hU hdc' hdc'_cont hc'U).intervalIntegrable_of_Icc ht0)

/-- **Instantaneous dissipation inequality (Theorem 3.4 (b))**: along any solution `(c, η)` for
a tempered likelihood `π` and Bastiani `C¹` Hamiltonian `H`, `d/dt H(c(t), t) - ∂H/∂t ≤ 0`. -/
theorem deriv_hamiltonian_sub_partialT_nonpos_of_isDissipativeSolution
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (htU : (c t, t) ∈ U) :
    deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t ≤ 0 := by
  have : T2Space Q := hPair.t2Space_left; have : T2Space P := hPair.t2Space_right
  have hpi := ((isDissipativeSolution_iff_velocity hdc).1 hsol).2.2 t ht
  have hb_eq : sympBipotential hPair.nondegenerate π (c t) (dc t)
        (dc t - symplecticGradient B H (c t) t) =
      (dualitySymplecticForm hPair.nondegenerate (dc t)
        (dc t - symplecticGradient B H (c t) t) : EReal) := by
    rw [sympBipotential_def, infoContent3_def, infoContent_eq_zero_iff.2 hpi, zero_add]
  have hb_nn := (isTemperedLikelihood_iff_sympBipotential_nonneg hPair.nondegenerate hπ.1).1 hπ
    (c t) (dc t) (dc t - symplecticGradient B H (c t) t)
  rw [hb_eq, EReal.coe_nonneg] at hb_nn
  rw [← neg_dualitySymplecticForm_sub_symplecticGradient hPair.nondegenerate
    (hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hdc t ht) htU)]
  linarith

/-- Along a tempered dissipative solution `(c, η)` with continuous velocity `dc` and Bastiani `C¹`
`H`, the `EReal` dissipation functional equals the real integral `realDissipationFunctional`. -/
theorem dissipationFunctional_eq_realDissipationFunctional
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) :
    dissipationFunctional hPair.nondegenerate H π c dc t =
      (realDissipationFunctional hPair.nondegenerate H π c dc t : EReal) := by
  have : T2Space Q := hPair.t2Space_left; have : T2Space P := hPair.t2Space_right
  have hpi := ((isDissipativeSolution_iff_velocity hdc).1 hsol).2.2
  set ω : ℝ → ℝ := fun τ ↦
    dualitySymplecticForm hPair.nondegenerate (dc τ) (dc τ - symplecticGradient B H (c τ) τ)
  set b : ℝ → EReal := fun τ ↦
    sympBipotential hPair.nondegenerate π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)
  have hb_eq : ∀ τ ∈ Set.Icc (0 : ℝ) t, b τ = (ω τ : EReal) := fun τ hτ ↦ by
    dsimp only [b, ω]
    rw [sympBipotential_def, infoContent3_def,
      infoContent_eq_zero_iff.2 (hpi τ ⟨hτ.1, hτ.2.trans htT⟩), zero_add]
  have hω_nn : ∀ τ ∈ Set.Icc (0 : ℝ) t, 0 ≤ ω τ := fun τ hτ ↦ by
    have hb_nn := (isTemperedLikelihood_iff_sympBipotential_nonneg hPair.nondegenerate hπ.1).1 hπ
      (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)
    change 0 ≤ b τ at hb_nn; rwa [hb_eq τ hτ, EReal.coe_nonneg] at hb_nn
  have hdc_t : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c (dc τ) τ := fun τ hτ ↦
    hdc τ ⟨hτ.1, hτ.2.trans htT⟩
  have hIntOn : IntegrableOn ω (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).1
      ((continuousOn_dualitySymplecticForm_sub_symplecticGradient_of_contDiffBastianiOn
        hPair hH hU hdc_t hdc_cont hcU).intervalIntegrable_of_Icc ht0)
  have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntOn
    ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun τ hτ ↦ hω_nn τ ⟨hτ.1.le, hτ.2⟩))
  have hlint_eq : (∫⁻ τ in Set.Ioc (0 : ℝ) t, (b τ).toENNReal) =
      ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (ω τ) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [hb_eq τ ⟨hτ.1.le, hτ.2⟩]; simp [EReal.toENNReal, ENNReal.ofReal]
  have hreal_eq : realDissipationFunctional hPair.nondegenerate H π c dc t =
      ∫ τ in Set.Ioc (0 : ℝ) t, ω τ := by
    rw [realDissipationFunctional_def, ← intervalIntegral.integral_of_le ht0]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht0] at hτ; change (b τ).toReal = ω τ; rw [hb_eq τ hτ, EReal.toReal_coe]
  rw [dissipationFunctional_def, hlint_eq, ← hofReal, hreal_eq]
  simp [EReal.coe_ennreal_ofReal,
    max_eq_left (setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ hω_nn τ ⟨hτ.1.le, hτ.2⟩)]

/-- **Energy balance (Theorem 3.4 (a), real-valued form)** on locally convex dual pairs:
`H(c(t), t) = H(z₀, 0) + ∫_0^t ∂H/∂t(c(τ), τ) dτ - Diss^π_ℝ(c, 0, t)`. -/
theorem energy_balance_real
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) :
    H (c t) t =
      H z₀ 0 + (∫ τ in (0 : ℝ)..t, partialT H (c τ).1 (c τ).2 τ) -
        realDissipationFunctional hPair.nondegenerate H π c dc t := by
  have : T2Space Q := hPair.t2Space_left; have : T2Space P := hPair.t2Space_right
  have hz₀ : c 0 = z₀ := ((isDissipativeSolution_iff_velocity hdc).1 hsol).1
  have hpi := ((isDissipativeSolution_iff_velocity hdc).1 hsol).2.2
  have hdc_t : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c (dc τ) τ := fun τ hτ ↦
    hdc τ ⟨hτ.1, hτ.2.trans htT⟩
  have hb_eq : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (sympBipotential hPair.nondegenerate π (c τ) (dc τ)
        (dc τ - symplecticGradient B H (c τ) τ)).toReal =
      dualitySymplecticForm hPair.nondegenerate (dc τ)
        (dc τ - symplecticGradient B H (c τ) τ) := fun τ hτ ↦ by
    rw [sympBipotential_def, infoContent3_def,
      infoContent_eq_zero_iff.2 (hpi τ ⟨hτ.1, hτ.2.trans htT⟩), zero_add, EReal.toReal_coe]
  have hintT : IntervalIntegrable (fun τ : ℝ ↦ partialT H (c τ).1 (c τ).2 τ) volume 0 t :=
    (continuousOn_partialT_of_contDiffBastianiOn hH hU hdc_t hcU).intervalIntegrable_of_Icc ht0
  have hintDiss : IntervalIntegrable (fun τ : ℝ ↦ (sympBipotential hPair.nondegenerate π
      (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toReal) volume 0 t := by
    refine ((continuousOn_dualitySymplecticForm_sub_symplecticGradient_of_contDiffBastianiOn
      hPair hH hU hdc_t hdc_cont hcU).intervalIntegrable_of_Icc ht0).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
    rw [Set.uIoc_of_le ht0] at hτ; exact (hb_eq τ ⟨hτ.1.le, hτ.2⟩).symm
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ H (c s) s) (partialT H (c τ).1 (c τ).2 τ -
        (sympBipotential hPair.nondegenerate π (c τ) (dc τ)
          (dc τ - symplecticGradient B H (c τ) τ)).toReal) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le ht0] at hτ; rw [hb_eq τ hτ]
    change HasDerivAt (fun s : ℝ ↦ H (c s) s) (partialT H (c τ).1 (c τ).2 τ -
      (dualitySymplecticForm hPair.nondegenerate).toBilinForm (dc τ)
        (dc τ - symplecticGradient B H (c τ) τ)) τ
    rw [map_sub, (dualitySymplecticForm hPair.nondegenerate).isAlt (dc τ), zero_sub, sub_neg_eq_add]
    exact (hasHamiltonianChainRule_of_contDiffBastianiOn
      hPair hH hU (hdc_t τ hτ) (hcU τ hτ)).hasDerivAt_symplectic hPair.nondegenerate
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hintT.sub hintDiss)
  rw [intervalIntegral.integral_sub hintT hintDiss, hz₀] at hftc
  rw [realDissipationFunctional_def]; linarith

/-- **Energy balance (Theorem 3.4 (a), `EReal` form, `main.tex:448`)**:
`H(c(t), t) = H(z₀, 0) + ∫_0^t ∂H/∂t(c(τ), τ) dτ - Diss^π(c, 0, t)` in `EReal`. -/
theorem energy_balance
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) :
    ((H (c t) t : ℝ) : EReal) =
      ((H z₀ 0 + ∫ τ in (0 : ℝ)..t, partialT H (c τ).1 (c τ).2 τ : ℝ) : EReal) -
        dissipationFunctional hPair.nondegenerate H π c dc t := by
  rw [dissipationFunctional_eq_realDissipationFunctional hPair hH hU hπ hdc hsol ht0 htT
    hdc_cont hcU, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  exact energy_balance_real hPair hH hU hdc hsol ht0 htT hdc_cont hcU

/-- Along any solution `(c, η)` on `[0, T]` (`t ≤ T`), `G(c, 0, t) = 0`. -/
theorem infoContentGap_eq_zero_of_isDissipativeSolution
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q] [T2Space Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [T2Space P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ}
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t)
    (hsol : IsDissipativeSolution B H π z₀ T c η) {t : ℝ} (htT : t ≤ T) :
    infoContentGap B H π c dc t = 0 := by
  have hpi := ((isDissipativeSolution_iff_velocity hdc).1 hsol).2.2
  rw [infoContentGap_def, setLIntegral_congr_fun measurableSet_Ioc (g := 0) fun τ hτ ↦ by
    simp [infoContent3_def, infoContent_eq_zero_iff.2 (hpi τ ⟨hτ.1.le, hτ.2.trans htT⟩)]]
  simp

/-- **Principle of minimal information content (Theorem 3.4 (b), Eq. (18))**:
for any solution `c` and any comparison curve `c'`, `G(c', 0, t) ≥ 0 = G(c, 0, t)`. -/
theorem minimal_infoContentGap
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q] [T2Space Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P] [T2Space P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ}
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (htT : t ≤ T) (c' dc' : ℝ → Q × P) :
    infoContentGap B H π c dc t ≤ infoContentGap B H π c' dc' t := by
  rw [infoContentGap_eq_zero_of_isDissipativeSolution hdc hsol htT]
  exact infoContentGap_nonneg B H π c' dc' t

/-- **General minimal dissipation principle (Theorem 3.4 (b), Eq. (16))**:
for any solution `c` and admissible `C¹` curve `c'` with `c'(0) = c(0)` and `0 ≤ t ≤ T`,
`Diss^π(c', 0, t) + H(c'(t), t) - ∫_0^t ∂H/∂t(c', τ) ≥
  Diss^π(c, 0, t) + H(c(t), t) - ∫_0^t ∂H/∂t(c, τ)`. -/
theorem minimal_dissipation_principle
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ}
    {c dc η c' dc' : ℝ → Q × P} {t : ℝ}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    (hdc' : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ)
    (hdc'_cont : ContinuousOn dc' (Set.Icc (0 : ℝ) t))
    (hc0 : c' 0 = c 0) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U)
    (hc'U : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U) :
    dissipationFunctional hPair.nondegenerate H π c dc t +
      ((H (c t) t - ∫ τ in (0 : ℝ)..t, partialT H (c τ).1 (c τ).2 τ : ℝ) : EReal) ≤
      dissipationFunctional hPair.nondegenerate H π c' dc' t +
        ((H (c' t) t - ∫ τ in (0 : ℝ)..t, partialT H (c' τ).1 (c' τ).2 τ : ℝ) : EReal) := by
  have : T2Space Q := hPair.t2Space_left; have : T2Space P := hPair.t2Space_right
  have hmin := minimal_infoContentGap hdc hsol htT c' dc'
  rw [infoContentGap_eq_dissipationFunctional_add_sub hPair hH hU hπ ht0
      (fun τ hτ ↦ hdc τ ⟨hτ.1, hτ.2.trans htT⟩) hdc_cont hcU,
    infoContentGap_eq_dissipationFunctional_add_sub hPair hH hU hπ ht0 hdc' hdc'_cont hc'U] at hmin
  have hadd := add_le_add hmin (le_refl ((H (c 0) 0 : ℝ) : EReal))
  have hcollapse : ∀ (D : EReal) (a b : ℝ), D + ((a - H (c 0) 0 - b : ℝ) : EReal) +
      (H (c 0) 0 : EReal) = D + ((a - b : ℝ) : EReal) := fun D a b ↦ by
    rw [show a - H (c 0) 0 - b = (a - b) - H (c 0) 0 by ring, EReal.coe_sub, add_assoc]
    congr 1; rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hcollapse, hc0] at hadd; rwa [hcollapse] at hadd

/-- **Autonomous minimal dissipation principle (Theorem 3.4 (b), Eq. (16) verbatim)**:
when `∂H/∂t = 0` along `c` and `c'`, `Diss^π(c, 0, t) + H(c(t), t) ≤
  Diss^π(c', 0, t) + H(c'(t), t)`. -/
theorem minimal_dissipation_autonomous
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ}
    {c dc η c' dc' : ℝ → Q × P} {t : ℝ}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hdc_cont : ContinuousOn dc (Set.Icc (0 : ℝ) t))
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    (hdc' : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt c' (dc' τ) τ)
    (hdc'_cont : ContinuousOn dc' (Set.Icc (0 : ℝ) t))
    (hc0 : c' 0 = c 0) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcU : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c τ, τ) ∈ U) (hc'U : ∀ τ ∈ Set.Icc (0 : ℝ) t, (c' τ, τ) ∈ U)
    (haut : ∀ τ ∈ Set.Icc (0 : ℝ) t, partialT H (c τ).1 (c τ).2 τ = 0)
    (haut' : ∀ τ ∈ Set.Icc (0 : ℝ) t, partialT H (c' τ).1 (c' τ).2 τ = 0) :
    dissipationFunctional hPair.nondegenerate H π c dc t + (H (c t) t : EReal) ≤
      dissipationFunctional hPair.nondegenerate H π c' dc' t + (H (c' t) t : EReal) := by
  have hi : ∀ g : ℝ → Q × P, (∀ τ ∈ Set.Icc (0 : ℝ) t, partialT H (g τ).1 (g τ).2 τ = 0) →
      (∫ τ in (0 : ℝ)..t, partialT H (g τ).1 (g τ).2 τ) = 0 := fun g hg ↦ by
    rw [intervalIntegral.integral_of_le ht0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hg τ ⟨hτ.1.le, hτ.2⟩
  have hmin := minimal_dissipation_principle hPair hH hU hπ hdc hdc_cont hsol hdc' hdc'_cont
    hc0 ht0 htT hcU hc'U
  rwa [hi c haut, hi c' haut', sub_zero, sub_zero] at hmin

end EnergyBalance

end Papers.arxiv_2304_14158

end
