module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.PicardIteration

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousOn

/-!
# Classical `C¹` Predicate and Spatial Regularity for the Homogenized Hodograph System

This module defines the classical `C¹` solution predicate `IsHomogenizedC1Sol` for the singular
linear hyperbolic boundary value problem on `Ω = [0, δ] × [0, δ]` and proves spatial
differentiability of the Picard limit `(solU ker frc, solV ker frc)` via dual Picard iteration
and Fubini's theorem.

## Main declarations

- `IsHomogenizedC1Sol`: classical `C¹` solution predicate on `ker.omegaSq` with boundary values on
  `τ = 0` and `χ = 0` and pointwise PDEs on `(0, δ) × (0, δ)`.
- `IsHomogenizedC1Sol.contDiffOn_U`, `IsHomogenizedC1Sol.contDiffOn_V`: interior `C¹` smoothness
  on `(0, δ) × (0, δ)` from slicewise continuous partial derivatives.
- `IsHomogenizedC1Sol.pde_U_on_omegaSq`, `IsHomogenizedC1Sol.pde_V_on_omegaSq`: extension of the
  pointwise PDEs to the closed square `ker.omegaSq`.
- `solU_eq_add_integral_snd`, `solV_eq_add_integral_snd`, `hasDerivWithinAt_solU_snd`,
  `hasDerivWithinAt_solV_snd`, `partialSnd_solU`, `partialSnd_solV`: Fubini proof that the spatial
  derivatives of `(solU ker frc, solV ker frc)` equal `(solU ker frcχ, solV ker frcχ)`.

## Source correspondence

Formalizes the spatial regularity half of Section 4.3 of Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`, `main.tex`, lines 906–964, equations
`eq: 4.19`, `eq: 4.20`, `eq: 4.43`).

## Formalization Notes

Under the boundary condition `U(τ, 0) = b₁(τ)`, obtaining a globally continuous `C¹` spatial
derivative `U_ζ = solU ker frcχ` across the positive characteristic `ζ = barChi τ` requires the
corner boundary forcing `frcχ.b` to satisfy `frcχ.b s * ker.lam s = integrandU s 0 - b' s` with
quadratic vanishing `|frcχ.b s| ≤ M' s² / 2`. See
`Papers/arxiv_2306_13974/CornerCompatibility.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Classical `C¹` Homogenized Solution Predicate -/

/-- A pair `(U, V)` of scalar fields on `ℝ × ℝ` is a classical `C¹` solution of the homogenized
singular linear hyperbolic system on `ker.omegaSq = [0, δ] × [0, δ]` if `U, V` and their first
partial derivatives extend continuously to `ker.omegaSq`, satisfy the sonic-line and
characteristic boundary conditions, and satisfy the PDEs pointwise on `(0, δ) × (0, δ)`. -/
structure IsHomogenizedC1Sol (ker : SingularHyperbolicKernel)
    (frc : SingularIntegralForcing ker) (U V : ℝ × ℝ → ℝ) : Prop where
  /-- Continuity of `U` on `ker.omegaSq`. -/
  cont_U : ContinuousOn U ker.omegaSq
  /-- Continuity of `V` on `ker.omegaSq`. -/
  cont_V : ContinuousOn V ker.omegaSq
  /-- Continuous horizontal (`τ`) partial derivative of `U` vanishing along `τ = 0`. -/
  deriv_t_U : ∃ Ut : ℝ × ℝ → ℝ, ContinuousOn Ut ker.omegaSq ∧
    (∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ U (t, p.2)) (Ut p) (Icc 0 ker.δ) p.1) ∧
    (∀ ζ ∈ Icc 0 ker.δ, Ut (0, ζ) = 0)
  /-- Continuous vertical (`χ`) partial derivative of `U` on `ker.omegaSq`. -/
  deriv_χ_U : ∃ Uχ : ℝ × ℝ → ℝ, ContinuousOn Uχ ker.omegaSq ∧
    (∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ U (p.1, χ)) (Uχ p) (Icc 0 ker.δ) p.2)
  /-- Continuous horizontal (`τ`) partial derivative of `V` vanishing along `τ = 0`. -/
  deriv_t_V : ∃ Vt : ℝ × ℝ → ℝ, ContinuousOn Vt ker.omegaSq ∧
    (∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V (t, p.2)) (Vt p) (Icc 0 ker.δ) p.1) ∧
    (∀ ζ ∈ Icc 0 ker.δ, Vt (0, ζ) = 0)
  /-- Continuous vertical (`χ`) partial derivative of `V` on `ker.omegaSq`. -/
  deriv_χ_V : ∃ Vχ : ℝ × ℝ → ℝ, ContinuousOn Vχ ker.omegaSq ∧
    (∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ V (p.1, χ)) (Vχ p) (Icc 0 ker.δ) p.2)
  /-- Sonic-line vanishing `U(0, ζ) = 0`. -/
  bc_U_zero : ∀ ζ ∈ Icc 0 ker.δ, U (0, ζ) = 0
  /-- Sonic-line vanishing `V(0, ζ) = 0`. -/
  bc_V_zero : ∀ ζ ∈ Icc 0 ker.δ, V (0, ζ) = 0
  /-- Characteristic boundary trace `U(τ, 0) = b(τ)`. -/
  bc_U_char : ∀ τ ∈ Icc 0 ker.δ, U (τ, 0) = frc.b τ
  /-- Pointwise `U`-equation on the interior `(0, δ) × (0, δ)`. -/
  pde_U : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
    partialFst U p + ker.lam p.1 * partialSnd U p = integrandU ker frc U V p.1 p.2
  /-- Pointwise `V`-equation on the interior `(0, δ) × (0, δ)`. -/
  pde_V : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
    partialFst V p = integrandV ker frc U V p.1 p.2

namespace IsHomogenizedC1Sol

variable {ker : SingularHyperbolicKernel} {frc : SingularIntegralForcing ker} {U V : ℝ × ℝ → ℝ}

private lemma contDiffOn_of_slices {F Ft Fχ : ℝ × ℝ → ℝ}
    (hFt_c : ContinuousOn Ft ker.omegaSq) (hFχ_c : ContinuousOn Fχ ker.omegaSq)
    (hFt : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ F (t, p.2)) (Ft p) (Icc 0 ker.δ) p.1)
    (hFχ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ F (p.1, χ)) (Fχ p) (Icc 0 ker.δ) p.2) :
    ContDiffOn ℝ 1 F (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) := by
  have hsub : Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ ⊆ ker.omegaSq :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  simpa using TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach (k := 0)
    (isOpen_Ioo.prod isOpen_Ioo)
    (contDiffOn_zero.mpr (hFt_c.mono hsub)) (contDiffOn_zero.mpr (hFχ_c.mono hsub))
    (fun p hp ↦ (hFt p (hsub hp)).hasDerivAt (Icc_mem_nhds hp.1.1 hp.1.2))
    (fun p hp ↦ (hFχ p (hsub hp)).hasDerivAt (Icc_mem_nhds hp.2.1 hp.2.2))

/-- Interior `C¹` regularity of `U` on `(0, δ) × (0, δ)`. -/
theorem contDiffOn_U (h : IsHomogenizedC1Sol ker frc U V) :
    ContDiffOn ℝ 1 U (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) := by
  obtain ⟨_, hUt_c, hUt, _⟩ := h.deriv_t_U; obtain ⟨_, hUχ_c, hUχ⟩ := h.deriv_χ_U
  exact contDiffOn_of_slices hUt_c hUχ_c hUt hUχ

/-- Interior `C¹` regularity of `V` on `(0, δ) × (0, δ)`. -/
theorem contDiffOn_V (h : IsHomogenizedC1Sol ker frc U V) :
    ContDiffOn ℝ 1 V (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) := by
  obtain ⟨_, hVt_c, hVt, _⟩ := h.deriv_t_V; obtain ⟨_, hVχ_c, hVχ⟩ := h.deriv_χ_V
  exact contDiffOn_of_slices hVt_c hVχ_c hVt hVχ

private lemma eq_on_Ioc_prod_Icc_of_Ioo {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ))
    (hg : ContinuousOn g (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ))
    (heq : EqOn f g (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ)) :
    EqOn f g (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
  have hsub : Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ ⊆ Ioc 0 ker.δ ×ˢ Icc 0 ker.δ :=
    Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self
  have hcl : Ioc 0 ker.δ ×ˢ Icc 0 ker.δ ⊆ closure (Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) := by
    rw [closure_prod_eq, closure_Ioo ker.hδ_pos.ne]
    exact Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  intro p hp
  have : (𝓝[Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hcl hp)
  exact tendsto_nhds_unique ((hf p hp).mono_left (nhdsWithin_mono p hsub))
    (((hg p hp).mono_left (nhdsWithin_mono p hsub)).congr'
      (eventually_nhdsWithin_of_forall fun _ hq ↦ (heq hq).symm))

private lemma continuousOn_integrand_Ioc {W Z E : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W ker.omegaSq) (hZ : ContinuousOn Z ker.omegaSq)
    (hE : ContinuousOn E ker.omegaSq) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      W p / (2 * p.1) + ker.c₁ p.1 * W p * p.1 - ker.c₂ p.1 * Z p * p.1 + E p * p.1)
      (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
  have hsub : Ioc 0 ker.δ ×ˢ Icc 0 ker.δ ⊆ ker.omegaSq :=
    Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  have hc₁ : ContinuousOn (fun p : ℝ × ℝ ↦ ker.c₁ p.1) (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) :=
    ker.c₁_cont.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) ↦ Ioc_subset_Icc_self hp.1
  have hc₂ : ContinuousOn (fun p : ℝ × ℝ ↦ ker.c₂ p.1) (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) :=
    ker.c₂_cont.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) ↦ Ioc_subset_Icc_self hp.1
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ W p / (2 * p.1)) (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) :=
    (hW.mono hsub).div (continuous_const.mul continuous_fst).continuousOn
      fun _ hp ↦ mul_ne_zero two_ne_zero hp.1.1.ne'
  exact ((hdiv.add ((hc₁.mul (hW.mono hsub)).mul continuous_fst.continuousOn)).sub
    ((hc₂.mul (hZ.mono hsub)).mul continuous_fst.continuousOn)).add
    ((hE.mono hsub).mul continuous_fst.continuousOn)

/-- The `U`-PDE holds everywhere on the closed square `ker.omegaSq` for any continuous derivative
witnesses `(Ut, Uχ)` of an `IsHomogenizedC1Sol`. -/
theorem pde_U_on_omegaSq (h : IsHomogenizedC1Sol ker frc U V) {Ut Uχ : ℝ × ℝ → ℝ}
    (hUt_c : ContinuousOn Ut ker.omegaSq) (hUχ_c : ContinuousOn Uχ ker.omegaSq)
    (hUt : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ U (t, p.2)) (Ut p) (Icc 0 ker.δ) p.1)
    (hUt0 : ∀ ζ ∈ Icc 0 ker.δ, Ut (0, ζ) = 0)
    (hUχ : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun χ ↦ U (p.1, χ)) (Uχ p) (Icc 0 ker.δ) p.2) :
    ∀ p ∈ ker.omegaSq, Ut p + ker.lam p.1 * Uχ p = integrandU ker frc U V p.1 p.2 := by
  have hsub : Ioc 0 ker.δ ×ˢ Icc 0 ker.δ ⊆ ker.omegaSq :=
    Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  have hlam : ContinuousOn (fun p : ℝ × ℝ ↦ ker.lam p.1) (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) :=
    ker.lam_cont.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) ↦ Ioc_subset_Icc_self hp.1
  have hIoc : EqOn (fun p : ℝ × ℝ ↦ Ut p + ker.lam p.1 * Uχ p)
      (fun p : ℝ × ℝ ↦ integrandU ker frc U V p.1 p.2) (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
    have hcont_rhs : ContinuousOn (fun p : ℝ × ℝ ↦ integrandU ker frc U V p.1 p.2)
        (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
      simp_rw [integrandU_def]
      exact continuousOn_integrand_Ioc (h.cont_U.sub h.cont_V) h.cont_U frc.E₁_cont
    refine eq_on_Ioc_prod_Icc_of_Ioo ((hUt_c.mono hsub).add (hlam.mul (hUχ_c.mono hsub)))
      hcont_rhs fun p hp ↦ ?_
    have hpSq : p ∈ ker.omegaSq := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rw [← ((hUt p hpSq).hasDerivAt (Icc_mem_nhds hp.1.1 hp.1.2)).deriv,
      ← ((hUχ p hpSq).hasDerivAt (Icc_mem_nhds hp.2.1 hp.2.2)).deriv]
    exact h.pde_U p hp
  rintro ⟨τ, ζ⟩ hp
  rcases eq_or_lt_of_le hp.1.1 with rfl | hppos
  · rw [integrandU_def]; simp [hUt0 ζ hp.2, ker.lam_zero]
  · exact hIoc ⟨⟨hppos, hp.1.2⟩, hp.2⟩

/-- The `V`-PDE holds everywhere on the closed square `ker.omegaSq` for any continuous derivative
witness `Vt` of an `IsHomogenizedC1Sol`. -/
theorem pde_V_on_omegaSq (h : IsHomogenizedC1Sol ker frc U V) {Vt : ℝ × ℝ → ℝ}
    (hVt_c : ContinuousOn Vt ker.omegaSq)
    (hVt : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V (t, p.2)) (Vt p) (Icc 0 ker.δ) p.1)
    (hVt0 : ∀ ζ ∈ Icc 0 ker.δ, Vt (0, ζ) = 0) :
    ∀ p ∈ ker.omegaSq, Vt p = integrandV ker frc U V p.1 p.2 := by
  have hsub : Ioc 0 ker.δ ×ˢ Icc 0 ker.δ ⊆ ker.omegaSq :=
    Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  have hIoc : EqOn Vt (fun p : ℝ × ℝ ↦ integrandV ker frc U V p.1 p.2)
      (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
    have hcont_rhs : ContinuousOn (fun p : ℝ × ℝ ↦ integrandV ker frc U V p.1 p.2)
        (Ioc 0 ker.δ ×ˢ Icc 0 ker.δ) := by
      simp_rw [integrandV_def]
      exact continuousOn_integrand_Ioc (h.cont_V.sub h.cont_U) h.cont_V frc.E₂_cont
    refine eq_on_Ioc_prod_Icc_of_Ioo (hVt_c.mono hsub) hcont_rhs fun p hp ↦ ?_
    have hpSq : p ∈ ker.omegaSq := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rw [← ((hVt p hpSq).hasDerivAt (Icc_mem_nhds hp.1.1 hp.1.2)).deriv]
    exact h.pde_V p hp
  rintro ⟨τ, ζ⟩ hp
  rcases eq_or_lt_of_le hp.1.1 with rfl | hppos
  · rw [integrandV_def]; simp [hVt0 ζ hp.2]
  · exact hIoc ⟨⟨hppos, hp.1.2⟩, hp.2⟩

end IsHomogenizedC1Sol

/-! ### 2. Spatial Differentiability via Dual Picard Iteration and Fubini -/

section SpatialRegularity

variable (ker : SingularHyperbolicKernel) (frc frcχ : SingularIntegralForcing ker)

private def uTilde (p : ℝ × ℝ) : ℝ :=
  frc.b p.1 + ∫ η in (0 : ℝ)..p.2, solU ker frcχ (p.1, η)

private def vTilde (p : ℝ × ℝ) : ℝ :=
  solV ker frc (p.1, 0) + ∫ η in (0 : ℝ)..p.2, solV ker frcχ (p.1, η)

/-- Vertical slice integrability for a continuous function on `ker.omegaSq`. -/
theorem intervalIntegrable_snd_slice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F ker.omegaSq)
    {s a b : ℝ} (hs : s ∈ Icc 0 ker.δ) (ha : a ∈ Icc 0 ker.δ) (hb : b ∈ Icc 0 ker.δ) :
    IntervalIntegrable (fun η ↦ F (s, η)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hη ↦
    ⟨hs, (convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb hη⟩).intervalIntegrable

/-- Horizontal slice integrability for a continuous function on `ker.omegaSq`. -/
theorem intervalIntegrable_fst_slice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F ker.omegaSq)
    {χ a b : ℝ} (hχ : χ ∈ Icc 0 ker.δ) (ha : a ∈ Icc 0 ker.δ) (hb : b ∈ Icc 0 ker.δ) :
    IntervalIntegrable (fun s ↦ F (s, χ)) volume a b :=
  (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦
    ⟨(convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb hs, hχ⟩).intervalIntegrable

/-- Continuity of the positive characteristic curve `s ↦ ker.charPlus s τ ζ` on `[a, b]`. -/
theorem continuousOn_charPlus_Icc {τ ζ a b : ℝ}
    (ha : a ∈ Icc 0 ker.δ) (hb : b ∈ Icc 0 ker.δ) :
    ContinuousOn (fun s ↦ ker.charPlus s τ ζ) (Icc a b) := by
  simp_rw [ker.charPlus_def]
  exact continuousOn_const.sub
    (continuousOn_const.sub (ker.continuousOn_barChi.mono (Icc_subset_Icc ha.1 hb.2)))

/-- Integrability of a continuous function on `ker.omegaSq` along a `C₊` segment. -/
theorem intervalIntegrable_charPlus_seg {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F ker.omegaSq)
    {τ ζ a b : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (ha : a ∈ Icc (ker.tauOne τ ζ) τ) (hb : b ∈ Icc (ker.tauOne τ ζ) τ) (hle : a ≤ b) :
    IntervalIntegrable (fun s ↦ F (s, ker.charPlus s τ ζ)) volume a b := by
  have hsub : Icc a b ⊆ Icc (ker.tauOne τ ζ) τ := Icc_subset_Icc ha.1 hb.2
  have haI : a ∈ Icc 0 ker.δ := ⟨(ker.tauOne_nonneg hτ hζ).trans ha.1, ha.2.trans hτ.2⟩
  have hbI : b ∈ Icc 0 ker.δ := ⟨(ker.tauOne_nonneg hτ hζ).trans hb.1, hb.2.trans hτ.2⟩
  exact (hF.comp (continuousOn_id.prodMk (continuousOn_charPlus_Icc ker haI hbI))
    fun _ hs ↦ ⟨⟨haI.1.trans hs.1, hs.2.trans hbI.2⟩,
      ker.charPlus_mem_Icc hτ hζ (hsub hs)⟩).intervalIntegrable_of_Icc hle

private lemma barChi_le_delta {τ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) : ker.barChi τ ≤ ker.δ := by
  have hτ_sq : τ ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [hτ.1, ker.hδ_pos]) hτ.2
  have hKτ : ker.K * τ ^ 2 ≤ 1 / 12 :=
    (mul_le_mul_of_nonneg_left hτ_sq ker.hK_pos.le).trans (by linarith [ker.hδ_small])
  have h3 : (ker.K * τ ^ 2) * τ ≤ (1 / 12) * ker.δ := mul_le_mul hKτ hτ.2 hτ.1 (by norm_num)
  linarith [ker.barChi_le hτ, ker.hδ_pos,
    show 2 * ker.K * τ ^ 3 / 3 = 2 * ((ker.K * τ ^ 2) * τ) / 3 by ring]

private lemma continuousOn_uTilde : ContinuousOn (uTilde ker frc frcχ) ker.omegaSq :=
  (frc.b_cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1).add
    (TauCeti.PDE.continuousOn_verticalIntegral_rect_banach
      (a := 0) (b := ker.δ) (c := 0) (d := ker.δ) (l₀ := 0) ⟨le_rfl, ker.hδ_pos.le⟩
      (continuousOn_solU ker frcχ))

private lemma continuousOn_vTilde : ContinuousOn (vTilde ker frc frcχ) ker.omegaSq :=
  ((continuousOn_solV ker frc).comp (continuous_fst.prodMk continuous_const).continuousOn
      fun _ (hp : _ ∈ ker.omegaSq) ↦ ⟨hp.1, le_rfl, ker.hδ_pos.le⟩).add
    (TauCeti.PDE.continuousOn_verticalIntegral_rect_banach
      (a := 0) (b := ker.δ) (c := 0) (d := ker.δ) (l₀ := 0) ⟨le_rfl, ker.hδ_pos.le⟩
      (continuousOn_solV ker frcχ))

private lemma uTilde_vTilde_quad_bound :
    ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
      |uTilde ker frc frcχ p| ≤ C * p.1 ^ 2 ∧ |vTilde ker frc frcχ p| ≤ C * p.1 ^ 2 := by
  refine ⟨3 * frc.M + 3 * frcχ.M * ker.δ, by positivity [frc.hM_pos, frcχ.hM_pos, ker.hδ_pos], ?_⟩
  rintro ⟨τ, ζ⟩ ⟨hτ, hζ⟩
  have hbound_int : ∀ {F : ℝ × ℝ → ℝ},
      (∀ η ∈ Icc 0 ker.δ, |F (τ, η)| ≤ 3 * frcχ.M * τ ^ 2) →
      |∫ η in (0 : ℝ)..ζ, F (τ, η)| ≤ 3 * frcχ.M * ker.δ * τ ^ 2 := fun {F} hF ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun η ↦ F (τ, η)) (a := 0) (b := ζ) (C := 3 * frcχ.M * τ ^ 2) fun η hη ↦ by
        have hηI := Set.uIoc_subset_uIcc hη
        rw [Set.uIcc_of_le hζ.1] at hηI
        simpa [Real.norm_eq_abs] using hF η ⟨hηI.1, hηI.2.trans hζ.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hζ.1] at hnorm
    exact (hnorm.trans (mul_le_mul_of_nonneg_left hζ.2 (by positivity [frcχ.hM_pos]))).trans_eq
      (by ring)
  have hP := hbound_int (F := solU ker frcχ) fun η hη ↦
    (sol_bound ker frcχ (p := (τ, η)) ⟨hτ, hη⟩).1
  have hQ := hbound_int (F := solV ker frcχ) fun η hη ↦
    (sol_bound ker frcχ (p := (τ, η)) ⟨hτ, hη⟩).2.1
  have hb := frc.b_bound τ hτ
  have hV0 := (sol_bound ker frc (p := (τ, 0)) ⟨hτ, le_rfl, ker.hδ_pos.le⟩).2.1
  have hMp : 0 ≤ frc.M * τ ^ 2 := mul_nonneg frc.hM_pos.le (sq_nonneg _)
  exact ⟨(abs_add_le _ _).trans (by nlinarith), (abs_add_le _ _).trans (by nlinarith)⟩

private lemma uTilde_vTilde_diff_quad :
    ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
      |uTilde ker frc frcχ p - vTilde ker frc frcχ p| ≤ C * p.1 ^ 2 := by
  obtain ⟨C, hC, hq⟩ := uTilde_vTilde_quad_bound ker frc frcχ
  exact ⟨2 * C, by linarith, fun p hp ↦
    (abs_sub _ _).trans (by linarith [(hq p hp).1, (hq p hp).2])⟩

private lemma hasDerivWithinAt_vert_int {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F ker.omegaSq)
    (c : ℝ) {s χ : ℝ} (hs : s ∈ Icc 0 ker.δ) (hχ : χ ∈ Icc 0 ker.δ) :
    HasDerivWithinAt (fun η ↦ c + ∫ u in (0 : ℝ)..η, F (s, u)) (F (s, χ)) (Icc 0 ker.δ) χ := by
  have hslice : ContinuousOn (fun η ↦ F (s, η)) (Icc 0 ker.δ) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hη ↦ ⟨hs, hη⟩
  have : Fact (χ ∈ Icc 0 ker.δ) := ⟨hχ⟩
  have hint : HasDerivWithinAt (fun η ↦ ∫ u in (0 : ℝ)..η, F (s, u)) (F (s, χ)) (Icc 0 ker.δ) χ :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_snd_slice ker hF hs ⟨le_rfl, ker.hδ_pos.le⟩ hχ)
      (hslice.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc χ) (hslice χ hχ)
  exact hint.const_add c

private lemma integral_integrand_snd_aux {A B A' B' E E' : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (A p - B p) / (2 * p.1) + ker.c₁ p.1 * (A p - B p) * p.1 - ker.c₂ p.1 * A p * p.1 +
        E p * p.1) ker.omegaSq)
    (hcont' : ContinuousOn (fun p : ℝ × ℝ ↦
      (A' p - B' p) / (2 * p.1) + ker.c₁ p.1 * (A' p - B' p) * p.1 - ker.c₂ p.1 * A' p * p.1 +
        E' p * p.1) ker.omegaSq)
    {s χ₀ χ₁ : ℝ} (hs : s ∈ Icc 0 ker.δ) (hχ₀ : χ₀ ∈ Icc 0 ker.δ) (hχ₁ : χ₁ ∈ Icc 0 ker.δ)
    (hle : χ₀ ≤ χ₁)
    (hA : ∀ η ∈ Ioo χ₀ χ₁, HasDerivAt (fun y ↦ A (s, y)) (A' (s, η)) η)
    (hB : ∀ η ∈ Ioo χ₀ χ₁, HasDerivAt (fun y ↦ B (s, y)) (B' (s, η)) η)
    (hE : ∀ η ∈ Ioo χ₀ χ₁, HasDerivAt (fun y ↦ E (s, y)) (E' (s, η)) η) :
    ∫ η in χ₀..χ₁, ((A' (s, η) - B' (s, η)) / (2 * s) +
        ker.c₁ s * (A' (s, η) - B' (s, η)) * s - ker.c₂ s * A' (s, η) * s + E' (s, η) * s) =
      ((A (s, χ₁) - B (s, χ₁)) / (2 * s) + ker.c₁ s * (A (s, χ₁) - B (s, χ₁)) * s -
        ker.c₂ s * A (s, χ₁) * s + E (s, χ₁) * s) -
      ((A (s, χ₀) - B (s, χ₀)) / (2 * s) + ker.c₁ s * (A (s, χ₀) - B (s, χ₀)) * s -
        ker.c₂ s * A (s, χ₀) * s + E (s, χ₀) * s) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hη ↦
      ⟨hs, Icc_subset_Icc hχ₀.1 hχ₁.2 hη⟩)
    (fun η hη ↦ (((((hA η hη).sub (hB η hη)).div_const (2 * s)).add
      ((((hA η hη).sub (hB η hη)).const_mul (ker.c₁ s)).mul_const s)).sub
      (((hA η hη).const_mul (ker.c₂ s)).mul_const s)).add ((hE η hη).mul_const s))
    (intervalIntegrable_snd_slice ker hcont' hs hχ₀ hχ₁)

private lemma integral_integrandV_snd
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
    {s χ₀ χ₁ : ℝ} (hs : s ∈ Icc 0 ker.δ) (hχ₀ : χ₀ ∈ Icc 0 ker.δ) (hχ₁ : χ₁ ∈ Icc 0 ker.δ)
    (hle : χ₀ ≤ χ₁) :
    ∫ η in χ₀..χ₁, integrandV ker frcχ (solU ker frcχ) (solV ker frcχ) s η =
      integrandV ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s χ₁ -
      integrandV ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s χ₀ := by
  have hc1 := continuousOn_integrandV ker frc (continuousOn_uTilde ker frc frcχ)
    (continuousOn_vTilde ker frc frcχ) (uTilde_vTilde_diff_quad ker frc frcχ)
  have hc2 := continuousOn_integrandV_sol ker frcχ
  simp_rw [integrandV_def] at hc1 hc2 ⊢
  exact integral_integrand_snd_aux ker hc1 hc2 hs hχ₀ hχ₁ hle
    (fun _ hη ↦ (hasDerivWithinAt_vert_int ker (continuousOn_solV ker frcχ) (solV ker frc (s, 0))
      hs ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))
    (fun _ hη ↦ (hasDerivWithinAt_vert_int ker (continuousOn_solU ker frcχ) (frc.b s)
      hs ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))
    (fun η hη ↦ (hE₂ s hs η ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))

private lemma integral_integrandU_snd
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
    {s χ₀ χ₁ : ℝ} (hs : s ∈ Icc 0 ker.δ) (hχ₀ : χ₀ ∈ Icc 0 ker.δ) (hχ₁ : χ₁ ∈ Icc 0 ker.δ)
    (hle : χ₀ ≤ χ₁) :
    ∫ η in χ₀..χ₁, integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) s η =
      integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s χ₁ -
      integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s χ₀ := by
  have hc1 := continuousOn_integrandU ker frc (continuousOn_uTilde ker frc frcχ)
    (continuousOn_vTilde ker frc frcχ) (uTilde_vTilde_diff_quad ker frc frcχ)
  have hc2 := continuousOn_integrandU_sol ker frcχ
  simp_rw [integrandU_def] at hc1 hc2 ⊢
  exact integral_integrand_snd_aux ker hc1 hc2 hs hχ₀ hχ₁ hle
    (fun _ hη ↦ (hasDerivWithinAt_vert_int ker (continuousOn_solU ker frcχ) (frc.b s)
      hs ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))
    (fun _ hη ↦ (hasDerivWithinAt_vert_int ker (continuousOn_solV ker frcχ) (solV ker frc (s, 0))
      hs ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))
    (fun η hη ↦ (hE₁ s hs η ⟨hχ₀.1.trans hη.1.le, hη.2.le.trans hχ₁.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hχ₀.1 hη.1) (lt_of_lt_of_le hη.2 hχ₁.2)))

private lemma vTilde_eq_opV
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
    {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    vTilde ker frc frcχ p = opV ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) p := by
  rcases p with ⟨τ, ζ⟩
  have hτ : τ ∈ Icc 0 ker.δ := hp.1; have hζ : ζ ∈ Icc 0 ker.δ := hp.2
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  have hQ_eq : (∫ η in (0 : ℝ)..ζ, solV ker frcχ (τ, η)) =
      ∫ η in (0 : ℝ)..ζ, ∫ s in (0 : ℝ)..τ,
        integrandV ker frcχ (solU ker frcχ) (solV ker frcχ) s η :=
    intervalIntegral.integral_congr fun η hη ↦ by
      rw [Set.uIcc_of_le hζ.1] at hη
      rw [solV_eq_opV ker frcχ (p := (τ, η)) ⟨hτ, hη.1, hη.2.trans hζ.2⟩, opV_def]
  have hswap := (TauCeti.PDE.intervalIntegral_swap_of_continuousOn_banach
    (a := 0) (b := ker.δ) (c := 0) (d := ker.δ) h0 hτ h0 hζ
    (continuousOn_integrandV_sol ker frcχ)).symm
  have hinner : (∫ s in (0 : ℝ)..τ, ∫ η in (0 : ℝ)..ζ,
        integrandV ker frcχ (solU ker frcχ) (solV ker frcχ) s η) =
      ∫ s in (0 : ℝ)..τ,
        (integrandV ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s ζ -
          integrandV ker frc (solU ker frc) (solV ker frc) s 0) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ.1] at hs
      have hsI : s ∈ Icc 0 ker.δ := ⟨hs.1, hs.2.trans hτ.2⟩
      rw [integral_integrandV_snd ker frc frcχ hE₂ hsI h0 hζ hζ.1]
      have hu0 : uTilde ker frc frcχ (s, 0) = solU ker frc (s, 0) := by
        simp [uTilde, solU_zero_snd ker frc hsI]
      have hv0 : vTilde ker frc frcχ (s, 0) = solV ker frc (s, 0) := by simp [vTilde]
      simp only [integrandV_def, hu0, hv0]
  have hInt1 := intervalIntegrable_fst_slice ker
    (continuousOn_integrandV ker frc (continuousOn_uTilde ker frc frcχ)
      (continuousOn_vTilde ker frc frcχ) (uTilde_vTilde_diff_quad ker frc frcχ)) hζ h0 hτ
  have hInt2 := intervalIntegrable_fst_slice ker (continuousOn_integrandV_sol ker frc) h0 h0 hτ
  have hV0 := solV_eq_opV ker frc (p := (τ, 0)) ⟨hτ, h0⟩
  rw [opV_def] at hV0 ⊢
  change solV ker frc (τ, 0) + ∫ η in (0 : ℝ)..ζ, solV ker frcχ (τ, η) = _
  rw [hQ_eq, hswap, hinner, intervalIntegral.integral_sub hInt1 hInt2, hV0]
  ring

private lemma integral_frcχ_b_tauOne_cov
    {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) (hle : ζ ≤ ker.barChi τ) :
    ∫ η in (0 : ℝ)..ζ, frcχ.b (ker.tauOne τ η) =
      ∫ s in ker.tauOne τ ζ..τ, frcχ.b s * ker.lam s := by
  have hτ₁_mem : ker.tauOne τ ζ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ hζ
  have hτ₁_le : ker.tauOne τ ζ ≤ τ := ker.tauOne_le hτ hζ
  have hbar_sub : ker.barChi τ - ker.barChi (ker.tauOne τ ζ) = ζ :=
    ker.barChi_sub_barChi_tauOne hτ hζ hle
  generalize ker.tauOne τ ζ = τ₁ at hτ₁_mem hτ₁_le hbar_sub ⊢
  have hsub_s : Icc τ₁ τ ⊆ Icc 0 ker.δ := Icc_subset_Icc hτ₁_mem.1 hτ.2
  have htau_η : ContinuousOn (fun η : ℝ ↦ ker.tauOne τ η) (Icc 0 ζ) :=
    ker.continuousOn_tauOne.comp (f := fun η : ℝ ↦ (τ, η))
      (continuousOn_const.prodMk continuousOn_id)
      fun _ (hη : _ ∈ Icc 0 ζ) ↦ ⟨hτ, hη.1, hη.2.trans hζ.2⟩
  have hcont_η : ContinuousOn (fun η ↦ frcχ.b (ker.tauOne τ η)) (Icc 0 ζ) :=
    frcχ.b_cont.comp htau_η
      fun _ (hη : _ ∈ Icc 0 ζ) ↦ ker.tauOne_mem hτ ⟨hη.1, hη.2.trans hζ.2⟩
  have hg_cont : ContinuousOn (fun s ↦ ker.barChi τ - ker.barChi s) (Icc τ₁ τ) :=
    continuousOn_const.sub (ker.continuousOn_barChi.mono hsub_s)
  have hg_mem : ∀ s ∈ Icc τ₁ τ, ker.barChi τ - ker.barChi s ∈ Icc 0 ζ := fun s hs ↦ by
    have htop := ker.strictMonoOn_barChi.monotoneOn (hsub_s hs) hτ hs.2
    have hbot := ker.strictMonoOn_barChi.monotoneOn hτ₁_mem (hsub_s hs) hs.1
    exact ⟨sub_nonneg.mpr htop, (sub_le_sub_left hbot _).trans_eq hbar_sub⟩
  have hg_tauOne : ∀ s ∈ Icc τ₁ τ, ker.tauOne τ (ker.barChi τ - ker.barChi s) = s := fun s hs ↦ by
    rw [ker.tauOne_def, sub_sub_cancel, max_eq_right (ker.barChi_nonneg (hsub_s hs)),
      ker.invBarChi_barChi (hsub_s hs)]
  have hF_cont : ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, frcχ.b (ker.tauOne τ η)) (Icc 0 ζ) :=
    fun y hy ↦ by
      have : Fact (y ∈ Icc 0 ζ) := ⟨hy⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        ((hcont_η.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
        (hcont_η.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y)
        (hcont_η y hy)).continuousWithinAt
  have hFg_cont : ContinuousOn
      (fun s ↦ ∫ η in (0 : ℝ)..(ker.barChi τ - ker.barChi s), frcχ.b (ker.tauOne τ η))
      (Icc τ₁ τ) := hF_cont.comp hg_cont hg_mem
  have hFg_deriv : ∀ s ∈ Ioo τ₁ τ,
      HasDerivAt (fun u ↦ ∫ η in (0 : ℝ)..(ker.barChi τ - ker.barChi u), frcχ.b (ker.tauOne τ η))
        (frcχ.b s * (-ker.lam s)) s := by
    intro s hs
    have hsIoo : s ∈ Ioo 0 ker.δ := ⟨lt_of_le_of_lt hτ₁_mem.1 hs.1, lt_of_lt_of_le hs.2 hτ.2⟩
    have hgsIoo : ker.barChi τ - ker.barChi s ∈ Ioo 0 ζ := by
      have htop := ker.strictMonoOn_barChi (hsub_s (Ioo_subset_Icc_self hs)) hτ hs.2
      have hbot := ker.strictMonoOn_barChi hτ₁_mem (hsub_s (Ioo_subset_Icc_self hs)) hs.1
      exact ⟨sub_pos.mpr htop, (sub_lt_sub_left hbot _).trans_eq hbar_sub⟩
    have hF_d : HasDerivAt (fun y ↦ ∫ η in (0 : ℝ)..y, frcχ.b (ker.tauOne τ η))
        (frcχ.b (ker.tauOne τ (ker.barChi τ - ker.barChi s))) (ker.barChi τ - ker.barChi s) :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont_η.mono (Icc_subset_Icc_right hgsIoo.2.le)).intervalIntegrable_of_Icc hgsIoo.1.le)
        ((hcont_η.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hgsIoo)
        (hcont_η.continuousAt (Icc_mem_nhds hgsIoo.1 hgsIoo.2))
    rw [hg_tauOne s (Ioo_subset_Icc_self hs)] at hF_d
    exact hF_d.comp s ((ker.hasDerivAt_barChi hsIoo).const_sub _)
  have hInt_neg : IntervalIntegrable (fun s ↦ frcχ.b s * (-ker.lam s)) volume τ₁ τ :=
    ((frcχ.b_cont.mono hsub_s).mul (ker.lam_cont.mono hsub_s).neg).intervalIntegrable_of_Icc
      hτ₁_le
  have hcov :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ₁_le hFg_cont hFg_deriv hInt_neg
  have hneg : (∫ s in τ₁..τ, frcχ.b s * (-ker.lam s)) =
      -(∫ s in τ₁..τ, frcχ.b s * ker.lam s) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
  rw [sub_self, hbar_sub, intervalIntegral.integral_same, hneg, zero_sub, neg_inj] at hcov
  exact hcov.symm

private lemma integral_frcχ_b_tauOne
    (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s))
    {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) (hle : ζ ≤ ker.barChi τ) :
    ∫ η in (0 : ℝ)..ζ, frcχ.b (ker.tauOne τ η) =
      frc.b (ker.tauOne τ ζ) - frc.b τ +
        ∫ s in ker.tauOne τ ζ..τ, integrandU ker frc (solU ker frc) (solV ker frc) s 0 := by
  obtain ⟨b', hb'_cont, hb'_deriv, hb'_eq⟩ := hb
  have hτ₁_mem : ker.tauOne τ ζ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ hζ
  have hτ₁_le : ker.tauOne τ ζ ≤ τ := ker.tauOne_le hτ hζ
  have hstep1 := integral_frcχ_b_tauOne_cov ker frcχ hτ hζ hle
  generalize ker.tauOne τ ζ = τ₁ at hτ₁_mem hτ₁_le hstep1 ⊢
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  have hsub_s : Icc τ₁ τ ⊆ Icc 0 ker.δ := Icc_subset_Icc hτ₁_mem.1 hτ.2
  have hIntU0 :=
    intervalIntegrable_fst_slice ker (continuousOn_integrandU_sol ker frc) h0 hτ₁_mem hτ
  have hIntb' : IntervalIntegrable b' volume τ₁ τ :=
    (hb'_cont.mono hsub_s).intervalIntegrable_of_Icc hτ₁_le
  have hcongr : ∫ s in τ₁..τ, frcχ.b s * ker.lam s =
      ∫ s in τ₁..τ, (integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ₁_le] at hs; exact hb'_eq s (hsub_s hs)
  have hftc_b : ∫ s in τ₁..τ, b' s = frc.b τ - frc.b τ₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ₁_le (frc.b_cont.mono hsub_s)
      (fun s hs ↦ (hb'_deriv s (hsub_s (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hτ₁_mem.1 hs.1) (lt_of_lt_of_le hs.2 hτ.2))) hIntb'
  rw [hstep1, hcongr, intervalIntegral.integral_sub hIntU0 hIntb', hftc_b]; ring

private lemma triangular_fubini_charPlus {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H ker.omegaSq)
    {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) (hle : ζ ≤ ker.barChi τ) :
    (∫ η in (0 : ℝ)..ζ, ∫ s in ker.tauOne τ η..τ, H (s, ker.charPlus s τ η)) =
      ∫ s in ker.tauOne τ ζ..τ, ∫ η in (ker.barChi τ - ker.barChi s)..ζ,
        H (s, ker.charPlus s τ η) := by
  set τ₁ := ker.tauOne τ ζ
  have hτ₁_mem : τ₁ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ hζ
  have hτ₁_le : τ₁ ≤ τ := ker.tauOne_le hτ hζ
  have hsub_s : Icc τ₁ τ ⊆ Icc 0 ker.δ := Icc_subset_Icc hτ₁_mem.1 hτ.2
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min ker.δ x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clamp x ∈ Icc 0 ker.δ := fun _ ↦
    ⟨le_max_left _ _, max_le ker.hδ_pos.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ {x}, x ∈ Icc 0 ker.δ → clamp x = x := fun hx ↦ by
    dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let barChiC : ℝ → ℝ := fun s ↦ ker.barChi (clamp s)
  have hbarChiC_cont : Continuous barChiC :=
    ker.continuousOn_barChi.comp_continuous hclamp_cont hclamp_mem
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | ker.barChi τ - barChiC q.2 < q.1}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt (continuous_const.sub (hbarChiC_cont.comp continuous_snd))
      continuous_fst).measurableSet
  let G : ℝ × ℝ → ℝ := fun q ↦ H (clamp q.2, clamp (q.1 - (ker.barChi τ - barChiC q.2)))
  have hG_cont : Continuous G :=
    hH.comp_continuous ((hclamp_cont.comp continuous_snd).prodMk
      (hclamp_cont.comp (continuous_fst.sub
        (continuous_const.sub (hbarChiC_cont.comp continuous_snd)))))
      fun _ ↦ ⟨hclamp_mem _, hclamp_mem _⟩
  have hG_int : Integrable (Function.uncurry fun η s ↦ T.indicator G (η, s))
      ((volume.restrict (Ioc 0 ζ)).prod (volume.restrict (Ioc τ₁ τ))) := by
    have hbase :
        Integrable G ((volume.restrict (Ioc 0 ζ)).prod (volume.restrict (Ioc τ₁ τ))) := by
      rw [Measure.prod_restrict]
      exact (hG_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hbase.indicator hT_meas
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hiff : ∀ η ∈ Ioc 0 ζ, ∀ s ∈ Ioc τ₁ τ, (η, s) ∈ T ↔ ker.tauOne τ η < s := by
    intro η hη s hs
    have hηI : η ∈ Icc 0 ker.δ := ⟨hη.1.le, hη.2.trans hζ.2⟩
    have hsI : s ∈ Icc 0 ker.δ := hsub_s (Ioc_subset_Icc_self hs)
    have hbar_t1 := ker.barChi_sub_barChi_tauOne hτ hηI (hη.2.trans hle)
    change ker.barChi τ - ker.barChi (clamp s) < η ↔ _
    rw [hclamp_eq hsI, ← ker.strictMonoOn_barChi.lt_iff_lt (ker.tauOne_mem hτ hηI) hsI]
    constructor <;> intro h <;> linarith
  have hlhs : (∫ η in Ioc 0 ζ, ∫ s in Ioc τ₁ τ, T.indicator G (η, s)) =
      ∫ η in (0 : ℝ)..ζ, ∫ s in ker.tauOne τ η..τ, H (s, ker.charPlus s τ η) := by
    rw [intervalIntegral.integral_of_le hζ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
    have hηI : η ∈ Icc 0 ker.δ := ⟨hη.1.le, hη.2.trans hζ.2⟩
    have hτ₁_le_η : τ₁ ≤ ker.tauOne τ η :=
      (ker.strictMonoOn_barChi.le_iff_le hτ₁_mem (ker.tauOne_mem hτ hηI)).mp
        (by linarith [ker.barChi_sub_barChi_tauOne hτ hζ hle,
          ker.barChi_sub_barChi_tauOne hτ hηI (hη.2.trans hle), hη.2])
    rw [intervalIntegral.integral_of_le (ker.tauOne_le hτ hηI)]
    have hS : Ioc τ₁ τ ∩ {s : ℝ | (η, s) ∈ T} = Ioc (ker.tauOne τ η) τ := by
      ext s; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioc]
      exact ⟨fun ⟨hs, hT⟩ ↦ ⟨(hiff η hη s hs).mp hT, hs.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_lt hτ₁_le_η h1, h2⟩,
          (hiff η hη s ⟨lt_of_le_of_lt hτ₁_le_η h1, h2⟩).mpr h1⟩⟩
    have hInd : ∀ s,
        T.indicator G (η, s) = ({s : ℝ | (η, s) ∈ T}).indicator (fun s ↦ G (η, s)) s :=
      fun s ↦ by by_cases h : (η, s) ∈ T <;> simp [h]
    have hTη : MeasurableSet {s : ℝ | (η, s) ∈ T} :=
      hT_meas.preimage (measurable_const.prodMk measurable_id)
    simp_rw [hInd]
    rw [setIntegral_indicator hTη, hS]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsI : s ∈ Icc 0 ker.δ := ⟨(ker.tauOne_nonneg hτ hηI).trans hs.1.le, hs.2.trans hτ.2⟩
    have hchI := ker.charPlus_mem_Icc hτ hηI (Ioc_subset_Icc_self hs)
    dsimp [G, barChiC]; rw [hclamp_eq hsI, ← ker.charPlus_def, hclamp_eq hchI]
  have hrhs : (∫ s in Ioc τ₁ τ, ∫ η in Ioc 0 ζ, T.indicator G (η, s)) =
      ∫ s in τ₁..τ, ∫ η in (ker.barChi τ - ker.barChi s)..ζ, H (s, ker.charPlus s τ η) := by
    rw [intervalIntegral.integral_of_le hτ₁_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsI : s ∈ Icc 0 ker.δ := hsub_s (Ioc_subset_Icc_self hs)
    have hc_nn : 0 ≤ ker.barChi τ - ker.barChi s :=
      sub_nonneg.mpr (ker.strictMonoOn_barChi.monotoneOn hsI hτ hs.2)
    have hc_le : ker.barChi τ - ker.barChi s ≤ ζ := by
      linarith [ker.strictMonoOn_barChi.monotoneOn hτ₁_mem hsI hs.1.le,
        ker.barChi_sub_barChi_tauOne hτ hζ hle]
    rw [intervalIntegral.integral_of_le hc_le]
    have hS : Ioc 0 ζ ∩ {η : ℝ | (η, s) ∈ T} = Ioc (ker.barChi τ - ker.barChi s) ζ := by
      ext η; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioc, T, barChiC, hclamp_eq hsI]
      exact ⟨fun ⟨hη, hlt⟩ ↦ ⟨hlt, hη.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_lt hc_nn h1, h2⟩, h1⟩⟩
    have hInd : ∀ η,
        T.indicator G (η, s) = ({η : ℝ | (η, s) ∈ T}).indicator (fun η ↦ G (η, s)) η :=
      fun η ↦ by by_cases h : (η, s) ∈ T <;> simp [h]
    have hTs : MeasurableSet {η : ℝ | (η, s) ∈ T} :=
      hT_meas.preimage (measurable_id.prodMk measurable_const)
    simp_rw [hInd]
    rw [setIntegral_indicator hTs, hS]
    refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
    have hchI : ker.charPlus s τ η ∈ Icc 0 ker.δ := by
      rw [ker.charPlus_def]
      exact ⟨by linarith [hη.1], by linarith [hη.2, hζ.2, hc_nn]⟩
    dsimp [G, barChiC]; rw [hclamp_eq hsI, ← ker.charPlus_def, hclamp_eq hchI]
  linarith [hswap]

private lemma uTilde_eq_opU_of_le_barChi
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
    (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s))
    {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) (hle : ζ ≤ ker.barChi τ) :
    uTilde ker frc frcχ (τ, ζ) =
      opU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) (τ, ζ) := by
  set τ₁ := ker.tauOne τ ζ
  have hτ₁_mem : τ₁ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ hζ
  have hτ₁_le : τ₁ ≤ τ := ker.tauOne_le hτ hζ
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  have hsub_s : Icc τ₁ τ ⊆ Icc 0 ker.δ := Icc_subset_Icc hτ₁_mem.1 hτ.2
  have hP_int := intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) hτ h0 hζ
  have htau_η : ContinuousOn (fun η : ℝ ↦ ker.tauOne τ η) (Icc 0 ζ) :=
    ker.continuousOn_tauOne.comp (f := fun η : ℝ ↦ (τ, η))
      (continuousOn_const.prodMk continuousOn_id)
      fun _ (hη : _ ∈ Icc 0 ζ) ↦ ⟨hτ, hη.1, hη.2.trans hζ.2⟩
  have hb_int : IntervalIntegrable (fun η ↦ frcχ.b (ker.tauOne τ η)) volume 0 ζ :=
    (frcχ.b_cont.comp htau_η
      fun _ (hη : _ ∈ Icc 0 ζ) ↦ ker.tauOne_mem hτ ⟨hη.1, hη.2.trans hζ.2⟩
      ).intervalIntegrable_of_Icc hζ.1
  have hrem_int : IntervalIntegrable
      (fun η ↦ ∫ s in ker.tauOne τ η..τ,
        integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) s (ker.charPlus s τ η)) volume 0 ζ :=
    (hP_int.sub hb_int).congr fun η hη ↦ by
      rw [Set.uIoc_of_le hζ.1] at hη
      have hfp := solU_eq_opU ker frcχ (p := (τ, η)) ⟨hτ, hη.1.le, hη.2.trans hζ.2⟩
      rw [opU_def] at hfp; linarith
  have hsplit : (∫ η in (0 : ℝ)..ζ, solU ker frcχ (τ, η)) =
      (∫ η in (0 : ℝ)..ζ, frcχ.b (ker.tauOne τ η)) +
      ∫ η in (0 : ℝ)..ζ, ∫ s in ker.tauOne τ η..τ,
        integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) s (ker.charPlus s τ η) := by
    rw [← intervalIntegral.integral_add hb_int hrem_int]
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [Set.uIcc_of_le hζ.1] at hη
    rw [solU_eq_opU ker frcχ (p := (τ, η)) ⟨hτ, hη.1, hη.2.trans hζ.2⟩, opU_def]
  have hfub := triangular_fubini_charPlus ker (continuousOn_integrandU_sol ker frcχ) hτ hζ hle
  have hshift :
      (∫ s in τ₁..τ, ∫ η in (ker.barChi τ - ker.barChi s)..ζ,
        integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) s (ker.charPlus s τ η)) =
      ∫ s in τ₁..τ,
        (integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s (ker.charPlus s τ ζ) -
          integrandU ker frc (solU ker frc) (solV ker frc) s 0) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ₁_le] at hs
      have hsI : s ∈ Icc 0 ker.δ := hsub_s hs
      have hchI : ker.charPlus s τ ζ ∈ Icc 0 ker.δ := ker.charPlus_mem_Icc hτ hζ hs
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun ξ ↦ integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) s ξ)
        (a := ker.barChi τ - ker.barChi s) (b := ζ) (ker.barChi τ - ker.barChi s)
      rw [sub_self, ← ker.charPlus_def s τ ζ] at hcomp
      simp_rw [ker.charPlus_def s τ]
      rw [hcomp, ← ker.charPlus_def s τ ζ,
        integral_integrandU_snd ker frc frcχ hE₁ hsI h0 hchI hchI.1]
      have hu0 : uTilde ker frc frcχ (s, 0) = solU ker frc (s, 0) := by
        simp [uTilde, solU_zero_snd ker frc hsI]
      have hv0 : vTilde ker frc frcχ (s, 0) = solV ker frc (s, 0) := by simp [vTilde]
      simp only [integrandU_def, hu0, hv0]
  have hInt1 := intervalIntegrable_charPlus_seg ker
    (continuousOn_integrandU ker frc (continuousOn_uTilde ker frc frcχ)
      (continuousOn_vTilde ker frc frcχ) (uTilde_vTilde_diff_quad ker frc frcχ))
    hτ hζ ⟨le_rfl, hτ₁_le⟩ ⟨hτ₁_le, le_rfl⟩ hτ₁_le
  have hInt2 :=
    intervalIntegrable_fst_slice ker (continuousOn_integrandU_sol ker frc) h0 hτ₁_mem hτ
  rw [opU_def]
  change frc.b τ + ∫ η in (0 : ℝ)..ζ, solU ker frcχ (τ, η) = _
  rw [hsplit, integral_frcχ_b_tauOne ker frc frcχ hb hτ hζ hle]
  dsimp only at hfub
  rw [hfub, hshift, intervalIntegral.integral_sub hInt1 hInt2]; ring

private lemma uTilde_eq_opU
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
    (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s))
    {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    uTilde ker frc frcχ p = opU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) p := by
  rcases p with ⟨τ, ζ⟩
  have hτ : τ ∈ Icc 0 ker.δ := hp.1; have hζ : ζ ∈ Icc 0 ker.δ := hp.2
  rcases le_or_gt ζ (ker.barChi τ) with hle | hgt
  · exact uTilde_eq_opU_of_le_barChi ker frc frcχ hE₁ hb hτ hζ hle
  · have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
    have hbar_mem : ker.barChi τ ∈ Icc 0 ker.δ := ⟨ker.barChi_nonneg hτ, barChi_le_delta ker hτ⟩
    have hP_int1 := intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) hτ h0 hbar_mem
    have hP_int2 := intervalIntegrable_snd_slice ker (continuousOn_solU ker frcχ) hτ hbar_mem hζ
    have hpart1 := uTilde_eq_opU_of_le_barChi ker frc frcχ hE₁ hb hτ hbar_mem le_rfl
    rw [opU_of_ge_barChi ker frc _ _ le_rfl] at hpart1
    have hch_bar : ∀ s, ker.charPlus s τ (ker.barChi τ) = ker.barChi s := fun s ↦ by
      rw [ker.charPlus_def]; ring
    let Hχ : ℝ × ℝ → ℝ := fun p ↦ integrandU ker frcχ (solU ker frcχ) (solV ker frcχ) p.1 p.2
    have hHχ_c : ContinuousOn Hχ ker.omegaSq := continuousOn_integrandU_sol ker frcχ
    have hcont_rect : ContinuousOn (fun q : ℝ × ℝ ↦ Hχ (q.1, ker.charPlus q.1 τ q.2))
        (Icc 0 τ ×ˢ Icc (ker.barChi τ) ζ) := by
      have hbar1 : ContinuousOn (fun q : ℝ × ℝ ↦ ker.barChi q.1)
          (Icc 0 τ ×ˢ Icc (ker.barChi τ) ζ) :=
        ker.continuousOn_barChi.comp continuous_fst.continuousOn
          fun _ (hq : _ ∈ Icc 0 τ ×ˢ Icc (ker.barChi τ) ζ) ↦ ⟨hq.1.1, hq.1.2.trans hτ.2⟩
      have hch : ContinuousOn (fun q : ℝ × ℝ ↦ ker.charPlus q.1 τ q.2)
          (Icc 0 τ ×ˢ Icc (ker.barChi τ) ζ) := by
        simp_rw [ker.charPlus_def]
        exact continuous_snd.continuousOn.sub (continuousOn_const.sub hbar1)
      have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, ker.charPlus q.1 τ q.2))
          (Icc 0 τ ×ˢ Icc (ker.barChi τ) ζ) := continuous_fst.continuousOn.prodMk hch
      refine hHχ_c.comp hmap fun q hq ↦ ?_
      have hq1 : q.1 ∈ Icc 0 ker.δ := ⟨hq.1.1, hq.1.2.trans hτ.2⟩
      have hle_b := ker.strictMonoOn_barChi.monotoneOn hq1 hτ hq.1.2
      exact ⟨hq1, by rw [ker.charPlus_def]; linarith [ker.barChi_nonneg hq1, hq.2.1],
        by rw [ker.charPlus_def]; linarith [hq.2.2, hζ.2]⟩
    have hpart2_eq : (∫ η in ker.barChi τ..ζ, solU ker frcχ (τ, η)) =
        ∫ η in ker.barChi τ..ζ, ∫ s in (0 : ℝ)..τ, Hχ (s, ker.charPlus s τ η) :=
      intervalIntegral.integral_congr fun η hη ↦ by
        rw [Set.uIcc_of_le hgt.le] at hη
        rw [solU_eq_opU ker frcχ (p := (τ, η)) ⟨hτ, (ker.barChi_nonneg hτ).trans hη.1,
          hη.2.trans hζ.2⟩, opU_of_ge_barChi ker frcχ _ _ hη.1]
    have hswap := (TauCeti.PDE.intervalIntegral_swap_of_continuousOn_banach
      (a := 0) (b := τ) (c := ker.barChi τ) (d := ζ)
      ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hcont_rect).symm
    have hshift :
        (∫ s in (0 : ℝ)..τ, ∫ η in ker.barChi τ..ζ, Hχ (s, ker.charPlus s τ η)) =
        ∫ s in (0 : ℝ)..τ,
          (integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s (ker.charPlus s τ ζ) -
            integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s (ker.barChi s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτ.1] at hs
        have hsI : s ∈ Icc 0 ker.δ := ⟨hs.1, hs.2.trans hτ.2⟩
        have hcomp := intervalIntegral.integral_comp_sub_right
          (f := fun ξ ↦ Hχ (s, ξ)) (a := ker.barChi τ) (b := ζ) (ker.barChi τ - ker.barChi s)
        rw [show ker.barChi τ - (ker.barChi τ - ker.barChi s) = ker.barChi s by ring,
          ← ker.charPlus_def s τ ζ] at hcomp
        simp_rw [ker.charPlus_def s τ]
        rw [hcomp, ← ker.charPlus_def s τ ζ]
        exact integral_integrandU_snd ker frc frcχ hE₁ hsI
          ⟨ker.barChi_nonneg hsI, barChi_le_delta ker hsI⟩
          (ker.charPlus_mem_Icc hτ hζ (by rw [ker.tauOne_eq_zero_of_ge hgt.le]; exact hs))
          (by rw [ker.charPlus_def]; linarith [hgt])
    have hcontU := continuousOn_integrandU ker frc (continuousOn_uTilde ker frc frcχ)
      (continuousOn_vTilde ker frc frcχ) (uTilde_vTilde_diff_quad ker frc frcχ)
    have hInt1 := intervalIntegrable_charPlus_seg ker hcontU hτ hζ
      (by rw [ker.tauOne_eq_zero_of_ge hgt.le]; exact ⟨le_rfl, hτ.1⟩)
      (by rw [ker.tauOne_eq_zero_of_ge hgt.le]; exact ⟨hτ.1, le_rfl⟩) hτ.1
    have hInt2 : IntervalIntegrable
        (fun s ↦ integrandU ker frc (uTilde ker frc frcχ) (vTilde ker frc frcχ) s (ker.barChi s))
        volume 0 τ :=
      (hcontU.comp
        (continuousOn_id.prodMk (ker.continuousOn_barChi.mono (Icc_subset_Icc_right hτ.2)))
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans hτ.2⟩, ker.barChi_nonneg ⟨hs.1, hs.2.trans hτ.2⟩,
          barChi_le_delta ker ⟨hs.1, hs.2.trans hτ.2⟩⟩).intervalIntegrable_of_Icc hτ.1
    rw [opU_of_ge_barChi ker frc _ _ hgt.le]
    change frc.b τ + ∫ η in (0 : ℝ)..ζ, solU ker frcχ (τ, η) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hP_int1 hP_int2, hpart2_eq]
    dsimp only at hswap
    rw [hswap, hshift, intervalIntegral.integral_sub hInt1 hInt2]
    change frc.b τ + ∫ η in (0 : ℝ)..ker.barChi τ, solU ker frcχ (τ, η) = _ at hpart1
    simp_rw [hch_bar] at hpart1
    linarith

private lemma uTilde_vTilde_eq_sol
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
    (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s)) :
    ∀ p ∈ ker.omegaSq,
      uTilde ker frc frcχ p = solU ker frc p ∧ vTilde ker frc frcχ p = solV ker frc p := by
  obtain ⟨C, hC, hq⟩ := uTilde_vTilde_quad_bound ker frc frcχ
  refine eq_sol_of_fixedPoint_of_quad_bound ker frc
    (continuousOn_uTilde ker frc frcχ) (continuousOn_vTilde ker frc frcχ)
    (fun _ hp ↦ ⟨uTilde_eq_opU ker frc frcχ hE₁ hb hp, vTilde_eq_opV ker frc frcχ hE₂ hp⟩)
    ⟨C + 3 * frc.M, by linarith [frc.hM_pos], fun p hp ↦ ?_⟩
  exact ⟨(abs_sub _ _).trans (by linarith [(hq p hp).1, (sol_bound ker frc hp).1]),
    (abs_sub _ _).trans (by linarith [(hq p hp).2, (sol_bound ker frc hp).2.1])⟩

section SpatialAPI

variable
  (hE₁ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
    HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ)
  (hE₂ : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
    HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ)
  (hb : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
    (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
    (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
      integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s))

include hE₁ hE₂ hb

/-- Integral reconstruction of `solU` in the vertical variable `χ` from `solU ker frcχ`. -/
theorem solU_eq_add_integral_snd {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    solU ker frc p = frc.b p.1 + ∫ η in (0 : ℝ)..p.2, solU ker frcχ (p.1, η) :=
  (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb p hp).1.symm

/-- Integral reconstruction of `solV` in the vertical variable `χ` from `solV ker frcχ`. -/
theorem solV_eq_add_integral_snd {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    solV ker frc p = solV ker frc (p.1, 0) + ∫ η in (0 : ℝ)..p.2, solV ker frcχ (p.1, η) :=
  (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb p hp).2.symm

/-- Spatial derivative `∂_χ U = solU ker frcχ` everywhere on `ker.omegaSq`. -/
theorem hasDerivWithinAt_solU_snd {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    HasDerivWithinAt (fun χ ↦ solU ker frc (p.1, χ)) (solU ker frcχ p) (Icc 0 ker.δ) p.2 :=
  (hasDerivWithinAt_vert_int ker (continuousOn_solU ker frcχ) (frc.b p.1) hp.1 hp.2).congr
    (fun χ hχ ↦ (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb (p.1, χ) ⟨hp.1, hχ⟩).1.symm)
    (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb p hp).1.symm

/-- Spatial derivative `∂_χ V = solV ker frcχ` everywhere on `ker.omegaSq`. -/
theorem hasDerivWithinAt_solV_snd {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    HasDerivWithinAt (fun χ ↦ solV ker frc (p.1, χ)) (solV ker frcχ p) (Icc 0 ker.δ) p.2 :=
  (hasDerivWithinAt_vert_int ker (continuousOn_solV ker frcχ) (solV ker frc (p.1, 0))
      hp.1 hp.2).congr
    (fun χ hχ ↦ (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb (p.1, χ) ⟨hp.1, hχ⟩).2.symm)
    (uTilde_vTilde_eq_sol ker frc frcχ hE₁ hE₂ hb p hp).2.symm

/-- Interior spatial partial derivative `partialSnd (solU ker frc) p = solU ker frcχ p`. -/
theorem partialSnd_solU {p : ℝ × ℝ} (hp : p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) :
    partialSnd (solU ker frc) p = solU ker frcχ p :=
  ((hasDerivWithinAt_solU_snd ker frc frcχ hE₁ hE₂ hb
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasDerivAt
    (Icc_mem_nhds hp.2.1 hp.2.2)).deriv

/-- Interior spatial partial derivative `partialSnd (solV ker frc) p = solV ker frcχ p`. -/
theorem partialSnd_solV {p : ℝ × ℝ} (hp : p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ) :
    partialSnd (solV ker frc) p = solV ker frcχ p :=
  ((hasDerivWithinAt_solV_snd ker frc frcχ hE₁ hE₂ hb
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasDerivAt
    (Icc_mem_nhds hp.2.1 hp.2.2)).deriv

end SpatialAPI

end SpatialRegularity

end Papers.arxiv_2306_13974
