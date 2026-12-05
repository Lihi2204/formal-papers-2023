module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Analysis.Noncompactness.Semigroup
public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2309_17030.SystemSemigroup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Semigroups.Resolvent.Perturbation
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Return-to-Home System Well-Posedness, Positivity, Mass Conservation, and Essential Growth Bound

Formalizes Section 4.1 (`Magal-article.tex:1224-1328`) of Pierre Magal's return-to-home model
(`arXiv:2309.17030v1`) under standard Lean axioms:

1. Full system generator `fullSysGen` (`𝒜_y + 𝒞_y`), semigroup `fullSysSemigroup`, well-posedness,
   Duhamel formula `(4.6)`, and componentwise integral equations `(4.7)` (`TH4.1`).
2. Positivity (`TH4.2`, `(4.8)`), total-mass ODE `(4.9)–(4.10)`, mass conservation `(4.11)`, and
   contraction/orbit boundedness (`TH4.3`).
3. Essential seminorm (`DE4.4`), compact perturbation invariance, repaired essential growth bound
   `LE4.5`, and disproof of the literal `lim_{t → ∞}` inequality (`le4_5_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups Topology
open scoped ENNReal NNReal Real

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).comp t
    (((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a))).congr_deriv (mul_comm _ a)

private lemma linearPMap_apply_congr {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst hAB hxy; rfl

/-! ### Section 4: Full system semigroup (`TH4.1`, `TH4.2`, `TH4.3`) -/

/-- Full system generator `𝒜_y + 𝒞_y` (`Magal-article.tex:1154-1221`). -/
def fullSysGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) : SystemSpace →ₗ.[ℝ] SystemSpace :=
  (compactCouplingOp σ hσ y γ χ : SystemSpace →ₗ[ℝ] SystemSpace) +ᵥ diagSysGen hε C hC γ α χ

theorem fullSysGen_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    fullSysGen hε C hC σ hσ y γ α χ =
      (compactCouplingOp σ hσ y γ χ : SystemSpace →ₗ[ℝ] SystemSpace) +ᵥ
        diagSysGen hε C hC γ α χ := (rfl)

@[simp]
theorem fullSysGen_domain_iff {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) (x : SystemSpace) :
    x ∈ (fullSysGen hε C hC σ hσ y γ α χ).domain ↔ sysV x ∈ (diffGen ε).domain := by
  rw [fullSysGen_def, LinearPMap.vadd_domain, mem_diagSysGen_domain_iff]

/-- Full system strongly continuous semigroup `{T_{𝒜_y + 𝒞_y}(t)}_{t ≥ 0}` (`TH4.1`). -/
def fullSysSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) : StronglyContinuousSemigroup SystemSpace :=
  (diagSysSemigroup hε C hC γ α χ).boundedPerturb (compactCouplingOp σ hσ y γ χ)

theorem fullSysSemigroup_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    fullSysSemigroup hε C hC σ hσ y γ α χ =
      (diagSysSemigroup hε C hC γ α χ).boundedPerturb (compactCouplingOp σ hσ y γ χ) := (rfl)

/-- Real-time solution operator `T_{𝒜_y + 𝒞_y}(t)` (`t ≤ 0` extended as `id`). -/
def fullSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ t : ℝ) : SystemSpace →L[ℝ] SystemSpace :=
  (fullSysSemigroup hε C hC σ hσ y γ α χ).realOperator t

theorem fullSysOp_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ t : ℝ) :
    fullSysOp hε C hC σ hσ y γ α χ t =
      (fullSysSemigroup hε C hC σ hσ y γ α χ).realOperator t := (rfl)

@[simp]
theorem fullSysOp_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    fullSysOp hε C hC σ hσ y γ α χ 0 = ContinuousLinearMap.id ℝ SystemSpace :=
  (fullSysSemigroup hε C hC σ hσ y γ α χ).realOperator_zero

theorem fullSysOp_of_nonpos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fullSysOp hε C hC σ hσ y γ α χ t = ContinuousLinearMap.id ℝ SystemSpace :=
  (fullSysSemigroup hε C hC σ hσ y γ α χ).realOperator_of_nonpos ht

theorem continuous_fullSysOp_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (x₀ : SystemSpace) :
    Continuous (fun t : ℝ ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) :=
  (fullSysSemigroup hε C hC σ hσ y γ α χ).continuous_realOperator_apply x₀

private lemma fullSysSemigroup_generator_vadd {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    (fullSysSemigroup hε C hC σ hσ y γ α χ).generator =
      (compactCouplingOp σ hσ y γ χ : SystemSpace →ₗ[ℝ] SystemSpace) +ᵥ
        (diagSysSemigroup hε C hC γ α χ).generator := by
  rw [fullSysSemigroup_def, StronglyContinuousSemigroup.boundedPerturb_generator]

private lemma fullSysGen_apply_eq_vadd {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (z : (fullSysGen hε C hC σ hσ y γ α χ).domain) :
    fullSysGen hε C hC σ hσ y γ α χ z =
      compactCouplingOp σ hσ y γ χ z.1 +
        diagSysGen hε C hC γ α χ
          ⟨z.1, (mem_diagSysGen_domain_iff hε C hC γ α χ z.1).mpr
            ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ z.1).mp z.2)⟩ := rfl

/-- Generator identification for the full system semigroup (`TH4.1`). -/
theorem fullSysSemigroup_generator {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    (fullSysSemigroup hε C hC σ hσ y γ α χ).generator = fullSysGen hε C hC σ hσ y γ α χ := by
  rw [fullSysSemigroup_generator_vadd, diagSysSemigroup_generator, fullSysGen_def]

/-- The full system orbit `t ↦ fullSysOp ... t x₀` is a mild solution (`TH4.1`). -/
theorem fullSysOp_isMildSolution {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (x₀ : SystemSpace) :
    IsMildSolution (fullSysGen hε C hC σ hσ y γ α χ) x₀
      (fun t ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) := by
  rw [← fullSysSemigroup_generator hε C hC σ hσ y γ α χ]
  exact (fullSysSemigroup hε C hC σ hσ y γ α χ).isMildSolution_realOperator x₀

/-- Uniqueness of mild solutions for `fullSysGen` on `[0, ∞)` (`TH4.1`). -/
theorem eqOn_fullSysOp_of_isMildSolution {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    {x₀ : SystemSpace} {x : ℝ → SystemSpace}
    (hx : IsMildSolution (fullSysGen hε C hC σ hσ y γ α χ) x₀ x) :
    EqOn x (fun t ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) (Ici 0) := by
  rw [← fullSysSemigroup_generator hε C hC σ hσ y γ α χ] at hx
  exact fun _ ht ↦ hx.eq_realOperator ht

/-- Variation-of-constants Duhamel formula `(4.6)` (`TH4.1`, `Magal-article.tex:1237-1251`). -/
theorem fullSysOp_duhamel {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) (x₀ : SystemSpace) {t : ℝ} (ht : 0 ≤ t) :
    fullSysOp hε C hC σ hσ y γ α χ t x₀ =
      diagSysOp hε C hC γ α χ t x₀ +
        ∫ s in Ioc (0 : ℝ) t, diagSysOp hε C hC γ α χ (t - s)
          (compactCouplingOp σ hσ y γ χ (fullSysOp hε C hC σ hσ y γ α χ s x₀)) := by
  have hd := (diagSysSemigroup hε C hC γ α χ).realOperator_eq_duhamel_of_generator_eq_vadd
    (fullSysSemigroup_generator_vadd hε C hC σ hσ y γ α χ) x₀ ht
  rw [StronglyContinuousSemigroup.duhamel_apply] at hd
  simpa only [← fullSysOp_def, ← diagSysOp_def] using hd

private lemma fullSysOp_duhamel_integrand_int {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (x₀ : SystemSpace) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ diagSysOp hε C hC γ α χ (t - s)
      (compactCouplingOp σ hσ y γ χ (fullSysOp hε C hC σ hσ y γ α χ s x₀)))
      (Ioc 0 t) volume := by
  let S := diagSysSemigroup hε C hC γ α χ
  have hc : Continuous (fun s : ℝ ↦
      S.realOperator (t - s) (compactCouplingOp σ hσ y γ χ
        (fullSysOp hε C hC σ hσ y γ α χ s x₀))) := by
    rw [← continuousOn_univ]
    exact (S.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      ((compactCouplingOp σ hσ y γ χ).continuous.comp
        (continuous_fullSysOp_apply hε C hC σ hσ y γ α χ x₀)).continuousOn)
  exact ((hc.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self).congr_fun
      (fun s _ ↦ (diagSysOp_def hε C hC γ α χ (t - s)).symm ▸ rfl) measurableSet_Ioc

private lemma hasDerivWithinAt_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, f s) (f t) (Ici 0) t := by
  have hint := hf.intervalIntegrable (μ := volume) 0 t
  rcases ht.eq_or_lt with rfl | _
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hf.stronglyMeasurableAtFilter volume (𝓝[>] (0 : ℝ))) hf.continuousWithinAt
  · exact (intervalIntegral.integral_hasDerivAt_right hint
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt).hasDerivWithinAt

/-- Full system well-posedness, Duhamel formula `(4.6)`, and componentwise integral equations
`(4.7)` (`TH4.1`, `Magal-article.tex:1224-1262`). -/
theorem th4_1 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) (x₀ : SystemSpace) :
    IsMildSolution (fullSysGen hε C hC σ hσ y γ α χ) x₀
        (fun t ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) ∧
      (∀ x : ℝ → SystemSpace, IsMildSolution (fullSysGen hε C hC σ hσ y γ α χ) x₀ x →
        EqOn x (fun t ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        fullSysOp hε C hC σ hσ y γ α χ t x₀ =
          diagSysOp hε C hC γ α χ t x₀ +
            ∫ s in Ioc (0 : ℝ) t, diagSysOp hε C hC γ α χ (t - s)
              (compactCouplingOp σ hσ y γ χ (fullSysOp hε C hC σ hσ y γ α χ s x₀))) ∧
      (∀ t : ℝ, 0 ≤ t →
        sysU (fullSysOp hε C hC σ hσ y γ α χ t x₀) =
          Real.exp (-(γ * t)) * sysU x₀ +
            ∫ s in Ioc (0 : ℝ) t,
              Real.exp (-(γ * (t - s))) *
                (χ * l1Mass (sysW (fullSysOp hε C hC σ hσ y γ α χ s x₀))) ∧
        sysV (fullSysOp hε C hC σ hσ y γ α χ t x₀) =
          Real.exp (-(α * t)) • fullOp hε C hC t (sysV x₀) +
            ∫ s in Ioc (0 : ℝ) t,
              (Real.exp (-(α * (t - s))) *
                (γ * sysU (fullSysOp hε C hC σ hσ y γ α χ s x₀))) •
                fullOp hε C hC (t - s) (homeGaussianLp σ hσ y) ∧
        sysW (fullSysOp hε C hC σ hσ y γ α χ t x₀) =
          Real.exp (-(χ * t)) • sysW x₀ +
            ∫ s in Ioc (0 : ℝ) t,
              (α * Real.exp (-(χ * (t - s)))) •
                sysV (fullSysOp hε C hC σ hσ y γ α χ s x₀)) := by
  refine ⟨fullSysOp_isMildSolution hε C hC σ hσ y γ α χ x₀,
    fun _ hx ↦ eqOn_fullSysOp_of_isMildSolution hε C hC σ hσ y γ α χ hx,
    fun t ht ↦ fullSysOp_duhamel hε C hC σ hσ y γ α χ x₀ ht, fun t ht ↦ ?_⟩
  have hint := fullSysOp_duhamel_integrand_int hε C hC σ hσ y γ α χ x₀ t
  have hduh := fullSysOp_duhamel hε C hC σ hσ y γ α χ x₀ ht
  refine ⟨?_, ?_, ?_⟩
  · have hu := congrArg sysUL hduh
    rw [sysUL.map_add, sysUL_apply, sysUL_apply, sysU_diagSysOp hε C hC γ α χ ht,
      ← sysUL.integral_comp_comm hint] at hu
    refine hu.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
    rw [sysUL_apply, sysU_diagSysOp hε C hC γ α χ (sub_nonneg.mpr hs.2),
      compactCouplingOp_apply, sysU_sysMk]
  · have hv := congrArg sysVL hduh
    rw [sysVL.map_add, sysVL_apply, sysVL_apply, sysV_diagSysOp hε C hC γ α χ ht,
      ← sysVL.integral_comp_comm hint] at hv
    refine hv.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
    rw [sysVL_apply, sysV_diagSysOp hε C hC γ α χ (sub_nonneg.mpr hs.2),
      compactCouplingOp_apply, sysV_sysMk, map_smul, smul_smul]
  · let sol : ℝ → SystemSpace := fun s ↦ fullSysOp hε C hC σ hσ y γ α χ s x₀
    let v : ℝ → L1R2 := fun s ↦ sysV (sol s)
    let w : ℝ → L1R2 := fun s ↦ sysW (sol s)
    have hm := fullSysOp_isMildSolution hε C hC σ hσ y γ α χ x₀
    have hsol_cont : Continuous sol := continuous_fullSysOp_apply hε C hC σ hσ y γ α χ x₀
    have hv_cont : Continuous v := by
      simpa only [v, Function.comp_def, sysVL_apply] using sysVL.continuous.comp hsol_cont
    have hw_cont : Continuous w := by
      simpa only [w, Function.comp_def, sysWL_apply] using sysWL.continuous.comp hsol_cont
    have hrhs_cont : Continuous (fun s : ℝ ↦ α • v s - χ • w s) :=
      (hv_cont.const_smul α).sub (hw_cont.const_smul χ)
    have hw_int : ∀ r : ℝ, 0 ≤ r → w r - sysW x₀ = ∫ s in (0 : ℝ)..r, (α • v s - χ • w s) := by
      intro r hr
      have hsol_int : IntegrableOn sol (Ioc 0 r) volume :=
        (hsol_cont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hlhs := congrArg sysWL (hm.map_integral_eq_sub hr)
      rw [fullSysGen_apply_eq_vadd, sysWL_apply, sysW_add, compactCouplingOp_apply, sysW_sysMk,
        diagSysGen_apply_w, zero_add, sysWL.map_sub, sysWL_apply, sysWL_apply] at hlhs
      change α • sysV (∫ s in Ioc 0 r, sol s) - χ • sysW (∫ s in Ioc 0 r, sol s) =
        w r - sysW x₀ at hlhs
      rw [← sysVL_apply, ← sysWL_apply, ← sysVL.integral_comp_comm hsol_int,
        ← sysWL.integral_comp_comm hsol_int] at hlhs
      simp_rw [sysVL_apply, sysWL_apply] at hlhs
      rw [← hlhs, intervalIntegral.integral_of_le hr, ← integral_smul α v, ← integral_smul χ w]
      exact (integral_sub
        (((hv_cont.const_smul α).continuousOn.integrableOn_compact (μ := volume)
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (((hw_cont.const_smul χ).continuousOn.integrableOn_compact (μ := volume)
          isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm
    have hw_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt w (α • v r - χ • w r) (Ici 0) r :=
      fun r (hr : 0 ≤ r) ↦
        ((hasDerivWithinAt_primitive_Ici hrhs_cont hr).add_const (sysW x₀)).congr
          (fun s hs ↦ by rw [← hw_int s hs, sub_add_cancel])
          (by rw [← hw_int r hr, sub_add_cancel])
    have hmul_deriv : ∀ r ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun s : ℝ ↦ Real.exp (χ * s) • w s)
          ((α * Real.exp (χ * r)) • v r) (Ioi r) r := fun r hr ↦ by
      refine (((hasDerivAt_exp_mul χ r).hasDerivWithinAt (s := Ici 0)).smul
        (hw_deriv r hr.1.le) |>.mono (Set.Ioi_subset_Ici_iff.mpr hr.1.le)).congr_deriv ?_
      rw [mul_comm χ (Real.exp (χ * r)), smul_sub, smul_smul, smul_smul]; module
    have hftc_cont : Continuous (fun s : ℝ ↦ (α * Real.exp (χ * s)) • v s) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).smul hv_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul hw_cont).continuousOn)
      hmul_deriv (hftc_cont.intervalIntegrable (μ := volume) 0 t)
    change ∫ s in (0 : ℝ)..t, (α * Real.exp (χ * s)) • v s =
      Real.exp (χ * t) • w t - Real.exp (χ * 0) • w 0 at hftc
    rw [mul_zero, Real.exp_zero, one_smul, show w 0 = sysW x₀ by simp [w, sol],
      intervalIntegral.integral_of_le ht] at hftc
    have hsol_w := congrArg (fun z : L1R2 ↦ Real.exp (-(χ * t)) • z) (eq_add_of_sub_eq' hftc.symm)
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_add,
      ← integral_smul] at hsol_w
    refine hsol_w.trans (congrArg (Real.exp (-(χ * t)) • sysW x₀ + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_))
    rw [smul_smul]; congr 1
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma mapsTo_closedConvexCone_of_boundedPerturb {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} {K : ConvexCone ℝ X} (hKc : IsClosed (K : Set X))
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator)
    (hS : ∀ t : ℝ≥0, MapsTo (S t) (K : Set X) (K : Set X))
    (hB : MapsTo B (K : Set X) (K : Set X)) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (T.realOperator t) (K : Set X) (K : Set X) := by
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  obtain ⟨ωT, _, _⟩ := T.existsGrowthBound
  let mu₀ : ℝ := max (max ωS ωT) 0 + MS * ‖B‖ + 1
  have h_ev : ∀ᶠ mu : ℝ in atTop,
      MapsTo (mu • LinearPMap.resolvent T.generator mu) (K : Set X) (K : Set X) := by
    filter_upwards [eventually_gt_atTop mu₀] with mu hmu
    have h0B : 0 ≤ MS * ‖B‖ := mul_nonneg (zero_le_one.trans hbS.one_le) (norm_nonneg B)
    have hω : ωS ≤ max (max ωS ωT) 0 := (le_max_left ωS ωT).trans (le_max_left _ 0)
    have h0' : 0 ≤ max (max ωS ωT) 0 := le_max_right _ 0
    have hmuS : ωS < mu := by dsimp only [mu₀] at hmu; linarith
    have hmu0 : 0 < mu := by dsimp only [mu₀] at hmu; linarith
    let R : X →L[ℝ] X := LinearPMap.resolvent S.generator mu
    have hR_pos := S.mapsTo_resolvent_convexCone_of_mapsTo hbS hKc hS hmuS
    have hBR_lt : ‖B * R‖ < 1 := by
      calc ‖B * R‖ ≤ ‖B‖ * ‖R‖ := norm_mul_le B R
        _ ≤ ‖B‖ * (MS / (mu - ωS)) :=
            mul_le_mul_of_nonneg_left (S.norm_generator_resolvent_le hbS hmuS) (norm_nonneg B)
        _ = (MS * ‖B‖) / (mu - ωS) := by ring
        _ < 1 := (div_lt_one (sub_pos.mpr hmuS)).mpr (by dsimp only [mu₀] at hmu; linarith)
    have hresT_eq : LinearPMap.resolvent T.generator mu = R * Ring.inverse (1 - B * R) := by
      rw [hgen]
      exact LinearPMap.resolvent_eq_of_isResolventAt
        (ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent B
          (S.mem_resolventSet_generator hbS hmuS) (isUnit_one_sub_of_norm_lt_one hBR_lt))
    intro u hu
    have hpow_pos : ∀ k : ℕ, ((B * R) ^ k) u ∈ (K : Set X) := fun k ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih => rw [pow_succ']; exact hB (hR_pos ih)
    have h0K : (0 : X) ∈ (K : Set X) := by
      have hscale : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • u) atTop (𝓝 (0 : X)) := by
        simpa only [zero_smul] using hscale.smul_const u
      exact hKc.mem_of_tendsto htend (Eventually.of_forall fun n ↦
        K.smul_mem (inv_pos.mpr (by positivity)) hu)
    have hsum_pos : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((B * R) ^ k) u) ∈ (K : Set X) := fun n ↦ by
      induction n with
      | zero => simpa using h0K
      | succ n ih => rw [Finset.sum_range_succ]; exact K.add_mem ih (hpow_pos n)
    have hhas : HasSum (fun k : ℕ ↦ ((B * R) ^ k) u) (Ring.inverse (1 - B * R) u) := by
      simpa only [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ X u).hasSum (hasSum_geom_series_inverse (B * R) hBR_lt)
    exact K.smul_mem hmu0 (by
      rw [hresT_eq]
      exact hR_pos (hKc.mem_of_tendsto hhas.tendsto_sum_nat (Eventually.of_forall hsum_pos)))
  have hT_nn := T.mapsTo_of_eventually_mapsTo_smul_resolvent hKc K.convex h_ev
  intro u hu
  have hrew : T.realOperator t u = T ⟨t, ht⟩ u := by
    rw [T.realOperator_def]; congr 2; exact Subtype.ext (Real.coe_toNNReal t ht)
  rw [hrew]; exact hT_nn ⟨t, ht⟩ hu

/-- Positivity of the full system semigroup (`TH4.2`, `(4.8)`, `Magal-article.tex:1265-1269`):
for `0 ≤ γ`, `0 ≤ α`, `0 ≤ χ`, and `t ≥ 0`, `T_{𝒜_y + 𝒞_y}(t)(X₊) ⊆ X₊`. -/
theorem th4_2 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ t : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ)
    (ht : 0 ≤ t) :
    MapsTo (fullSysOp hε C hC σ hσ y γ α χ t) (systemPosCone : Set SystemSpace)
      (systemPosCone : Set SystemSpace) :=
  mapsTo_closedConvexCone_of_boundedPerturb isClosed_systemPosCone
    (fullSysSemigroup_generator_vadd hε C hC σ hσ y γ α χ)
    (fun s ↦ by
      rw [← StronglyContinuousSemigroup.realOperator_coe, ← diagSysOp_def]
      exact diagSysOp_mapsTo_posCone hε C hC hα s.coe_nonneg)
    (compactCouplingOp_mapsTo_posCone σ hσ y hγ hχ) ht

private lemma l1Mass_diffConvGen_eq_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (v : (diffConvGen hε C hC).domain) :
    l1Mass (diffConvGen hε C hC v) = 0 := by
  let S := fullSemigroup hε C hC
  have hv_dom : (v : L1R2) ∈ S.domain := by
    rw [← StronglyContinuousSemigroup.generator_domain, fullSemigroup_generator hε C hC]
    exact v.2
  have heq : S.generator ⟨v.1, by rw [S.generator_domain]; exact hv_dom⟩ =
      diffConvGen hε C hC v :=
    linearPMap_apply_congr (fullSemigroup_generator hε C hC) rfl _ _
  have hd1 := l1Mass.hasFDerivAt.comp_hasDerivWithinAt 0
    (S.realOperator_hasDerivWithinAt_zero ⟨v.1, hv_dom⟩)
  have hd2 : HasDerivWithinAt (l1Mass ∘ fun t : ℝ ↦ S.realOperator t v.1) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (l1Mass v.1)).congr
      (fun t (ht : 0 ≤ t) ↦ by rw [Function.comp_apply, ← fullOp_def, l1Mass_fullOp hε C hC ht])
      (by simp)
  rw [← heq]
  simpa [ContinuousLinearMap.fderiv] using
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv (Ici 0) hd1 hd2

private lemma fullSys_mild_proj_deriv {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    (x₀ : SystemSpace) (L K : SystemSpace →L[ℝ] ℝ)
    (hLK : ∀ z : (fullSysGen hε C hC σ hσ y γ α χ).domain,
      L (fullSysGen hε C hC σ hσ y γ α χ z) = K z.1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ L (fullSysOp hε C hC σ hσ y γ α χ s x₀))
      (K (fullSysOp hε C hC σ hσ y γ α χ t x₀)) (Ici 0) t := by
  let sol : ℝ → SystemSpace := fun s ↦ fullSysOp hε C hC σ hσ y γ α χ s x₀
  have hm := fullSysOp_isMildSolution hε C hC σ hσ y γ α χ x₀
  have hsol_cont : Continuous sol := continuous_fullSysOp_apply hε C hC σ hσ y γ α χ x₀
  have hint_eq : ∀ r : ℝ, 0 ≤ r →
      L (sol r) = L x₀ + ∫ s in (0 : ℝ)..r, (K ∘ sol) s := fun r hr ↦ by
    have hsol_int : IntegrableOn sol (Ioc 0 r) volume :=
      (hsol_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h1 := congrArg L (hm.map_integral_eq_sub hr)
    rw [hLK ⟨_, hm.integral_mem_domain hr⟩, L.map_sub, ← K.integral_comp_comm hsol_int,
      ← intervalIntegral.integral_of_le hr] at h1
    exact eq_add_of_sub_eq' h1.symm
  exact ((hasDerivWithinAt_primitive_Ici (K.continuous.comp hsol_cont) ht).const_add (L x₀)).congr
    (fun s hs ↦ (hint_eq s hs).trans rfl) ((hint_eq t ht).trans rfl)

/-- Componentwise ODEs `(4.9)` and initial conditions `(4.10)` (`TH4.3`,
`Magal-article.tex:1273-1290`). -/
theorem th4_3_ode {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) (x₀ : SystemSpace) :
    let u : ℝ → ℝ := fun t ↦ sysU (fullSysOp hε C hC σ hσ y γ α χ t x₀)
    let V : ℝ → ℝ := fun t ↦ ∫ z : R2, sysV (fullSysOp hε C hC σ hσ y γ α χ t x₀) z
    let W : ℝ → ℝ := fun t ↦ ∫ z : R2, sysW (fullSysOp hε C hC σ hσ y γ α χ t x₀) z
    (u 0 = sysU x₀ ∧ V 0 = ∫ z : R2, sysV x₀ z ∧ W 0 = ∫ z : R2, sysW x₀ z) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt u (χ * W t - γ * u t) (Ici 0) t ∧
        HasDerivWithinAt V (-(α * V t) + γ * u t) (Ici 0) t ∧
        HasDerivWithinAt W (α * V t - χ * W t) (Ici 0) t := by
  dsimp only
  refine ⟨⟨by simp, by simp, by simp⟩, fun t ht ↦ ?_⟩
  have hu := fullSys_mild_proj_deriv hε C hC σ hσ y γ α χ x₀ sysUL
    (χ • l1Mass.comp sysWL - γ • sysUL) (fun z ↦ by
      rw [fullSysGen_apply_eq_vadd, sysUL_apply, sysU_add, compactCouplingOp_apply, sysU_sysMk,
        diagSysGen_apply_u]
      simp [sub_eq_add_neg]) ht
  have hV := fullSys_mild_proj_deriv hε C hC σ hσ y γ α χ x₀ (l1Mass.comp sysVL)
    ((-α) • l1Mass.comp sysVL + γ • sysUL) (fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, sysVL_apply, fullSysGen_apply_eq_vadd, sysV_add,
        compactCouplingOp_apply, sysV_sysMk, diagSysGen_apply_v, map_add, map_sub, map_smul,
        map_smul, l1Mass_diffConvGen_eq_zero hε C hC _, zero_sub, l1Mass_homeGaussianLp hσ y]
      simp [smul_eq_mul]; ring) ht
  have hW := fullSys_mild_proj_deriv hε C hC σ hσ y γ α χ x₀ (l1Mass.comp sysWL)
    (α • l1Mass.comp sysVL - χ • l1Mass.comp sysWL) (fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, sysWL_apply, fullSysGen_apply_eq_vadd, sysW_add,
        compactCouplingOp_apply, sysW_sysMk, zero_add, diagSysGen_apply_w, map_sub, map_smul,
        map_smul]
      simp [smul_eq_mul]) ht
  exact ⟨by simpa [sub_eq_add_neg] using hu, by simpa [l1Mass_apply, neg_mul] using hV,
    by simpa [l1Mass_apply] using hW⟩

/-- Conservation of total population mass `(4.11)` (`TH4.3`, `Magal-article.tex:1291-1295`):
`systemMass (fullSysOp ... t x₀) = systemMass x₀` for all `t ≥ 0` and `x₀ ∈ SystemSpace`. -/
theorem th4_3_mass {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) (x₀ : SystemSpace) {t : ℝ} (ht : 0 ≤ t) :
    systemMass (fullSysOp hε C hC σ hσ y γ α χ t x₀) = systemMass x₀ := by
  have hgen0 : ∀ z : (fullSysGen hε C hC σ hσ y γ α χ).domain,
      systemMass (fullSysGen hε C hC σ hσ y γ α χ z) = (0 : SystemSpace →L[ℝ] ℝ) z.1 := fun z ↦ by
    let zd : (diagSysGen hε C hC γ α χ).domain :=
      ⟨z.1, (mem_diagSysGen_domain_iff hε C hC γ α χ z.1).mpr
        ((fullSysGen_domain_iff hε C hC σ hσ y γ α χ z.1).mp z.2)⟩
    let zv : (diffConvGen hε C hC).domain :=
      ⟨sysV z.1, mem_diffConvGen_of_mem hε C hC
        ((mem_diagSysGen_domain_iff hε C hC γ α χ z.1).mp zd.2)⟩
    have hu : sysU (fullSysGen hε C hC σ hσ y γ α χ z) =
        χ * l1Mass (sysW z.1) + (-γ * sysU z.1) := by
      rw [fullSysGen_apply_eq_vadd, sysU_add, compactCouplingOp_apply, sysU_sysMk,
        diagSysGen_apply_u]
    have hv : l1Mass (sysV (fullSysGen hε C hC σ hσ y γ α χ z)) =
        γ * sysU z.1 + (-α * l1Mass (sysV z.1)) := by
      rw [fullSysGen_apply_eq_vadd, sysV_add, compactCouplingOp_apply, sysV_sysMk]
      have hdv : sysV (diagSysGen hε C hC γ α χ zd) = diffConvGen hε C hC zv - α • sysV z.1 :=
        diagSysGen_apply_v hε C hC γ α χ zd
      rw [hdv, map_add, map_sub, map_smul, map_smul, l1Mass_homeGaussianLp hσ y,
        l1Mass_diffConvGen_eq_zero hε C hC zv, smul_eq_mul, smul_eq_mul, mul_one, zero_sub]
      ring
    have hw : l1Mass (sysW (fullSysGen hε C hC σ hσ y γ α χ z)) =
        α * l1Mass (sysV z.1) - χ * l1Mass (sysW z.1) := by
      rw [fullSysGen_apply_eq_vadd, sysW_add, compactCouplingOp_apply, sysW_sysMk, zero_add]
      have hdw : sysW (diagSysGen hε C hC γ α χ zd) = α • sysV z.1 - χ • sysW z.1 :=
        diagSysGen_apply_w hε C hC γ α χ zd
      rw [hdw, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [systemMass_apply, hu, hv, hw]; change _ = (0 : ℝ); ring
  have hconst := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici
    (fun _ hr ↦ fullSys_mild_proj_deriv hε C hC σ hσ y γ α χ x₀ systemMass 0 hgen0 hr)
    (mem_Ici.mpr le_rfl) ht
  simpa [fullSysOp_zero] using hconst.symm

/-- Norm conservation on the positive cone: for `0 ≤ γ, α, χ` and `x₀ ∈ X₊`,
`‖fullSysOp ... t x₀‖ = ‖x₀‖` for all `t ≥ 0`. -/
theorem norm_fullSysOp_eq_of_mem_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ t : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    {x₀ : SystemSpace} (hx₀ : x₀ ∈ systemPosCone) :
    ‖fullSysOp hε C hC σ hσ y γ α χ t x₀‖ = ‖x₀‖ := by
  rw [← systemMass_eq_norm_of_mem (th4_2 hε C hC σ hσ y hγ hα hχ ht hx₀),
    th4_3_mass hε C hC σ hσ y γ α χ x₀ ht, systemMass_eq_norm_of_mem hx₀]

private lemma l1PosPart_mem (v₀ : L1R2) : MeasureTheory.Lp.posPart v₀ ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg]
  exact (Lp.coeFn_posPart v₀).mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact le_max_right _ _

private lemma l1NegPart_mem (v₀ : L1R2) : MeasureTheory.Lp.negPart v₀ ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg]
  exact (Lp.coeFn_negPart_eq_max v₀).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]; exact le_max_right _ _

private lemma l1Norm_posPart_add_negPart (v₀ : L1R2) :
    ‖MeasureTheory.Lp.posPart v₀‖ + ‖MeasureTheory.Lp.negPart v₀‖ = ‖v₀‖ := by
  rw [← l1Mass_eq_norm_of_mem (l1PosPart_mem v₀), ← l1Mass_eq_norm_of_mem (l1NegPart_mem v₀),
    l1Mass_apply, l1Mass_apply, ← integral_add (memLp_one_iff_integrable.mp (Lp.memLp _))
      (memLp_one_iff_integrable.mp (Lp.memLp _)), norm_l1_eq_integral v₀]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_posPart v₀, Lp.coeFn_negPart_eq_max v₀] with x h1 h2
  rw [h1, h2, Real.norm_eq_abs]
  rcases le_total (v₀ x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]

private lemma l1Eq_posPart_sub_negPart (v₀ : L1R2) :
    v₀ = MeasureTheory.Lp.posPart v₀ - MeasureTheory.Lp.negPart v₀ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (MeasureTheory.Lp.posPart v₀) (MeasureTheory.Lp.negPart v₀),
    Lp.coeFn_posPart v₀, Lp.coeFn_negPart_eq_max v₀] with x hsub hpos hneg
  rw [hsub, Pi.sub_apply, hpos, hneg]
  rcases le_total (v₀ x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

/-- Contraction bound `‖T_{𝒜_y + 𝒞_y}(t)‖ ≤ 1` for `0 ≤ γ, α, χ` (`TH4.3`). -/
theorem norm_fullSysOp_le_one {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ)
    (t : ℝ) : ‖fullSysOp hε C hC σ hσ y γ α χ t‖ ≤ 1 := by
  rcases le_or_gt 0 t with ht | ht
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    let xp := sysMk (max (sysU x) 0) (MeasureTheory.Lp.posPart (sysV x))
      (MeasureTheory.Lp.posPart (sysW x))
    let xn := sysMk (max (-sysU x) 0) (MeasureTheory.Lp.negPart (sysV x))
      (MeasureTheory.Lp.negPart (sysW x))
    have hxp : xp ∈ systemPosCone := by
      rw [mem_systemPosCone_iff]
      simp only [xp, sysU_sysMk, sysV_sysMk, sysW_sysMk]
      exact ⟨le_max_right _ _, l1PosPart_mem _, l1PosPart_mem _⟩
    have hxn : xn ∈ systemPosCone := by
      rw [mem_systemPosCone_iff]
      simp only [xn, sysU_sysMk, sysV_sysMk, sysW_sysMk]
      exact ⟨le_max_right _ _, l1NegPart_mem _, l1NegPart_mem _⟩
    have hx_dec : x = xp - xn := by
      apply systemSpace_ext
      · rw [sysU_sub]; simp only [xp, xn, sysU_sysMk]
        rcases le_total (sysU x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; linarith
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; linarith
      · rw [sysV_sub]; simp only [xp, xn, sysV_sysMk]; exact l1Eq_posPart_sub_negPart (sysV x)
      · rw [sysW_sub]; simp only [xp, xn, sysW_sysMk]; exact l1Eq_posPart_sub_negPart (sysW x)
    have hnorm_dec : ‖xp‖ + ‖xn‖ = ‖x‖ := by
      rw [norm_sysMk, norm_sysMk, norm_systemSpace_eq x, abs_of_nonneg (le_max_right _ _),
        abs_of_nonneg (le_max_right _ _)]
      have hu : max (sysU x) 0 + max (-sysU x) 0 = |sysU x| := by
        rcases le_total (sysU x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
      linarith [l1Norm_posPart_add_negPart (sysV x), l1Norm_posPart_add_negPart (sysW x)]
    calc ‖fullSysOp hε C hC σ hσ y γ α χ t x‖
        = ‖fullSysOp hε C hC σ hσ y γ α χ t xp - fullSysOp hε C hC σ hσ y γ α χ t xn‖ := by
          conv_lhs => rw [hx_dec, map_sub]
      _ ≤ ‖fullSysOp hε C hC σ hσ y γ α χ t xp‖ + ‖fullSysOp hε C hC σ hσ y γ α χ t xn‖ :=
          norm_sub_le _ _
      _ = ‖xp‖ + ‖xn‖ := by
          rw [norm_fullSysOp_eq_of_mem_posCone hε C hC σ hσ y hγ hα hχ ht hxp,
            norm_fullSysOp_eq_of_mem_posCone hε C hC σ hσ y hγ hα hχ ht hxn]
      _ = ‖x‖ := hnorm_dec
  · rw [fullSysOp_of_nonpos hε C hC σ hσ y γ α χ ht.le]
    exact ContinuousLinearMap.norm_id_le

/-- Contraction growth bound `(0, 1)` for `fullSysSemigroup` when `0 ≤ γ, α, χ` (`TH4.3`). -/
theorem fullSysSemigroup_hasGrowthBound {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ) :
    (fullSysSemigroup hε C hC σ hσ y γ α χ).HasGrowthBound 0 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one, ← fullSysOp_def] using
      norm_fullSysOp_le_one hε C hC σ hσ y hγ hα hχ t

/-- Boundedness of forward orbits `{fullSysOp ... t x₀ | t ≥ 0}` for `0 ≤ γ, α, χ` (`TH4.3`). -/
theorem isBounded_orbit_fullSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hχ : 0 ≤ χ) (x₀ : SystemSpace) :
    Bornology.IsBounded
      ((fun t : ℝ ↦ fullSysOp hε C hC σ hσ y γ α χ t x₀) '' Ici 0) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : SystemSpace)]
  refine ⟨‖x₀‖, fun _ ⟨t, _, h⟩ ↦ ?_⟩
  subst h; rw [Metric.mem_closedBall, dist_zero_right]
  exact ((fullSysOp hε C hC σ hσ y γ α χ t).le_opNorm x₀).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_fullSysOp_le_one hε C hC σ hσ y hγ hα hχ t) (norm_nonneg x₀)

/-! ### Section 5: Essential seminorm (`DE4.4`), `LE4.5`, and erratum disproof -/

/-- Essential seminorm `‖T‖_ess` (`DE4.4`, `Magal-article.tex:1299-1312`), defined canonically
as the operator Hausdorff measure of noncompactness `T.hausdorffNoncompactness`. -/
abbrev essentialSeminorm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : ℝ :=
  T.hausdorffNoncompactness

/-- Equivalence between `essentialSeminorm T` and the closed-ball covering infimum formula in
`DE4.4` (`Magal-article.tex:1300-1312`). -/
theorem essentialSeminorm_eq_paper_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    essentialSeminorm T =
      sInf {r : ℝ | 0 < r ∧
        ∃ s : Finset F, T '' Metric.closedBall (0 : E) 1 ⊆ ⋃ c ∈ s, Metric.closedBall c r} := by
  let Q : Set F := T '' Metric.closedBall (0 : E) 1
  have hQ_bdd : Bornology.IsBounded Q := T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hB_ne : {r : ℝ | 0 < r ∧ ∃ s : Finset F, Q ⊆ ⋃ c ∈ s, Metric.closedBall c r}.Nonempty := by
    obtain ⟨r, hr, S, hS_fin, hS_net⟩ := hQ_bdd.exists_hasFiniteEpsNet
    refine ⟨r, hr, hS_fin.toFinset, fun y hy ↦ ?_⟩
    obtain ⟨c, hcS, hdist⟩ := hS_net y hy
    exact Set.mem_iUnion₂.mpr ⟨c, hS_fin.mem_toFinset.mpr hcS, Metric.mem_closedBall.mpr hdist.le⟩
  dsimp only [essentialSeminorm]
  rw [ContinuousLinearMap.hausdorffNoncompactness_def]
  change Metric.hausdorffNoncompactness Q = _
  refine le_antisymm (le_csInf hB_ne fun r ⟨hr, s, hs⟩ ↦
    le_of_forall_pos_le_add fun δ hδ ↦ Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet
      (add_pos hr hδ) ⟨(s : Set F), s.finite_toSet, fun y hy ↦ ?_⟩)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · obtain ⟨c, hcs, hcy⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact ⟨c, hcs, (Metric.mem_closedBall.mp hcy).trans_lt (lt_add_of_pos_right r hδ)⟩
  · obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt
      hQ_bdd (lt_add_of_pos_right (Metric.hausdorffNoncompactness Q) hδ)
    refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩
      ⟨add_pos_of_nonneg_of_pos (Metric.hausdorffNoncompactness_nonneg Q) hδ,
        hS_fin.toFinset, fun y hy ↦ ?_⟩
    obtain ⟨c, hcS, hdist⟩ := hS_net y hy
    exact Set.mem_iUnion₂.mpr ⟨c, hS_fin.mem_toFinset.mpr hcS, Metric.mem_closedBall.mpr hdist.le⟩

/-- Compact difference `T_{𝒜_y + 𝒞_y}(t) - T_{𝒜_y}(t)` for `t ≥ 0`
(`Magal-article.tex:1314-1318`). -/
theorem isCompactOperator_fullSysOp_sub_diagSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    IsCompactOperator (fullSysOp hε C hC σ hσ y γ α χ t - diagSysOp hε C hC γ α χ t) := by
  rw [fullSysOp_def, diagSysOp_def]
  exact StronglyContinuousSemigroup.isCompactOperator_realOperator_sub_of_generator_eq_vadd
    (isCompactOperator_compactCouplingOp σ hσ y γ χ)
    (fullSysSemigroup_generator_vadd hε C hC σ hσ y γ α χ) ht

/-- Webb–Voigt essential growth bound invariance:
`(fullSysSemigroup ...).essentialGrowthBound = (diagSysSemigroup ...).essentialGrowthBound`. -/
theorem fullSysSemigroup_essentialGrowthBound_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    (fullSysSemigroup hε C hC σ hσ y γ α χ).essentialGrowthBound =
      (diagSysSemigroup hε C hC γ α χ).essentialGrowthBound :=
  StronglyContinuousSemigroup.essentialGrowthBound_eq_of_generator_eq_vadd
    (isCompactOperator_compactCouplingOp σ hσ y γ χ)
    (fullSysSemigroup_generator_vadd hε C hC σ hσ y γ α χ)

/-- Repaired Lemma 4.5 (`LE4.5`, `Magal-article.tex:1322-1327`):
`ω_ess(T_{𝒜_y + 𝒞_y}) ≤ -min(γ, α, χ)`, and strictly `< 0` when `0 < γ, α, χ`. -/
theorem le4_5 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ α χ : ℝ) :
    (fullSysSemigroup hε C hC σ hσ y γ α χ).essentialGrowthBound ≤
        ((-min γ (min α χ) : ℝ) : EReal) ∧
      (0 < γ → 0 < α → 0 < χ →
        (fullSysSemigroup hε C hC σ hσ y γ α χ).essentialGrowthBound < 0) := by
  have hle : (fullSysSemigroup hε C hC σ hσ y γ α χ).essentialGrowthBound ≤
      ((-min γ (min α χ) : ℝ) : EReal) := by
    rw [fullSysSemigroup_essentialGrowthBound_eq]
    exact diagSysSemigroup_essentialGrowthBound_le hε C hC γ α χ
  refine ⟨hle, fun hγ hα hχ ↦ hle.trans_lt ?_⟩
  simpa only [EReal.coe_zero] using
    EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (lt_min hγ (lt_min hα hχ)))

/-- For strictly positive rates `0 < γ, α, χ`, `essentialSeminorm (fullSysOp ... t) → 0`
as `t → +∞`. -/
theorem tendsto_essentialSeminorm_fullSysOp_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    Tendsto (fun t : ℝ ↦ essentialSeminorm (fullSysOp hε C hC σ hσ y γ α χ t)) atTop (𝓝 0) := by
  let δ : ℝ := min γ (min α χ) / 2
  have hδ : 0 < δ := half_pos (lt_min hγ (lt_min hα hχ))
  have hδ_lt : -min γ (min α χ) < -δ := by
    change -min γ (min α χ) < -(min γ (min α χ) / 2); linarith [lt_min hγ (lt_min hα hχ)]
  obtain ⟨M, hb⟩ := (fullSysSemigroup hε C hC σ hσ y γ α χ)
    |>.exists_hasEssentialGrowthBound_of_essentialGrowthBound_lt (ω := -δ)
      ((le4_5 hε C hC σ hσ y γ α χ).1.trans_lt (EReal.coe_lt_coe_iff.mpr hδ_lt))
  refine squeeze_zero' (g := fun t : ℝ ↦ M * Real.exp (-δ * t))
    (Eventually.of_forall fun t ↦ (fullSysOp hε C hC σ hσ y γ α χ t).hausdorffNoncompactness_nonneg)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hb.bound t ht) ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).congr
      fun t ↦ by rw [Function.comp_apply, id_eq, neg_mul]
  simpa only [mul_zero] using hexp.const_mul M

/-- Universal erratum disproof for `Magal-article.tex:1324`: for all positive parameters
`ε, σ, γ, α, χ > 0`, `C`, and `y`, the essential seminorm `‖T_{𝒜_y + 𝒞_y}(t)‖_ess → 0` as
`t → +∞`, so no limit `L ≤ -min(γ, α, χ) < 0` can exist. -/
theorem le4_5_literal_false_forall {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ essentialSeminorm (fullSysOp hε C hC σ hσ y γ α χ t))
      atTop (𝓝 L) ∧ L ≤ -min γ (min α χ) := by
  rintro ⟨L, hL_tend, _⟩
  have hL0 := tendsto_nhds_unique hL_tend
    (tendsto_essentialSeminorm_fullSysOp_zero hε C hC σ hσ y hγ hα hχ)
  linarith [lt_min hγ (lt_min hα hχ)]

/-- Zero velocity field `C = 0` satisfies Assumption 3.3 (`IsAdmissibleVelocity`). -/
theorem zero_isAdmissibleVelocity : IsAdmissibleVelocity (0 : R2 → R2) where
  uniformContinuous := uniformContinuous_const
  bounded := ⟨0, fun _ ↦ by simp⟩
  contDiff := contDiff_const
  partial_uniformContinuous i := by
    have hf : (fun x : R2 ↦ fderiv ℝ (0 : R2 → R2) x (EuclideanSpace.single i 1)) = fun _ ↦ 0 :=
      funext fun x ↦ by
        change fderiv ℝ (fun _ : R2 ↦ (0 : R2)) x _ = 0
        rw [(hasFDerivAt_const (0 : R2) x).fderiv]; rfl
    rw [hf]; exact uniformContinuous_const
  partial_bounded _ := ⟨0, fun _ ↦ by simp⟩

/-- Concrete domain-authentic erratum witness for `Magal-article.tex:1324`: with
`ε = 1, C = 0, σ = 1, y = 0, γ = 1, α = 1, χ = 1`, the literal limit claim fails. -/
theorem le4_5_literal_false :
    ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ essentialSeminorm
        (fullSysOp one_pos (0 : R2 → R2) zero_isAdmissibleVelocity 1 one_pos 0 1 1 1 t))
      atTop (𝓝 L) ∧ L ≤ -min (1 : ℝ) (min 1 1) :=
  le4_5_literal_false_forall one_pos (0 : R2 → R2) zero_isAdmissibleVelocity 1 one_pos 0
    one_pos one_pos one_pos

end Papers.arxiv_2309_17030

end
