module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.ConstantWidthPullback

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Equality Characterization of Cosinoidal Eigenfunctions for Constant-Width Domains

Proves that if a non-trivial cosinoidal trial function `cosTrial α β` belongs to a weighted
generalized eigenspace of the constant-width pullback operator on `Q = (0, 1)²`, then the domain
`D : ConstantWidthDomain` is necessarily a rectangle (`isRectangle_of_cosTrial_mem_genEigenspace`),
for Section 4 (`thm:constantWidth`) of `arXiv:2305.11799v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.isRectangle_of_cosTrial_mem_genEigenspace`: generalized eigenspace
  membership of a nonzero `cosTrial` forces `D.IsRectangle`.

## Source correspondence

Corresponds to the equality analysis of Theorem 4.2 (`main.tex:851-884`) in
`main.tex` (`arXiv:2305.11799v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

section ConstantWidthEquality

private theorem hasDerivAt_comp_clamp01 {ξ : ℝ → ℝ} (hξ : ContDiffOn ℝ 1 ξ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ξ (clamp01 t)) (derivWithin ξ (Icc 0 1) (clamp01 x)) x := by
  have h := ((hξ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  rw [clamp01_eq_self (Ioo_subset_Icc_self hx), derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
    fun t ht ↦ congrArg ξ (clamp01_eq_self (Ioo_subset_Icc_self ht)))

private def sepTrial {ξ η : ℝ → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ (Icc 0 1)) (hη : ContDiffOn ℝ 1 η (Icc 0 1)) :
    W1p volume unitSquareOpen 2 :=
  have hξc : Continuous fun x : ℝ ↦ ξ (clamp01 x) :=
    hξ.continuousOn.comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hηc : Continuous fun t : ℝ ↦ η (clamp01 t) :=
    hη.continuousOn.comp_continuous continuous_clamp01 clamp01_mem_Icc
  have hdξc : Continuous fun x : ℝ ↦ derivWithin ξ (Icc 0 1) (clamp01 x) :=
    (hξ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
      continuous_clamp01 clamp01_mem_Icc
  have hdηc : Continuous fun t : ℝ ↦ derivWithin η (Icc 0 1) (clamp01 t) :=
    (hη.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
      continuous_clamp01 clamp01_mem_Icc
  mkUnitSquareW1p
    (fun y ↦ ξ (clamp01 (y 0)) * η (clamp01 (y 1)))
    (fun y ↦ !₂[derivWithin ξ (Icc 0 1) (clamp01 (y 0)) * η (clamp01 (y 1)),
      ξ (clamp01 (y 0)) * derivWithin η (Icc 0 1) (clamp01 (y 1))])
    ((hξc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
      (hηc.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    (by
      have hvec : (fun y : E2 ↦ (!₂[derivWithin ξ (Icc 0 1) (clamp01 (y 0)) * η (clamp01 (y 1)),
          ξ (clamp01 (y 0)) * derivWithin η (Icc 0 1) (clamp01 (y 1))] : E2)) =
          fun y ↦ (derivWithin ξ (Icc 0 1) (clamp01 (y 0)) * η (clamp01 (y 1))) •
              EuclideanSpace.single 0 1 +
            (ξ (clamp01 (y 0)) * derivWithin η (Icc 0 1) (clamp01 (y 1))) •
              EuclideanSpace.single 1 1 := by
        ext y i; fin_cases i <;> simp
      rw [hvec]
      exact (((hdξc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
          (hηc.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).smul
            continuous_const).add
        (((hξc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
          (hdηc.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).smul continuous_const))
    (fun z hz ↦ by
      rw [squareOpen_def] at hz
      have hf0 := (hasDerivAt_comp_clamp01
        (x := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) hξ ⟨hz.1, hz.2.1⟩).comp_hasFDerivAt z
        (hasFDerivAt_coord0 z)
      have hf1 := (hasDerivAt_comp_clamp01
        (x := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) z) hη ⟨hz.2.2.1, hz.2.2.2⟩).comp_hasFDerivAt
        z (hasFDerivAt_coord1 z)
      refine (hf0.mul hf1).congr_fderiv ?_; ext v
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
        EuclideanSpace.proj, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
      ring)

private theorem value_sepTrial_ae {ξ η : ℝ → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ (Icc 0 1)) (hη : ContDiffOn ℝ 1 η (Icc 0 1)) :
    W1p.value (sepTrial hξ hη) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ ξ (y 0) * η (y 1) := by
  unfold sepTrial
  refine value_mkUnitSquareW1p_ae.trans ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y hy
  rw [squareOpen_def] at hy
  rw [clamp01_eq_self ⟨hy.1.le, hy.2.1.le⟩, clamp01_eq_self ⟨hy.2.2.1.le, hy.2.2.2.le⟩]

private theorem gradient_sepTrial_ae {ξ η : ℝ → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ (Icc 0 1)) (hη : ContDiffOn ℝ 1 η (Icc 0 1)) :
    W1p.gradient (sepTrial hξ hη) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[derivWithin ξ (Icc 0 1) (y 0) * η (y 1),
        ξ (y 0) * derivWithin η (Icc 0 1) (y 1)] := by
  unfold sepTrial
  refine gradient_mkUnitSquareW1p_ae.trans ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y hy
  rw [squareOpen_def] at hy
  rw [clamp01_eq_self ⟨hy.1.le, hy.2.1.le⟩, clamp01_eq_self ⟨hy.2.2.1.le, hy.2.2.2.le⟩]

private theorem integral_const_01' (c : ℝ) : (∫ _ in (0 : ℝ)..1, c) = c := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

private theorem integral_sin_two_pi' : ∫ s in (0 : ℝ)..1, Real.sin (2 * Real.pi * s) = 0 := by
  have hne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hne, integral_sin,
    mul_zero, mul_one, Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]

private theorem integral_sin_pi_mul_cos_two_pi :
    ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) =
      -2 / (3 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -Real.cos (3 * Real.pi * x) / (6 * Real.pi) +
        Real.cos (Real.pi * x) / (2 * Real.pi))
        (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s)) s := fun s _ ↦ by
    have h3 := (((Real.hasDerivAt_cos (3 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (3 * Real.pi))).neg).div_const (6 * Real.pi)
    have h1 := ((Real.hasDerivAt_cos (Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul Real.pi)).div_const (2 * Real.pi)
    refine (h3.add h1).congr_deriv ?_
    have hs := Real.sin_add (Real.pi * s) (2 * Real.pi * s)
    have hd := Real.sin_sub (2 * Real.pi * s) (Real.pi * s)
    rw [show Real.pi * s + 2 * Real.pi * s = 3 * Real.pi * s by ring] at hs
    rw [show 2 * Real.pi * s - Real.pi * s = Real.pi * s by ring] at hd
    field_simp [hpi]
    rw [show Real.pi * s * 2 = 2 * Real.pi * s by ring]
    linarith [mul_comm (Real.sin (2 * Real.pi * s)) (Real.cos (Real.pi * s))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.cos_zero, Real.cos_pi,
    show Real.cos (3 * Real.pi) = -1 by
      rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]]
  field_simp [hpi]; ring

private theorem integral_cos_pi_mul_cos_two_pi :
    ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * Real.cos (2 * Real.pi * s) = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin (3 * Real.pi * x) / (6 * Real.pi) +
        Real.sin (Real.pi * x) / (2 * Real.pi))
        (Real.cos (Real.pi * s) * Real.cos (2 * Real.pi * s)) s := fun s _ ↦ by
    have h3 := ((Real.hasDerivAt_sin (3 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (3 * Real.pi))).div_const (6 * Real.pi)
    have h1 := ((Real.hasDerivAt_sin (Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul Real.pi)).div_const (2 * Real.pi)
    refine (h3.add h1).congr_deriv ?_
    have hs := Real.cos_add (Real.pi * s) (2 * Real.pi * s)
    have hd := Real.cos_sub (2 * Real.pi * s) (Real.pi * s)
    rw [show Real.pi * s + 2 * Real.pi * s = 3 * Real.pi * s by ring] at hs
    rw [show 2 * Real.pi * s - Real.pi * s = Real.pi * s by ring] at hd
    field_simp [hpi]
    rw [show Real.pi * s * 2 = 2 * Real.pi * s by ring]
    linarith [mul_comm (Real.cos (2 * Real.pi * s)) (Real.cos (Real.pi * s)),
      mul_comm (Real.sin (2 * Real.pi * s)) (Real.sin (Real.pi * s))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  simp [show Real.sin (3 * Real.pi) = 0 by
    rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]]

private theorem integral_cos_pi_mul_sub_half :
    ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * (s - 1 / 2) = -2 / Real.pi ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) * Real.sin (Real.pi * x) / Real.pi +
        Real.cos (Real.pi * x) / Real.pi ^ 2)
        (Real.cos (Real.pi * s) * (s - 1 / 2)) s := fun s _ ↦ by
    have h1 := (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).mul
      ((Real.hasDerivAt_sin (Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul Real.pi))).div_const Real.pi
    have h2 := ((Real.hasDerivAt_cos (Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul Real.pi)).div_const (Real.pi ^ 2)
    refine (h1.add h2).congr_deriv ?_
    simp only [id_eq, Function.comp_apply]; field_simp [hpi]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  simp; field_simp [hpi]; ring

private theorem cosTrial_sepTrial_weak_eq (D : ConstantWidthDomain)
    (hA : IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)))
    (hf : IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)))
    {α β μ : ℝ}
    (heig : cosTrial α β ∈ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (cwPhi D) (cwPsi D)) (pullbackWeight (cwPhi D) (cwPsi D)) hA hf μ)
    {ξ η : ℝ → ℝ} (hξ : ContDiffOn ℝ 1 ξ (Icc 0 1)) (hη : ContDiffOn ℝ 1 η (Icc 0 1)) :
    let dg : ℝ → ℝ := fun s ↦ derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s)
    let dξ : ℝ → ℝ := derivWithin ξ (Icc 0 1)
    let dη : ℝ → ℝ := derivWithin η (Icc 0 1)
    (-(D.d / D.ℓ) * Real.pi * α * ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * dξ s) *
        (∫ t in (0 : ℝ)..1, η t) +
      (Real.pi * β * ∫ s in (0 : ℝ)..1, dg s * dξ s) *
        (∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * η t) +
      (Real.pi * α * ∫ s in (0 : ℝ)..1, dg s * Real.sin (Real.pi * s) * ξ s) *
        (∫ t in (0 : ℝ)..1, dη t) -
      ((D.ℓ / D.d) * Real.pi * β * ∫ s in (0 : ℝ)..1, (1 + dg s ^ 2) * ξ s) *
        (∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * dη t) =
      μ * (D.ℓ * D.d) *
        (α * (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * ξ s) * (∫ t in (0 : ℝ)..1, η t) +
         β * (∫ s in (0 : ℝ)..1, ξ s) * (∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * η t)) := by
  intro dg dξ dη
  have hweak := (mem_weightedGenEigenspace_iff unitSquareOpen
    (pullbackMatrix (cwPhi D) (cwPsi D)) (pullbackWeight (cwPhi D) (cwPsi D)) hA hf μ
    (cosTrial α β)).mp heig (sepTrial hξ hη)
  rw [weightedDirichletBilin_apply, weightedL2Bilin_apply] at hweak
  have hdg : ContinuousOn dg (Icc 0 1) := continuousOn_derivWithin_g_scaled D
  have hdξ : ContinuousOn dξ (Icc 0 1) :=
    hξ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hdη : ContinuousOn dη (Icc 0 1) :=
    hη.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hξc : ContinuousOn ξ (Icc 0 1) := hξ.continuousOn
  have hηc : ContinuousOn η (Icc 0 1) := hη.continuousOn
  have hlhs_ae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (cwPhi D) (cwPsi D) y *ᵥ
        (W1p.gradient (cosTrial α β) y).ofLp), W1p.gradient (sepTrial hξ hη) y⟫_ℝ) =ᵐ[
      volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ (((-(D.d / D.ℓ) * Real.pi * α) * ((Real.sin (Real.pi * y 0) * dξ (y 0)) * η (y 1)) +
        (Real.pi * β) * ((dg (y 0) * dξ (y 0)) * (Real.sin (Real.pi * y 1) * η (y 1)))) +
        (Real.pi * α) * ((dg (y 0) * Real.sin (Real.pi * y 0) * ξ (y 0)) * dη (y 1))) +
        (-((D.ℓ / D.d) * Real.pi * β)) *
          (((1 + dg (y 0) ^ 2) * ξ (y 0)) * (Real.sin (Real.pi * y 1) * dη (y 1))) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
      gradient_cosTrial_ae α β, gradient_sepTrial_ae hξ hη] with y hy hg1 hg2
    have hy0 : y 0 ∈ Ioo (0 : ℝ) 1 := by rw [squareOpen_def] at hy; exact ⟨hy.1, hy.2.1⟩
    change ⟪WithLp.toLp 2 (pullbackMatrix (cwPhi D) (cwPsi D) y *ᵥ
        (W1p.gradient (cosTrial α β) y).ofLp), W1p.gradient (sepTrial hξ hη) y⟫_ℝ = _
    rw [cwPullbackMatrix_eq D hy, hg1, hg2]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      dg, dξ, dη, derivWithin_g_eq_deriv_of_mem_Ioo D hy0]
    ring
  have hrhs_ae : (fun y : E2 ↦ (pullbackWeight (cwPhi D) (cwPsi D) y)⁻¹ *
        (W1p.value (cosTrial α β) y * W1p.value (sepTrial hξ hη) y)) =ᵐ[
      volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ (D.ℓ * D.d * α) * ((Real.cos (Real.pi * y 0) * ξ (y 0)) * η (y 1)) +
        (D.ℓ * D.d * β) * (ξ (y 0) * (Real.cos (Real.pi * y 1) * η (y 1))) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
      value_cosTrial_ae α β, value_sepTrial_ae hξ hη] with y hy hv1 hv2
    rw [cwPullbackWeight_eq D hy, inv_inv, hv1, hv2]; ring
  have hf1 : ContinuousOn (fun s ↦ Real.sin (Real.pi * s) * dξ s) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun s ↦ Real.sin (Real.pi * s)) (Icc 0 1)).mul hdξ
  have hf2 : ContinuousOn (fun s ↦ dg s * dξ s) (Icc 0 1) := hdg.mul hdξ
  have hf3 : ContinuousOn (fun s ↦ dg s * Real.sin (Real.pi * s) * ξ s) (Icc 0 1) :=
    (hdg.mul (by fun_prop)).mul hξc
  have hf4 : ContinuousOn (fun s ↦ (1 + dg s ^ 2) * ξ s) (Icc 0 1) :=
    (continuousOn_const.add (hdg.pow 2)).mul hξc
  have hg2 : ContinuousOn (fun t ↦ Real.sin (Real.pi * t) * η t) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t ↦ Real.sin (Real.pi * t)) (Icc 0 1)).mul hηc
  have hg4 : ContinuousOn (fun t ↦ Real.sin (Real.pi * t) * dη t) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t ↦ Real.sin (Real.pi * t)) (Icc 0 1)).mul hdη
  have hr1 : ContinuousOn (fun s ↦ Real.cos (Real.pi * s) * ξ s) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun s ↦ Real.cos (Real.pi * s)) (Icc 0 1)).mul hξc
  have hr2 : ContinuousOn (fun t ↦ Real.cos (Real.pi * t) * η t) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t ↦ Real.cos (Real.pi * t)) (Icc 0 1)).mul hηc
  have hi_sum123 : IntegrableOn (fun y : E2 ↦
      ((-(D.d / D.ℓ) * Real.pi * α) * ((Real.sin (Real.pi * y 0) * dξ (y 0)) * η (y 1)) +
        (Real.pi * β) * ((dg (y 0) * dξ (y 0)) * (Real.sin (Real.pi * y 1) * η (y 1)))) +
        (Real.pi * α) * ((dg (y 0) * Real.sin (Real.pi * y 0) * ξ (y 0)) * dη (y 1)))
      (unitSquareOpen : Set E2) :=
    (((integrableOn_unitSquareOpen_prod hf1 hηc).const_mul _).add
      ((integrableOn_unitSquareOpen_prod hf2 hg2).const_mul _)).add
      ((integrableOn_unitSquareOpen_prod hf3 hdη).const_mul _)
  have hi4 : IntegrableOn (fun y : E2 ↦
      (-((D.ℓ / D.d) * Real.pi * β)) *
        (((1 + dg (y 0) ^ 2) * ξ (y 0)) * (Real.sin (Real.pi * y 1) * dη (y 1))))
      (unitSquareOpen : Set E2) :=
    (integrableOn_unitSquareOpen_prod hf4 hg4).const_mul _
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae,
    integral_add hi_sum123 hi4, integral_unitSquareOpen_comb3 hf1 hηc hf2 hg2 hf3 hdη,
    integral_const_mul, integral_unitSquareOpen_prod hf4 hg4,
    integral_unitSquareOpen_comb2 hr1 hηc hξc hr2] at hweak
  linarith

private theorem eq_zero_on_Ioo_of_integral_mul_eq_zero {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1))
    (horth : ∀ ξ : ℝ → ℝ, ContDiffOn ℝ 1 ξ (Icc 0 1) → ∫ s in (0 : ℝ)..1, h s * ξ s = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) : h s₀ = 0 := by
  by_contra hne
  suffices hpos_case : ∀ h₁ : ℝ → ℝ, ContinuousOn h₁ (Icc 0 1) →
      (∀ ξ : ℝ → ℝ, ContDiffOn ℝ 1 ξ (Icc 0 1) → ∫ s in (0 : ℝ)..1, h₁ s * ξ s = 0) →
      0 < h₁ s₀ → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpos_case (-h) hh.neg (fun ξ hξ ↦ by
        simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, horth ξ hξ, neg_zero])
        (neg_pos.mpr hlt)
    · exact hpos_case h hh horth hgt
  intro h₁ hh₁ horth₁ hh₁_pos
  obtain ⟨δ₀, _, hδ₀⟩ := Metric.continuousAt_iff.mp
    (hh₁.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)) (h₁ s₀ / 2) (by linarith)
  let δ : ℝ := min (δ₀ / 2) (min s₀ (1 - s₀))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
  let ξ : ℝ → ℝ := fun s ↦ if |s - s₀| < δ then (δ ^ 2 - (s - s₀) ^ 2) ^ 2 else 0
  let ξ' : ℝ → ℝ := fun s ↦ if |s - s₀| < δ then -4 * (s - s₀) * (δ ^ 2 - (s - s₀) ^ 2) else 0
  have hopen_lt : IsOpen {x : ℝ | |x - s₀| < δ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hopen_gt : IsOpen {x : ℝ | δ < |x - s₀|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have hderiv_ξ : ∀ s : ℝ, HasDerivAt ξ (ξ' s) s := by
    intro s; rcases lt_trichotomy |s - s₀| δ with hlt | heq | hgt
    · have hev : ξ =ᶠ[𝓝 s] fun x ↦ (δ ^ 2 - (x - s₀) ^ 2) ^ 2 :=
        Filter.eventuallyEq_of_mem (hopen_lt.mem_nhds hlt) fun x hx ↦
          ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn)
      have hd : HasDerivAt (fun x : ℝ ↦ (δ ^ 2 - (x - s₀) ^ 2) ^ 2)
          (-4 * (s - s₀) * (δ ^ 2 - (s - s₀) ^ 2)) s :=
        (((((hasDerivAt_id s).sub_const s₀).pow 2).const_sub (δ ^ 2)).pow 2).congr_deriv
          (by simp only [Pi.pow_apply, id_eq]; ring)
      rw [show ξ' s = -4 * (s - s₀) * (δ ^ 2 - (s - s₀) ^ 2) from
        ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]
      exact hd.congr_of_eventuallyEq hev
    · rw [show ξ' s = 0 from ite_eq_right_iff.mpr (fun hp ↦ absurd heq hp.ne)]
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (div_pos hc (by linarith [sq_nonneg δ] : 0 < 4 * δ ^ 2 + 1))] with t ht
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      simp only [sub_zero, Real.norm_eq_abs, smul_zero, ξ,
        ite_eq_right_iff.mpr (fun hp : |s - s₀| < δ ↦ absurd heq hp.ne)]
      split_ifs with htin
      · rw [abs_pow]
        have hdiff1 : δ - |s + t - s₀| ≤ |t| := by
          rw [← heq]; calc |s - s₀| - |s + t - s₀| ≤ |(s - s₀) - (s + t - s₀)| :=
              abs_sub_abs_le_abs_sub _ _
            _ = |t| := by rw [show (s - s₀) - (s + t - s₀) = -t by ring, abs_neg]
        have hfac : |δ ^ 2 - (s + t - s₀) ^ 2| ≤ 2 * δ * |t| := by
          have heq_sq : δ ^ 2 - (s + t - s₀) ^ 2 =
              (δ - |s + t - s₀|) * (δ + |s + t - s₀|) := by rw [← sq_abs (s + t - s₀)]; ring
          rw [heq_sq, abs_mul, abs_of_nonneg (sub_nonneg.mpr htin.le),
            abs_of_nonneg (by positivity : 0 ≤ δ + |s + t - s₀|)]
          exact (mul_le_mul hdiff1 (by linarith [htin]) (by positivity) (abs_nonneg _)).trans_eq
            (mul_comm _ _)
        calc |δ ^ 2 - (s + t - s₀) ^ 2| ^ 2 ≤ (2 * δ * |t|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hfac 2
          _ = (4 * δ ^ 2 * |t|) * |t| := by ring
          _ ≤ (4 * δ ^ 2 * (c / (4 * δ ^ 2 + 1))) * |t| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le (by positivity))
                (abs_nonneg _)
          _ ≤ c * |t| := mul_le_mul_of_nonneg_right
              (by rw [div_eq_mul_inv, ← mul_assoc, mul_comm (4 * δ ^ 2) c, mul_assoc]
                  exact mul_le_of_le_one_right hc.le
                    (mul_inv_le_one_of_le₀ (by linarith)
                      (by linarith [sq_nonneg δ] : (0 : ℝ) ≤ 4 * δ ^ 2 + 1))) (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)
    · have hev : ξ =ᶠ[𝓝 s] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hopen_gt.mem_nhds hgt) fun x hx ↦
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr hx.le))
      rw [show ξ' s = 0 from ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr hgt.le))]
      exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
  have hcont_ξ' : Continuous ξ' := by
    rw [continuous_iff_continuousAt]; intro s
    rcases lt_trichotomy |s - s₀| δ with hlt | heq | hgt
    · have hev : ξ' =ᶠ[𝓝 s] fun x ↦ -4 * (x - s₀) * (δ ^ 2 - (x - s₀) ^ 2) :=
        Filter.eventuallyEq_of_mem (hopen_lt.mem_nhds hlt) fun x hx ↦
          ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn)
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        -4 * (x - s₀) * (δ ^ 2 - (x - s₀) ^ 2)).continuousAt).congr hev.symm
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / (8 * δ ^ 2 + 1), div_pos hε (by linarith [sq_nonneg δ]), fun x hx ↦ ?_⟩
      rw [Real.dist_eq] at hx ⊢
      simp only [ξ', ite_eq_right_iff.mpr (fun hp : |s - s₀| < δ ↦ absurd heq hp.ne), sub_zero]
      split_ifs with hxin
      · rw [abs_mul, abs_mul]
        have hdiff1 : δ - |x - s₀| ≤ |x - s| := by
          rw [← heq]; calc |s - s₀| - |x - s₀| ≤ |(s - s₀) - (x - s₀)| :=
              abs_sub_abs_le_abs_sub _ _
            _ = |x - s| := by rw [show (s - s₀) - (x - s₀) = -(x - s) by ring, abs_neg]
        have hfac : |δ ^ 2 - (x - s₀) ^ 2| ≤ 2 * δ * |x - s| := by
          have heq_sq : δ ^ 2 - (x - s₀) ^ 2 = (δ - |x - s₀|) * (δ + |x - s₀|) := by
            rw [← sq_abs (x - s₀)]; ring
          rw [heq_sq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxin.le),
            abs_of_nonneg (by positivity : 0 ≤ δ + |x - s₀|)]
          exact (mul_le_mul hdiff1 (by linarith [hxin]) (by positivity) (abs_nonneg _)).trans_eq
            (mul_comm _ _)
        calc |-4| * |x - s₀| * |δ ^ 2 - (x - s₀) ^ 2|
            ≤ (4 * δ) * (2 * δ * |x - s|) := mul_le_mul
              (by rw [show (-4 : ℝ) = -(4 : ℝ) by ring, abs_neg, abs_of_pos (by norm_num)]
                  nlinarith) hfac (abs_nonneg _) (by positivity)
          _ = (8 * δ ^ 2) * |x - s| := by ring
          _ < (8 * δ ^ 2 + 1) * (ε / (8 * δ ^ 2 + 1)) := by
              nlinarith [abs_nonneg (x - s),
                show 0 < ε / (8 * δ ^ 2 + 1) from div_pos hε (by linarith [sq_nonneg δ])]
          _ = ε := mul_div_cancel₀ _ (by linarith [sq_nonneg δ])
      · rw [abs_zero]; exact hε
    · have hev : ξ' =ᶠ[𝓝 s] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hopen_gt.mem_nhds hgt) fun x hx ↦
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr hx.le))
      exact continuousAt_const.congr hev.symm
  have hξ_cd : ContDiffOn ℝ 1 ξ (Icc 0 1) :=
    (contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hderiv_ξ s).differentiableAt,
      by convert hcont_ξ' using 1; ext s; exact (hderiv_ξ s).deriv⟩).contDiffOn
  have hh₁_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ h₁ s * ξ s := by
    intro s _; dsimp only [ξ]; split_ifs with hsin
    · have hlt : dist s s₀ < δ₀ := by
        rw [Real.dist_eq]; exact hsin.trans_le ((min_le_left _ _).trans (by linarith))
      have := hδ₀ hlt; rw [Real.dist_eq, abs_lt] at this
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · rw [mul_zero]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, h₁ s * ξ s := by
    refine intervalIntegral.integral_pos zero_lt_one (hh₁.mul hξ_cd.continuousOn) hh₁_nn
      ⟨s₀, Ioo_subset_Icc_self hs₀, ?_⟩
    have hξs₀ : ξ s₀ = δ ^ 4 := by
      dsimp only [ξ]; rw [sub_self, abs_zero, ite_eq_left_iff.mpr (fun hn ↦ absurd hδ_pos hn)]; ring
    rw [hξs₀]; exact mul_pos hh₁_pos (pow_pos hδ_pos 4)
  linarith [horth₁ ξ hξ_cd]

private theorem isRectangle_of_derivWithin_eq_zero (D : ConstantWidthDomain)
    (h0 : ∀ s ∈ Ioo (0 : ℝ) 1, derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s) = 0) :
    D.IsRectangle := by
  rw [ConstantWidthDomain.isRectangle_iff]
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D.g (deriv D.g) hxpos
      (D.g_contDiff.continuousOn.mono (Icc_subset_Icc_right hx.2))
      (fun z hz ↦ ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds hz.1 (hz.2.trans_le hx.2))).hasDerivAt)
    have hc_oo : c ∈ Ioo 0 D.ℓ := ⟨hc.1, hc.2.trans_le hx.2⟩
    have hder_c : deriv D.g c = 0 := by
      have heq := h0 (c / D.ℓ) ⟨div_pos hc_oo.1 D.ℓ_pos, (div_lt_one D.ℓ_pos).mpr hc_oo.2⟩
      rwa [mul_div_cancel₀ _ D.ℓ_pos.ne',
        derivWithin_of_mem_nhds (Icc_mem_nhds hc_oo.1 hc_oo.2)] at heq
    rw [hder_c, sub_zero] at hslope; symm at hslope; rw [div_eq_zero_iff] at hslope
    exact sub_eq_zero.mp (hslope.resolve_right hxpos.ne')

/-- If a non-trivial `cosTrial α β` lies in `weightedGenEigenspace` for the pullback operator of
`D`, then `D` is a rectangle. -/
theorem isRectangle_of_cosTrial_mem_genEigenspace (D : ConstantWidthDomain)
    (hA : IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)))
    (hf : IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)))
    {α β μ : ℝ} (hne : α ^ 2 + β ^ 2 ≠ 0)
    (heig : cosTrial α β ∈ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (cwPhi D) (cwPsi D)) (pullbackWeight (cwPhi D) (cwPsi D)) hA hf μ) :
    D.IsRectangle := by
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let dg : ℝ → ℝ := fun s ↦ derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s)
  have hdg_cont : ContinuousOn dg (Icc 0 1) := continuousOn_derivWithin_g_scaled D
  by_cases hα0 : α = 0
  · have hβ_ne : β ≠ 0 := fun hβ0 ↦ hne (by simp [hα0, hβ0])
    let η₂ : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
    have hη₂_cd : ContDiffOn ℝ 1 η₂ (Icc 0 1) := by fun_prop
    have hdη₂_ae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
        derivWithin η₂ (Icc 0 1) t = -2 * Real.pi * Real.sin (2 * Real.pi * t) := by
      rw [uIoc_of_le zero_le_one]; filter_upwards [volume.ae_ne 1] with t ht1 ht
      have hfull : HasDerivAt η₂ (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t :=
        ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 ht1)), hfull.deriv]
    have hi_dη₂ : ∫ t in (0 : ℝ)..1, derivWithin η₂ (Icc 0 1) t = 0 := by
      rw [intervalIntegral.integral_congr_ae hdη₂_ae, intervalIntegral.integral_const_mul,
        integral_sin_two_pi', mul_zero]
    have hi_sindη₂ :
        ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * derivWithin η₂ (Icc 0 1) t = 0 := by
      rw [intervalIntegral.integral_congr_ae
          (by filter_upwards [hdη₂_ae] with t ht1 ht; rw [ht1 ht]),
        show (fun t ↦ Real.sin (Real.pi * t) * (-2 * Real.pi * Real.sin (2 * Real.pi * t))) =
          fun t ↦ (-2 * Real.pi) * (Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * t)) by
          ext; ring,
        intervalIntegral.integral_const_mul, integral_sin_pi_mul_sin_two_pi, mul_zero]
    let ξ₀ : ℝ → ℝ := fun s ↦ D.g (D.ℓ * s)
    have hξ₀_cd : ContDiffOn ℝ 1 ξ₀ (Icc 0 1) :=
      D.g_contDiff.comp (contDiffOn_const.mul contDiffOn_id) fun s hs ↦
        ⟨mul_nonneg D.ℓ_pos.le hs.1, by nlinarith [D.ℓ_pos, hs.2]⟩
    have hw := cosTrial_sepTrial_weak_eq D hA hf heig hξ₀_cd hη₂_cd
    dsimp only at hw
    rw [hα0, integral_cos_two_pi, integral_sin_pi_mul_cos_two_pi, hi_dη₂, hi_sindη₂,
      integral_cos_pi_mul_cos_two_pi] at hw
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hw
    have hae_dξ₀ : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
        dg s * derivWithin ξ₀ (Icc 0 1) s = D.ℓ * dg s ^ 2 := by
      rw [uIoc_of_le zero_le_one]; filter_upwards [volume.ae_ne 1] with s hs1 hs
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      have hd_g := ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds (mul_pos D.ℓ_pos hs_oo.1) (by nlinarith [D.ℓ_pos, hs_oo.2]))).hasDerivAt
      have hd_ξ₀ : HasDerivAt ξ₀ (deriv D.g (D.ℓ * s) * D.ℓ) s := by
        simpa [Function.comp_def, ξ₀] using hd_g.comp s ((hasDerivAt_id s).const_mul D.ℓ)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2), hd_ξ₀.deriv]
      dsimp only [dg]; rw [derivWithin_g_eq_deriv_of_mem_Ioo D hs_oo]; ring
    rw [intervalIntegral.integral_congr_ae hae_dξ₀, intervalIntegral.integral_const_mul] at hw
    have hint_sq0 : ∫ s in (0 : ℝ)..1, dg s ^ 2 = 0 := by
      refine (mul_eq_zero.mp (by linarith :
        Real.pi * β * D.ℓ * (-2 / (3 * Real.pi)) *
          (∫ s in (0 : ℝ)..1, dg s ^ 2) = 0)).resolve_left ?_
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hβ_ne) hℓ) ?_
      field_simp [hpi]; norm_num
    refine isRectangle_of_derivWithin_eq_zero D fun s hs ↦ ?_
    by_contra hdg_ne
    have hpos := intervalIntegral.integral_pos zero_lt_one (hdg_cont.mul hdg_cont)
      (fun _ _ ↦ mul_self_nonneg _) ⟨s, Ioo_subset_Icc_self hs, mul_self_pos.mpr hdg_ne⟩
    simp_rw [← sq, Pi.pow_apply] at hpos; linarith
  · let η₁ : ℝ → ℝ := fun t ↦ (t - 1 / 2) + (4 / Real.pi ^ 2) * Real.cos (Real.pi * t)
    have hη₁_cd : ContDiffOn ℝ 1 η₁ (Icc 0 1) := by fun_prop
    have hdη₁_ae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
        derivWithin η₁ (Icc 0 1) t = 1 - (4 / Real.pi) * Real.sin (Real.pi * t) := by
      rw [uIoc_of_le zero_le_one]; filter_upwards [volume.ae_ne 1] with t ht1 ht
      have hfull : HasDerivAt η₁ (1 - (4 / Real.pi) * Real.sin (Real.pi * t)) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        have h2 := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul Real.pi)).const_mul (4 / Real.pi ^ 2)
        refine (h1.add h2).congr_deriv ?_; field_simp [hpi]; ring
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 ht1)), hfull.deriv]
    have hi_η₁ : ∫ t in (0 : ℝ)..1, η₁ t = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2 / 2 +
            (4 / Real.pi ^ 3) * Real.sin (Real.pi * x)) (η₁ t) t := fun t _ ↦ by
        have hbase : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t :=
          (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        have h1 := (hbase.pow 2).div_const (2 : ℝ)
        have h2 := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul Real.pi)).const_mul (4 / Real.pi ^ 3)
        refine (h1.add h2).congr_deriv ?_; dsimp only [η₁]; simp only [Nat.add_one_sub_one, pow_one]
        field_simp [hpi]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hη₁_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)]
      simp only [mul_one, Real.sin_pi, mul_zero, Real.sin_zero]; norm_num
    have hi_sinη₁ : ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * η₁ t = 0 := by
      have hrew : (fun t : ℝ ↦ Real.sin (Real.pi * t) * η₁ t) =
          fun t ↦ (t - 1 / 2) * Real.sin (Real.pi * t) +
            (4 / Real.pi ^ 2) * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) := by
        ext t; dsimp only [η₁]; ring
      rw [hrew, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        integral_sub_half_mul_sin_pi,
        intervalIntegral.integral_const_mul, integral_sin_pi_mul_cos_pi, mul_zero, add_zero]
    have hi_dη₁ : ∫ t in (0 : ℝ)..1, derivWithin η₁ (Icc 0 1) t = 1 - 8 / Real.pi ^ 2 := by
      rw [intervalIntegral.integral_congr_ae hdη₁_ae,
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        integral_const_01', intervalIntegral.integral_const_mul, integral_sin_pi]
      field_simp [hpi]; ring
    have hi_sindη₁ :
        ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * derivWithin η₁ (Icc 0 1) t = 0 := by
      rw [intervalIntegral.integral_congr_ae
          (by filter_upwards [hdη₁_ae] with t ht1 ht; rw [ht1 ht]),
        show (fun t ↦ Real.sin (Real.pi * t) * (1 - (4 / Real.pi) * Real.sin (Real.pi * t))) =
          fun t ↦ Real.sin (Real.pi * t) - (4 / Real.pi) * Real.sin (Real.pi * t) ^ 2 by
          ext; ring,
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        integral_sin_pi,
        intervalIntegral.integral_const_mul, integral_sin_pi_sq]
      field_simp [hpi]; ring
    have hi_cosη₁ : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * η₁ t = 0 := by
      have hrew : (fun t : ℝ ↦ Real.cos (Real.pi * t) * η₁ t) =
          fun t ↦ Real.cos (Real.pi * t) * (t - 1 / 2) +
            (4 / Real.pi ^ 2) * Real.cos (Real.pi * t) ^ 2 := by
        ext t; dsimp only [η₁]; ring
      rw [hrew, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        integral_cos_pi_mul_sub_half,
        intervalIntegral.integral_const_mul, integral_cos_pi_sq]
      field_simp [hpi]; ring
    have horth : ∀ ξ : ℝ → ℝ, ContDiffOn ℝ 1 ξ (Icc 0 1) →
        ∫ s in (0 : ℝ)..1, (dg s * Real.sin (Real.pi * s)) * ξ s = 0 := by
      intro ξ hξ; have hw := cosTrial_sepTrial_weak_eq D hA hf heig hξ hη₁_cd
      dsimp only at hw; rw [hi_η₁, hi_sinη₁, hi_dη₁, hi_sindη₁, hi_cosη₁] at hw
      simp only [mul_zero, add_zero, zero_add, sub_zero] at hw
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h18_ne : 1 - 8 / Real.pi ^ 2 ≠ 0 := by
        rw [ne_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hpi)]; nlinarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right h18_ne)).resolve_left
        (mul_ne_zero hpi hα0)
    refine isRectangle_of_derivWithin_eq_zero D fun s hs ↦ ?_
    have hprod0 := eq_zero_on_Ioo_of_integral_mul_eq_zero (hdg_cont.mul (by fun_prop)) horth hs
    have hsin_pos : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
    exact (mul_eq_zero.mp hprod0).resolve_right hsin_pos.ne'

end ConstantWidthEquality

end Papers.arxiv_2305_11799
