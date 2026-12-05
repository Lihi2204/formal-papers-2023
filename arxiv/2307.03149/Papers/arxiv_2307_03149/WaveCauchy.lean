module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03149.FieldDefs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Distributional (1+1) Wave Cauchy Problem: Existence and Global Uniqueness

Formalizes the weak distributional initial-value problem on `[0, ∞) × ℝ` for the
`(1+1)`-dimensional wave operator `□ = ∂₀² - ∂₁²` (`waveOp11`), together with existence for
the decomposed scalar fields (`freeWave`, `statWave`, `sourceWave`, `jointField`)
and global uniqueness for continuous weak solutions in Sections 3.1 and 3.2 of Frolov, Leigh, and
Tahvildar-Zadeh, *Joint evolution of a Lorentz-covariant massless scalar field and its
point-charge source in one space dimension* (arXiv:2307.03149):

1. **Distributional `(1+1)` wave Cauchy problem predicates and linearity**:
   `IsWeakWaveCauchySolution`, `isWeakWaveCauchySolution_iff`,
   `setIntegral_waveOp11_eq_iterated`, `IsHomogeneousWaveCauchySolution`,
   `isHomogeneousWaveCauchySolution_iff`, `IsPointSourceWaveCauchySolution`,
   `isPointSourceWaveCauchySolution_iff`, `IsWeakWaveCauchySolution.add`,
   `IsWeakWaveCauchySolution.sub`, `IsWeakWaveCauchySolution.const_mul`,
   `IsHomogeneousWaveCauchySolution.add`, `IsHomogeneousWaveCauchySolution.sub`.
2. **Existence for `freeWave`, `statWave`, `sourceWave`, and `jointField`**:
   `half_add_sub_isHomogeneousWaveCauchySolution`,
   `statWave_isHomogeneousWaveCauchySolution`,
   `freeWave_isHomogeneousWaveCauchySolution`,
   `sourceWave_isPointSourceWaveCauchySolution`,
   `jointField_isPointSourceWaveCauchySolution`.
3. **Backward Duhamel solvability, global uniqueness, and non-vacuity witness**:
   `exists_contDiff_hasCompactSupport_waveOp11_eqOn`,
   `eqOn_of_isWeakWaveCauchySolution`,
   `eqOn_of_isPointSourceWaveCauchySolution`,
   `boosted_jointField_waveCauchy_witness`.

## Main declarations

* `IsWeakWaveCauchySolution`, `isWeakWaveCauchySolution_iff`,
  `setIntegral_waveOp11_eq_iterated`.
* `IsHomogeneousWaveCauchySolution`, `isHomogeneousWaveCauchySolution_iff`,
  `IsPointSourceWaveCauchySolution`, `isPointSourceWaveCauchySolution_iff`.
* `IsWeakWaveCauchySolution.add`, `IsWeakWaveCauchySolution.sub`,
  `IsWeakWaveCauchySolution.const_mul`, `IsHomogeneousWaveCauchySolution.add`,
  `IsHomogeneousWaveCauchySolution.sub`.
* `half_add_sub_isHomogeneousWaveCauchySolution`,
  `statWave_isHomogeneousWaveCauchySolution`,
  `freeWave_isHomogeneousWaveCauchySolution`,
  `sourceWave_isPointSourceWaveCauchySolution`,
  `jointField_isPointSourceWaveCauchySolution`.
* `exists_contDiff_hasCompactSupport_waveOp11_eqOn`,
  `eqOn_of_isWeakWaveCauchySolution`,
  `eqOn_of_isPointSourceWaveCauchySolution`,
  `boosted_jointField_waveCauchy_witness`.

## Source correspondence

* `FLTZ_joint_evol_final.tex`:
  * Section 3.1.
  * Section 3.2 (`\label{Duhamel}`, Porism following `\label{Global Int}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal

/-! ### 1. Distributional `(1+1)` Wave Cauchy Problem Predicates and Linearity -/

section WeakCauchyPredicates

/-- Weak distributional solution on `[0, ∞) × ℝ` of the `(1+1)`-dimensional wave Cauchy problem
`□ U = S` with initial displacement `U(0, y) = U₀(y)` and initial velocity `∂₀ U(0, y) = U₁(y)`,
formulated against all smooth compactly supported test functions `φ : ℝ × ℝ → ℝ` with explicit
Bochner-integrability guards. -/
def IsWeakWaveCauchySolution (U : ℝ × ℝ → ℝ) (U₀ U₁ : ℝ → ℝ)
    (S : (ℝ × ℝ → ℝ) → ℝ) : Prop :=
  (∀ y : ℝ, U (0, y) = U₀ y) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      MeasureTheory.IntegrableOn (fun x : ℝ × ℝ ↦ U x * waveOp11 φ x)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun y : ℝ ↦ U₀ y * partialTime φ (0, y))
          MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun y : ℝ ↦ U₁ y * φ (0, y)) MeasureTheory.volume ∧
        (∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U x * waveOp11 φ x) +
          (∫ y : ℝ, U₀ y * partialTime φ (0, y)) -
          (∫ y : ℝ, U₁ y * φ (0, y)) = S φ

/-- Definitional unfolding of `IsWeakWaveCauchySolution`. -/
theorem isWeakWaveCauchySolution_iff (U : ℝ × ℝ → ℝ) (U₀ U₁ : ℝ → ℝ)
    (S : (ℝ × ℝ → ℝ) → ℝ) :
    IsWeakWaveCauchySolution U U₀ U₁ S ↔
      (∀ y : ℝ, U (0, y) = U₀ y) ∧
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          MeasureTheory.IntegrableOn (fun x : ℝ × ℝ ↦ U x * waveOp11 φ x)
              (Set.Ioi (0 : ℝ) ×ˢ Set.univ) MeasureTheory.volume ∧
            MeasureTheory.Integrable (fun y : ℝ ↦ U₀ y * partialTime φ (0, y))
              MeasureTheory.volume ∧
            MeasureTheory.Integrable (fun y : ℝ ↦ U₁ y * φ (0, y)) MeasureTheory.volume ∧
            (∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U x * waveOp11 φ x) +
              (∫ y : ℝ, U₀ y * partialTime φ (0, y)) -
              (∫ y : ℝ, U₁ y * φ (0, y)) = S φ :=
  Iff.rfl

/-- Under Bochner integrability on `(0, ∞) × ℝ`, the spacetime pairing integral
`∫ x in (0, ∞) × ℝ, U x * □ φ x` equals the iterated integral
`∫ t in (0, ∞), ∫ y : ℝ, U (t, y) * □ φ (t, y)`. -/
theorem setIntegral_waveOp11_eq_iterated {U φ : ℝ × ℝ → ℝ}
    (hint : MeasureTheory.IntegrableOn (fun x : ℝ × ℝ ↦ U x * waveOp11 φ x)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) MeasureTheory.volume) :
    (∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U x * waveOp11 φ x) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ y : ℝ, U (t, y) * waveOp11 φ (t, y) := by
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  simp only [Measure.restrict_univ]

/-- Weak distributional solution of the homogeneous `(1+1)`-dimensional wave Cauchy problem
`□ U = 0` on `[0, ∞) × ℝ` with initial data `(U₀, U₁)`. -/
def IsHomogeneousWaveCauchySolution (U : ℝ × ℝ → ℝ) (U₀ U₁ : ℝ → ℝ) : Prop :=
  IsWeakWaveCauchySolution U U₀ U₁ 0

/-- Definitional unfolding of `IsHomogeneousWaveCauchySolution`. -/
theorem isHomogeneousWaveCauchySolution_iff (U : ℝ × ℝ → ℝ) (U₀ U₁ : ℝ → ℝ) :
    IsHomogeneousWaveCauchySolution U U₀ U₁ ↔ IsWeakWaveCauchySolution U U₀ U₁ 0 :=
  Iff.rfl

/-- Weak distributional solution on `[0, ∞) × ℝ` of the `(1+1)`-dimensional wave Cauchy problem
`□ U(x) = a ∫ δ^{(2)}(x - z(τ)) dτ` sourced by a point charge `a` along a worldline `z` with
initial data `(U₀, U₁)` and explicit worldline pairing integrability. -/
def IsPointSourceWaveCauchySolution (a : ℝ) (z : ℝ → ℝ × ℝ) (U : ℝ × ℝ → ℝ)
    (U₀ U₁ : ℝ → ℝ) : Prop :=
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      MeasureTheory.IntegrableOn (fun τ : ℝ ↦ φ (z τ)) (Set.Ioi (0 : ℝ))
        MeasureTheory.volume) ∧
    IsWeakWaveCauchySolution U U₀ U₁ (fun φ ↦ a * ∫ τ in Set.Ioi (0 : ℝ), φ (z τ))

/-- Definitional unfolding of `IsPointSourceWaveCauchySolution`. -/
theorem isPointSourceWaveCauchySolution_iff (a : ℝ) (z : ℝ → ℝ × ℝ) (U : ℝ × ℝ → ℝ)
    (U₀ U₁ : ℝ → ℝ) :
    IsPointSourceWaveCauchySolution a z U U₀ U₁ ↔
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          MeasureTheory.IntegrableOn (fun τ : ℝ ↦ φ (z τ)) (Set.Ioi (0 : ℝ))
            MeasureTheory.volume) ∧
        IsWeakWaveCauchySolution U U₀ U₁ (fun φ ↦ a * ∫ τ in Set.Ioi (0 : ℝ), φ (z τ)) :=
  Iff.rfl

/-- Superposition of weak `(1+1)`-dimensional wave Cauchy solutions under addition. -/
theorem IsWeakWaveCauchySolution.add {U V : ℝ × ℝ → ℝ} {U₀ U₁ V₀ V₁ : ℝ → ℝ}
    {S T : (ℝ × ℝ → ℝ) → ℝ} (hU : IsWeakWaveCauchySolution U U₀ U₁ S)
    (hV : IsWeakWaveCauchySolution V V₀ V₁ T) :
    IsWeakWaveCauchySolution (U + V) (U₀ + V₀) (U₁ + V₁) (S + T) := by
  refine ⟨fun y ↦ by simp only [Pi.add_apply, hU.1 y, hV.1 y], fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨hU_int, hU₀_int, hU₁_int, hU_eq⟩ := hU.2 φ hφ hsupp
  obtain ⟨hV_int, hV₀_int, hV₁_int, hV_eq⟩ := hV.2 φ hφ hsupp
  have h1 : (fun x : ℝ × ℝ ↦ (U + V) x * waveOp11 φ x) =
      fun x ↦ U x * waveOp11 φ x + V x * waveOp11 φ x := funext fun _ ↦ add_mul _ _ _
  have h2 : (fun y : ℝ ↦ (U₀ + V₀) y * partialTime φ (0, y)) =
      fun y ↦ U₀ y * partialTime φ (0, y) + V₀ y * partialTime φ (0, y) :=
    funext fun _ ↦ add_mul _ _ _
  have h3 : (fun y : ℝ ↦ (U₁ + V₁) y * φ (0, y)) =
      fun y ↦ U₁ y * φ (0, y) + V₁ y * φ (0, y) := funext fun _ ↦ add_mul _ _ _
  refine ⟨h1 ▸ hU_int.add hV_int, h2 ▸ hU₀_int.add hV₀_int, h3 ▸ hU₁_int.add hV₁_int, ?_⟩
  simp_rw [Pi.add_apply, add_mul]
  rw [integral_add hU_int hV_int, integral_add hU₀_int hV₀_int, integral_add hU₁_int hV₁_int]
  linarith

/-- Scalar multiplication of a weak `(1+1)`-dimensional wave Cauchy solution. -/
theorem IsWeakWaveCauchySolution.const_mul {U : ℝ × ℝ → ℝ} {U₀ U₁ : ℝ → ℝ}
    {S : (ℝ × ℝ → ℝ) → ℝ} (c : ℝ) (hU : IsWeakWaveCauchySolution U U₀ U₁ S) :
    IsWeakWaveCauchySolution (fun x ↦ c * U x) (fun y ↦ c * U₀ y) (fun y ↦ c * U₁ y)
      (fun φ ↦ c * S φ) := by
  refine ⟨fun y ↦ by dsimp only; rw [hU.1 y], fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨hU_int, hU₀_int, hU₁_int, hU_eq⟩ := hU.2 φ hφ hsupp
  have h1 : (fun x : ℝ × ℝ ↦ c * U x * waveOp11 φ x) = fun x ↦ c * (U x * waveOp11 φ x) :=
    funext fun _ ↦ mul_assoc _ _ _
  have h2 : (fun y : ℝ ↦ c * U₀ y * partialTime φ (0, y)) =
      fun y ↦ c * (U₀ y * partialTime φ (0, y)) := funext fun _ ↦ mul_assoc _ _ _
  have h3 : (fun y : ℝ ↦ c * U₁ y * φ (0, y)) = fun y ↦ c * (U₁ y * φ (0, y)) :=
    funext fun _ ↦ mul_assoc _ _ _
  refine ⟨h1 ▸ hU_int.const_mul c, h2 ▸ hU₀_int.const_mul c, h3 ▸ hU₁_int.const_mul c, ?_⟩
  simp_rw [mul_assoc, integral_const_mul]
  linear_combination c * hU_eq

/-- Difference of two weak `(1+1)`-dimensional wave Cauchy solutions. -/
theorem IsWeakWaveCauchySolution.sub {U V : ℝ × ℝ → ℝ} {U₀ U₁ V₀ V₁ : ℝ → ℝ}
    {S T : (ℝ × ℝ → ℝ) → ℝ} (hU : IsWeakWaveCauchySolution U U₀ U₁ S)
    (hV : IsWeakWaveCauchySolution V V₀ V₁ T) :
    IsWeakWaveCauchySolution (U - V) (U₀ - V₀) (U₁ - V₁) (S - T) := by
  convert hU.add (hV.const_mul (-1)) using 1 <;> ext <;> simp [sub_eq_add_neg]

/-- Superposition of homogeneous weak `(1+1)`-dimensional wave Cauchy solutions under addition. -/
theorem IsHomogeneousWaveCauchySolution.add {U V : ℝ × ℝ → ℝ} {U₀ U₁ V₀ V₁ : ℝ → ℝ}
    (hU : IsHomogeneousWaveCauchySolution U U₀ U₁)
    (hV : IsHomogeneousWaveCauchySolution V V₀ V₁) :
    IsHomogeneousWaveCauchySolution (U + V) (U₀ + V₀) (U₁ + V₁) := by
  rw [isHomogeneousWaveCauchySolution_iff] at hU hV ⊢
  simpa only [add_zero] using IsWeakWaveCauchySolution.add hU hV

/-- Difference of two homogeneous weak `(1+1)`-dimensional wave Cauchy solutions. -/
theorem IsHomogeneousWaveCauchySolution.sub {U V : ℝ × ℝ → ℝ} {U₀ U₁ V₀ V₁ : ℝ → ℝ}
    (hU : IsHomogeneousWaveCauchySolution U U₀ U₁)
    (hV : IsHomogeneousWaveCauchySolution V V₀ V₁) :
    IsHomogeneousWaveCauchySolution (U - V) (U₀ - V₀) (U₁ - V₁) := by
  rw [isHomogeneousWaveCauchySolution_iff] at hU hV ⊢
  simpa only [sub_zero] using IsWeakWaveCauchySolution.sub hU hV

end WeakCauchyPredicates

/-! ### 2. Characteristic 1D FTC Identities and Existence of Weak Solutions -/

section Existence

private lemma hasDerivAt_snd_slice {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x : ℝ × ℝ) :
    HasDerivAt (fun y ↦ g (x.1, y)) (partialSpace g x) x.2 := by
  have hd : HasDerivAt (fun y ↦ g (x.1, y)) (fderiv ℝ g x (0, 1)) x.2 :=
    (hg x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  rwa [partialSpace_def, hd.deriv]

private lemma partialTime_eq_fderiv_of_diff {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialTime g = fun x ↦ fderiv ℝ g x (1, 0) :=
  funext fun x ↦ by
    have hd : HasDerivAt (fun t ↦ g (t, x.2)) (fderiv ℝ g x (1, 0)) x.1 :=
      (hg x).hasFDerivAt.comp_hasDerivAt x.1
        ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
    rw [partialTime_def, hd.deriv]

private lemma partialSpace_eq_fderiv_of_diff {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    partialSpace g = fun x ↦ fderiv ℝ g x (0, 1) :=
  funext fun x ↦ by
    have hd : HasDerivAt (fun y ↦ g (x.1, y)) (fderiv ℝ g x (0, 1)) x.2 :=
      (hg x).hasFDerivAt.comp_hasDerivAt x.2
        ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    rw [partialSpace_def, hd.deriv]

private lemma contDiff_top_partialTime {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialTime φ) := by
  rw [partialTime_eq_fderiv_of_diff (hφ.differentiable (by simp))]
  exact (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma contDiff_top_partialSpace {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialSpace φ) := by
  rw [partialSpace_eq_fderiv_of_diff (hφ.differentiable (by simp))]
  exact (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma contDiff_top_waveOp11 {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (waveOp11 φ) := by
  rw [funext (waveOp11_eq_partial φ)]
  exact (contDiff_top_partialTime (contDiff_top_partialTime hφ)).sub
    (contDiff_top_partialSpace (contDiff_top_partialSpace hφ))

private lemma hasDerivAt_partial_comp {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun u ↦ g (γ u))
      (partialTime g (γ t) * γ'.1 + partialSpace g (γ t) * γ'.2) t := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hfd := (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have heq : (fderiv ℝ g (γ t)) γ' =
      partialTime g (γ t) * γ'.1 + partialSpace g (γ t) * γ'.2 := by
    have hdecomp : γ' = γ'.1 • ((1 : ℝ), (0 : ℝ)) + γ'.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    nth_rw 1 [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← congr_fun (partialTime_eq_fderiv_of_diff hdiff) (γ t),
      ← congr_fun (partialSpace_eq_fderiv_of_diff hdiff) (γ t)]
    ring
  exact hfd.congr_deriv heq

private lemma partialTime_partialSpace_comm {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : ℝ × ℝ) :
    partialTime (partialSpace φ) x = partialSpace (partialTime φ) x := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h1 : HasDerivAt (fun t ↦ partialSpace φ (t, x.2))
      (fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1)) x.1 := by
    rw [funext fun t ↦ congr_fun (partialSpace_eq_fderiv_of_diff hdiff) (t, x.2)]
    refine (((hfd_diff x).hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) x)).comp_hasDerivAt
      x.1 ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y ↦ partialTime φ (x.1, y))
      (fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0)) x.2 := by
    rw [funext fun y ↦ congr_fun (partialTime_eq_fderiv_of_diff hdiff) (x.1, y)]
    refine (((hfd_diff x).hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) x)).comp_hasDerivAt
      x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).congr_deriv ?_
    simp
  rw [partialTime_def, h1.deriv, partialSpace_def, h2.deriv]
  exact ((hφ.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt
    (by norm_num)).eq (1, 0) (0, 1)

private lemma tsupport_partialTime_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (partialTime φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx ?_) (isClosed_tsupport φ)
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev1 : (fun t ↦ φ (t, x.2)) =ᶠ[𝓝 x.1] fun _ ↦ (0 : ℝ) :=
    hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  rw [partialTime_def, hev1.deriv_eq, deriv_const]

private lemma tsupport_partialSpace_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (partialSpace φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx ?_) (isClosed_tsupport φ)
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev2 : (fun y ↦ φ (x.1, y)) =ᶠ[𝓝 x.2] fun _ ↦ (0 : ℝ) :=
    hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [partialSpace_def, hev2.deriv_eq, deriv_const]

private lemma tsupport_waveOp11_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (waveOp11 φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx ?_) (isClosed_tsupport φ)
  rw [waveOp11_eq_partial]
  have h1 : x ∉ tsupport (partialTime (partialTime φ)) := fun h ↦
    hnot (tsupport_partialTime_subset φ (tsupport_partialTime_subset (partialTime φ) h))
  have h2 : x ∉ tsupport (partialSpace (partialSpace φ)) := fun h ↦
    hnot (tsupport_partialSpace_subset φ (tsupport_partialSpace_subset (partialSpace φ) h))
  rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_self]

private lemma hasCompactSupport_waveOp11 {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (waveOp11 φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp
    ((subset_tsupport _).trans (tsupport_waveOp11_subset φ))

private lemma exists_radius_notMem_tsupport {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ × ℝ, (R < |x.1| ∨ R < |x.2|) → x ∉ tsupport φ := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R₀ 1, by positivity, fun x hx hmem ↦ ?_⟩
  have hnorm : ‖x‖ ≤ max R₀ 1 :=
    (mem_closedBall_zero_iff.mp (hR₀ hmem)).trans (le_max_left R₀ 1)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hnorm
  rcases hx with h1 | h2 <;> linarith

private lemma integrable_indicator_of_subset_compact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {S K : Set α} {F₀ : α → ℝ}
    (hS : MeasurableSet S) (hK : IsCompact K) (hF₀ : Continuous F₀)
    (hsub : ∀ p ∈ S, F₀ p ≠ 0 → p ∈ K) :
    Integrable (S.indicator F₀) μ := by
  have hdom : Integrable (K.indicator fun p ↦ ‖F₀ p‖) μ :=
    (hF₀.norm.continuousOn.integrableOn_compact hK).integrable_indicator hK.isClosed.measurableSet
  refine hdom.mono' (hF₀.aestronglyMeasurable.indicator hS) (.of_forall fun p ↦ ?_)
  by_cases hpS : p ∈ S
  · by_cases hFp : F₀ p = 0
    · simp only [indicator_of_mem hpS, hFp, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
    · simp only [indicator_of_mem hpS, indicator_of_mem (hsub p hpS hFp), le_refl]
  · simp only [indicator_of_notMem hpS, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) p

/-- Characteristic 1D FTC identity along `y = s - ε t` for `ε² = 1`:
`∫ t in (0, ∞), □ φ(t, s - ε t) = -(∂₀ φ(0, s) + ε ∂₁ φ(0, s))`. -/
private lemma integral_Ioi_waveOp11_ray {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {ε : ℝ} (hε : ε ^ 2 = 1) (s : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), waveOp11 φ (t, s - ε * t)) =
      -(partialTime φ (0, s) + ε * partialSpace φ (0, s)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  let f : ℝ → ℝ := fun t ↦ partialTime φ (t, s - ε * t) + ε * partialSpace φ (t, s - ε * t)
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (t, s - ε * t)) :=
    contDiff_id.prodMk (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hf_cd : ContDiff ℝ 1 f :=
    (((contDiff_top_partialTime hφ).comp hγ).add
      (contDiff_const.mul ((contDiff_top_partialSpace hφ).comp hγ))).of_le (by simp)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ by_contra fun hnot ↦ ht ?_
    have habs : R < |t| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
    have hx_not : (t, s - ε * t) ∉ tsupport φ := hR (t, s - ε * t) (Or.inl habs)
    simp only [f, image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx_not (tsupport_partialTime_subset φ h)),
      image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx_not (tsupport_partialSpace_subset φ h)), mul_zero, add_zero]
  have hf_deriv : ∀ t : ℝ, deriv f t = waveOp11 φ (t, s - ε * t) := fun t ↦ by
    have hγ' : HasDerivAt (fun u : ℝ ↦ (u, s - ε * u)) (1, -ε) t :=
      (hasDerivAt_id t).prodMk
        (((hasDerivAt_id t).const_mul ε).const_sub s |>.congr_deriv (by ring))
    have hd1 := hasDerivAt_partial_comp (contDiff_top_partialTime hφ) hγ'
    have hd2 := (hasDerivAt_partial_comp (contDiff_top_partialSpace hφ) hγ').const_mul ε
    rw [(hd1.fun_add hd2).deriv, waveOp11_eq_partial,
      partialTime_partialSpace_comm hφ (t, s - ε * t)]
    linear_combination -partialSpace (partialSpace φ) (t, s - ε * t) * hε
  have key := hf_supp.integral_Ioi_deriv_eq hf_cd 0
  simp only [hf_deriv, f, mul_zero, sub_zero] at key
  exact key

private lemma setIntegral_shift_waveOp11 {h : ℝ → ℝ} (hh : Continuous h) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.univ, h (x.2 + ε * x.1) * waveOp11 φ x) =
      ∫ s : ℝ, h s * -(partialTime φ (0, s) + ε * partialSpace φ (0, s)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  have hε_abs : |ε| = 1 := by
    have hsq : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
    nlinarith [abs_nonneg ε]
  have hw_cont : Continuous (waveOp11 φ) := (contDiff_top_waveOp11 hφ).continuous
  have hw_supp : HasCompactSupport (waveOp11 φ) := hasCompactSupport_waveOp11 hsupp
  have hp_int : IntegrableOn (fun x : ℝ × ℝ ↦ h (x.2 + ε * x.1) * waveOp11 φ x)
      (Ioi (0 : ℝ) ×ˢ univ) volume :=
    (((hh.comp (continuous_snd.add (continuous_const.mul continuous_fst))).mul
      hw_cont).integrable_of_hasCompactSupport (hw_supp.mul_left)).integrableOn
  rw [Measure.volume_eq_prod] at hp_int ⊢
  rw [setIntegral_prod _ hp_int]
  simp only [Measure.restrict_univ]
  have htrans : ∀ t : ℝ, (∫ y : ℝ, h (y + ε * t) * waveOp11 φ (t, y)) =
      ∫ s : ℝ, h s * waveOp11 φ (t, s - ε * t) := fun t ↦ by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (μ := volume) (fun s : ℝ ↦ h s * waveOp11 φ (t, s - ε * t)) (ε * t)
  simp_rw [htrans]
  let G : ℝ × ℝ → ℝ := fun p ↦ h p.2 * waveOp11 φ (p.1, p.2 - ε * p.1)
  have hG_cont : Continuous G :=
    (hh.comp continuous_snd).mul
      (hw_cont.comp
        (continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul continuous_fst))))
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -(2 * R)) (b := 2 * R)))
      fun p hp ↦ by_contra fun hnot ↦ hp ?_
    have hmem : ¬(|p.1| ≤ R ∧ |p.2| ≤ 2 * R) := fun ⟨h1, h2⟩ ↦
      hnot ⟨abs_le.mp h1, abs_le.mp h2⟩
    have hx_not : (p.1, p.2 - ε * p.1) ∉ tsupport φ := by
      refine hR _ ?_
      by_contra! hle
      refine hmem ⟨hle.1, ?_⟩
      calc
        |p.2| = |(p.2 - ε * p.1) + ε * p.1| := by ring_nf
        _ ≤ |p.2 - ε * p.1| + |ε * p.1| := abs_add_le _ _
        _ = |p.2 - ε * p.1| + |ε| * |p.1| := by rw [abs_mul]
        _ ≤ R + 1 * R := by rw [hε_abs]; linarith [hle.1, hle.2]
        _ = 2 * R := by ring
    exact mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport fun h ↦ hx_not (tsupport_waveOp11_subset φ h))
  have hG_vol : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hG_cont.integrable_of_hasCompactSupport hG_supp
  have hG_int : Integrable (Function.uncurry fun t s ↦ G (t, s))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    hG_vol.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [show (∫ x in Ioi (0 : ℝ), ∫ s : ℝ, h s * waveOp11 φ (x, s - ε * x)) =
      ∫ x in Ioi (0 : ℝ), ∫ s : ℝ, G (x, s) from rfl,
    integral_integral_swap hG_int]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only [G]
  rw [integral_const_mul, integral_Ioi_waveOp11_ray hφ hsupp hε s]

/-- For every continuous initial profile `h : ℝ → ℝ` (requiring zero differentiability on `h`),
the traveling-wave average `(t, y) ↦ (1 / 2) (h(y + t) + h(y - t))` is a weak solution of the
homogeneous `(1+1)`-dimensional wave Cauchy problem with initial displacement `h` and zero initial
velocity. -/
theorem half_add_sub_isHomogeneousWaveCauchySolution {h : ℝ → ℝ} (hh : Continuous h) :
    IsHomogeneousWaveCauchySolution
      (fun x : ℝ × ℝ ↦ (1 / 2) * (h (x.2 + x.1) + h (x.2 - x.1))) h 0 := by
  rw [isHomogeneousWaveCauchySolution_iff]
  refine ⟨fun y ↦ by simp only [add_zero, sub_zero]; ring, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  have hw_cont : Continuous (waveOp11 φ) := (contDiff_top_waveOp11 hφ).continuous
  have hw_supp : HasCompactSupport (waveOp11 φ) := hasCompactSupport_waveOp11 hsupp
  have hp_int : IntegrableOn (fun x : ℝ × ℝ ↦ h (x.2 + x.1) * waveOp11 φ x)
      (Ioi (0 : ℝ) ×ˢ univ) volume :=
    (((hh.comp (continuous_snd.add continuous_fst)).mul
      hw_cont).integrable_of_hasCompactSupport (hw_supp.mul_left)).integrableOn
  have hm_int : IntegrableOn (fun x : ℝ × ℝ ↦ h (x.2 - x.1) * waveOp11 φ x)
      (Ioi (0 : ℝ) ×ˢ univ) volume :=
    (((hh.comp (continuous_snd.sub continuous_fst)).mul
      hw_cont).integrable_of_hasCompactSupport (hw_supp.mul_left)).integrableOn
  have htot_eq : (fun x : ℝ × ℝ ↦ (1 / 2) * (h (x.2 + x.1) + h (x.2 - x.1)) * waveOp11 φ x) =
      fun x ↦ (1 / 2) * (h (x.2 + x.1) * waveOp11 φ x + h (x.2 - x.1) * waveOp11 φ x) :=
    funext fun _ ↦ by ring
  have hslice_int : ∀ g : ℝ × ℝ → ℝ, Continuous g → tsupport g ⊆ tsupport φ →
      Integrable (fun y : ℝ ↦ h y * g (0, y)) volume := fun g hg hts ↦ by
    have hg0_supp : HasCompactSupport (fun y : ℝ ↦ g (0, y)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun y hy ↦ by_contra fun hnot ↦ hy ?_
      have habs : R < |y| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hR (0, y) (Or.inr habs) (hts hmem)
    exact (hh.mul (hg.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (hg0_supp.mul_left)
  have hpt_int : Integrable (fun y : ℝ ↦ h y * partialTime φ (0, y)) volume :=
    hslice_int (partialTime φ) (contDiff_top_partialTime hφ).continuous
      (tsupport_partialTime_subset φ)
  have hps_int : Integrable (fun y : ℝ ↦ h y * partialSpace φ (0, y)) volume :=
    hslice_int (partialSpace φ) (contDiff_top_partialSpace hφ).continuous
      (tsupport_partialSpace_subset φ)
  have h0_int : Integrable (fun y : ℝ ↦ (0 : ℝ) * φ (0, y)) volume := by
    simp only [zero_mul]; exact integrable_zero _ _ _
  refine ⟨htot_eq ▸ (hp_int.add hm_int).const_mul (1 / 2), hpt_int, h0_int, ?_⟩
  have hplus := setIntegral_shift_waveOp11 hh hφ hsupp (ε := 1) (by norm_num)
  have hminus := setIntegral_shift_waveOp11 hh hφ hsupp (ε := -1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hplus hminus
  have hpt_neg : Integrable (fun s : ℝ ↦ -(h s * partialTime φ (0, s))) volume := hpt_int.neg
  have hi1 : (∫ s : ℝ, h s * -(partialTime φ (0, s) + partialSpace φ (0, s))) =
      -(∫ s : ℝ, h s * partialTime φ (0, s)) - ∫ s : ℝ, h s * partialSpace φ (0, s) := by
    simp_rw [show ∀ s : ℝ, h s * -(partialTime φ (0, s) + partialSpace φ (0, s)) =
      -(h s * partialTime φ (0, s)) - h s * partialSpace φ (0, s) from fun _ ↦ by ring]
    rw [integral_sub hpt_neg hps_int, integral_neg]
  have hi2 : (∫ s : ℝ, h s * -(partialTime φ (0, s) - partialSpace φ (0, s))) =
      -(∫ s : ℝ, h s * partialTime φ (0, s)) + ∫ s : ℝ, h s * partialSpace φ (0, s) := by
    simp_rw [show ∀ s : ℝ, h s * -(partialTime φ (0, s) - partialSpace φ (0, s)) =
      -(h s * partialTime φ (0, s)) + h s * partialSpace φ (0, s) from fun _ ↦ by ring]
    rw [integral_add hpt_neg hps_int, integral_neg]
  simp_rw [htot_eq]
  rw [integral_const_mul, integral_add hp_int hm_int, hplus, hminus, hi1, hi2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  ring

/-- The stationary-charge scalar field `statWave a` is a weak solution of the homogeneous
`(1+1)`-dimensional wave Cauchy problem with initial displacement `y ↦ -(a / 2) * |y|` and zero
initial velocity. -/
theorem statWave_isHomogeneousWaveCauchySolution (a : ℝ) :
    IsHomogeneousWaveCauchySolution (statWave a) (fun y ↦ -(a / 2) * |y|) 0 := by
  have h := half_add_sub_isHomogeneousWaveCauchySolution
    (h := fun y : ℝ ↦ -(a / 2) * |y|) (continuous_const.mul continuous_abs)
  have heq : (fun x : ℝ × ℝ ↦ (1 / 2) * (-(a / 2) * |x.2 + x.1| + -(a / 2) * |x.2 - x.1|)) =
      statWave a := funext fun x ↦ by rw [statWave_def]; ring
  rwa [heq] at h

private lemma hasDerivAt_parametric_intervalIntegral {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (a b t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ u in a..b, g (t, u))
      (∫ u in a..b, deriv (fun t ↦ g (t, u)) t₀) t₀ := by
  let f : ℝ → ℝ → ℝ := fun t u ↦ g (t, u)
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ uIcc a b) := hg.contDiffOn
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hf_cd (x₀ := t₀)
  have hclm_cont : ContinuousOn (fun u : ℝ ↦ fderiv ℝ (fun t ↦ g (t, u)) t₀) (uIcc a b) :=
    ((hf_cd.fderiv_left isOpen_univ (n := 0)).continuousOn).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨trivial, hu⟩
  have heval : (∫ u in a..b, fderiv ℝ (fun t ↦ g (t, u)) t₀) 1 =
      ∫ u in a..b, deriv (fun t ↦ g (t, u)) t₀ := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      (hclm_cont.intervalIntegrable (μ := volume))
    simpa only [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using hcomm.symm
  simpa only [f, heval] using hfd.hasDerivAt

private lemma hasDerivAt_cone_intervalIntegral {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (r s t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ y in (s - (τ - r))..(s + (τ - r)), g (τ, y))
      (g (t, s + (t - r)) + g (t, s - (t - r)) +
        ∫ y in (s - (t - r))..(s + (t - r)), partialTime g (t, y)) t := by
  have h_resc : ∀ (f : ℝ × ℝ → ℝ) (τ : ℝ),
      (∫ y in (s - (τ - r))..(s + (τ - r)), f (τ, y)) =
        ∫ u in (-1 : ℝ)..1, (τ - r) * f (τ, s + (τ - r) * u) := fun f τ ↦ by
    have h1 := intervalIntegral.smul_integral_comp_add_mul (f := fun y ↦ f (τ, y))
      (a := -1) (b := 1) (τ - r) s
    simp only [mul_neg_one, mul_one, ← sub_eq_add_neg, smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at h1
    exact h1.symm
  simp_rw [h_resc g]
  let H : ℝ × ℝ → ℝ := fun p ↦ (p.1 - r) * g (p.1, s + (p.1 - r) * p.2)
  have hH_cd : ContDiff ℝ 1 H :=
    ((contDiff_fst.sub contDiff_const).mul
      (hg.comp (contDiff_fst.prodMk
        (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul contDiff_snd))))).of_le (by simp)
  have hd := hasDerivAt_parametric_intervalIntegral hH_cd (-1) 1 t
  have hderiv_H : ∀ u : ℝ, deriv (fun τ ↦ H (τ, u)) t =
      (g (t, s + (t - r) * u) + (t - r) * u * partialSpace g (t, s + (t - r) * u)) +
        (t - r) * partialTime g (t, s + (t - r) * u) := fun u ↦ by
    have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, s + (τ - r) * u)) (1, u) t :=
      (hasDerivAt_id t).prodMk
        ((((hasDerivAt_id t).sub_const r).mul_const u).const_add s |>.congr_deriv (by ring))
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ - r) 1 t := (hasDerivAt_id t).sub_const r
    have h2 := hasDerivAt_partial_comp hg hγ
    rw [(h1.fun_mul h2).deriv]
    ring
  simp_rw [hderiv_H] at hd
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ g (t, s + (t - r) * u) + (t - r) * u * partialSpace g (t, s + (t - r) * u))
      volume (-1) 1 :=
    ((hg.continuous.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))).add
      ((continuous_const.mul continuous_id).mul
        ((contDiff_top_partialSpace hg).continuous.comp (continuous_const.prodMk
          (continuous_const.add (continuous_const.mul continuous_id)))))).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (t - r) * partialTime g (t, s + (t - r) * u)) volume (-1) 1 :=
    (continuous_const.mul ((contDiff_top_partialTime hg).continuous.comp
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id))))).intervalIntegrable (-1) 1
  have hftc : (∫ u in (-1 : ℝ)..1,
      (g (t, s + (t - r) * u) + (t - r) * u * partialSpace g (t, s + (t - r) * u))) =
      g (t, s + (t - r)) + g (t, s - (t - r)) := by
    have hprim : ∀ u ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun v : ℝ ↦ v * g (t, s + (t - r) * v))
          (g (t, s + (t - r) * u) + (t - r) * u * partialSpace g (t, s + (t - r) * u)) u :=
      fun u _ ↦ by
        have hγu : HasDerivAt (fun v : ℝ ↦ (t, s + (t - r) * v)) (0, t - r) u :=
          (hasDerivAt_const u t).prodMk
            (((hasDerivAt_id' u).const_mul (t - r)).const_add s |>.congr_deriv
              (by ring : (t - r) * 1 = t - r))
        exact ((hasDerivAt_id' u).fun_mul (hasDerivAt_partial_comp hg hγu)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint1]
    ring_nf
  refine hd.congr_deriv ?_
  rw [intervalIntegral.integral_add hint1 hint2, hftc, ← h_resc (partialTime g) t]

/-- Forward light-cone 1D FTC identity: for every `φ ∈ C_c^∞(ℝ × ℝ)` and `(r, s) ∈ ℝ × ℝ`,
`(1 / 2) ∫ t in (r, ∞), ∫ y in (s - (t - r))..(s + (t - r)), □ φ(t, y) = φ(r, s)`. -/
private lemma half_integral_Ioi_waveOp11 {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (r s : ℝ) :
    (1 / 2) * (∫ t in Set.Ioi r, ∫ y in (s - (t - r))..(s + (t - r)), waveOp11 φ (t, y)) =
      φ (r, s) := by
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  let Λ : ℝ → ℝ := fun t ↦
    (1 / 2) * ((∫ y in (s - (t - r))..(s + (t - r)), partialTime φ (t, y)) -
      φ (t, s + (t - r)) - φ (t, s - (t - r)))
  have hΛ_eq : Λ = fun t ↦
      (1 / 2) * ((∫ u in (-1 : ℝ)..1, (t - r) * partialTime φ (t, s + (t - r) * u)) -
        φ (t, s + (t - r)) - φ (t, s - (t - r))) := funext fun t ↦ by
    have h1 := intervalIntegral.smul_integral_comp_add_mul (f := fun y ↦ partialTime φ (t, y))
      (a := -1) (b := 1) (t - r) s
    simp only [mul_neg_one, mul_one, ← sub_eq_add_neg, smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at h1
    simp only [Λ, h1.symm]
  have hΛ_cd : ContDiff ℝ 1 Λ := by
    rw [hΛ_eq]
    have hint_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ ∫ u in (-1 : ℝ)..1, (t - r) * partialTime φ (t, s + (t - r) * u)) :=
      ContDiff.parametric_intervalIntegral (μ := volume) <|
        (contDiff_fst.sub contDiff_const).mul
          ((contDiff_top_partialTime hφ).comp (contDiff_fst.prodMk
            (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul contDiff_snd))))
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ φ (t, s + (t - r))) :=
      hφ.comp (contDiff_id.prodMk (contDiff_const.add (contDiff_id.sub contDiff_const)))
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ φ (t, s - (t - r))) :=
      hφ.comp (contDiff_id.prodMk (contDiff_const.sub (contDiff_id.sub contDiff_const)))
    exact (contDiff_const.mul ((hint_cd.sub hp).sub hm)).of_le (by simp)
  have hΛ_supp : HasCompactSupport Λ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ by_contra fun hnot ↦ ht ?_
    have habs : R < |t| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
    have hpt_zero : ∀ y : ℝ, partialTime φ (t, y) = 0 := fun y ↦
      image_eq_zero_of_notMem_tsupport fun h ↦
        hR (t, y) (Or.inl habs) (tsupport_partialTime_subset φ h)
    have hφ_zero : ∀ y : ℝ, φ (t, y) = 0 := fun y ↦
      image_eq_zero_of_notMem_tsupport (hR (t, y) (Or.inl habs))
    simp only [Λ, hpt_zero, intervalIntegral.integral_zero, hφ_zero, sub_self, mul_zero]
  have hΛ_deriv : ∀ t : ℝ,
      deriv Λ t = (1 / 2) * ∫ y in (s - (t - r))..(s + (t - r)), waveOp11 φ (t, y) := fun t ↦ by
    have hd_int := hasDerivAt_cone_intervalIntegral (contDiff_top_partialTime hφ) r s t
    have hγp : HasDerivAt (fun u : ℝ ↦ (u, s + (u - r))) (1, 1) t :=
      (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).sub_const r).const_add s)
    have hγm : HasDerivAt (fun u : ℝ ↦ (u, s - (u - r))) (1, -1) t :=
      (hasDerivAt_id' t).prodMk
        (((hasDerivAt_id' t).sub_const r).const_sub s |>.congr_deriv (by ring : -(1 : ℝ) = -1))
    have hd_p := hasDerivAt_partial_comp hφ hγp
    have hd_m := hasDerivAt_partial_comp hφ hγm
    have hdΛ : HasDerivAt Λ
        ((1 / 2) * ((∫ y in (s - (t - r))..(s + (t - r)), partialTime (partialTime φ) (t, y)) -
          (partialSpace φ (t, s + (t - r)) - partialSpace φ (t, s - (t - r))))) t :=
      (((hd_int.fun_sub hd_p).fun_sub hd_m).const_mul (1 / 2)).congr_deriv (by ring)
    have hps_diff : Differentiable ℝ (partialSpace φ) :=
      (contDiff_top_partialSpace hφ).differentiable (by simp)
    have hps_ftc : partialSpace φ (t, s + (t - r)) - partialSpace φ (t, s - (t - r)) =
        ∫ y in (s - (t - r))..(s + (t - r)), partialSpace (partialSpace φ) (t, y) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_snd_slice hps_diff (t, y))
        (((contDiff_top_partialSpace (contDiff_top_partialSpace hφ)).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
    have hint_tt : IntervalIntegrable (fun y ↦ partialTime (partialTime φ) (t, y)) volume
        (s - (t - r)) (s + (t - r)) :=
      ((contDiff_top_partialTime (contDiff_top_partialTime hφ)).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_ss : IntervalIntegrable (fun y ↦ partialSpace (partialSpace φ) (t, y)) volume
        (s - (t - r)) (s + (t - r)) :=
      ((contDiff_top_partialSpace (contDiff_top_partialSpace hφ)).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [hdΛ.deriv, hps_ftc, ← intervalIntegral.integral_sub hint_tt hint_ss]
    rfl
  have key := hΛ_supp.integral_Ioi_deriv_eq hΛ_cd r
  simp only [hΛ_deriv, integral_const_mul, Λ, sub_self, add_zero, sub_zero,
    intervalIntegral.integral_same] at key
  linarith

private lemma integral_coneSlice_waveOp11 {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (r s : ℝ) :
    (∫ x : ℝ × ℝ,
        ({x : ℝ × ℝ | r < x.1 ∧ |x.2 - s| ≤ x.1 - r}).indicator (waveOp11 φ) x) =
      2 * φ (r, s) := by
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | r < x.1 ∧ |x.2 - s| ≤ x.1 - r}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isClosed_le (continuous_snd.sub continuous_const).abs
        (continuous_fst.sub continuous_const)).measurableSet
  have h_ind_int : Integrable (S.indicator (waveOp11 φ)) volume :=
    ((contDiff_top_waveOp11 hφ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_waveOp11 hsupp)).indicator hS_meas
  rw [Measure.volume_eq_prod] at h_ind_int ⊢
  rw [integral_prod _ h_ind_int]
  have hslice : (fun t : ℝ ↦ ∫ y : ℝ, S.indicator (waveOp11 φ) (t, y)) =
      (Ioi r).indicator fun t ↦ ∫ y in (s - (t - r))..(s + (t - r)), waveOp11 φ (t, y) := by
    ext t
    by_cases ht : r < t
    · rw [indicator_of_mem ht]
      have hy_eq : (fun y : ℝ ↦ S.indicator (waveOp11 φ) (t, y)) =
          (Icc (s - (t - r)) (s + (t - r))).indicator fun y ↦ waveOp11 φ (t, y) := by
        ext y
        have hmem : (t, y) ∈ S ↔ y ∈ Icc (s - (t - r)) (s + (t - r)) := by
          simp only [S, mem_ofPred_eq, ht, true_and, abs_le, mem_Icc]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hy : y ∈ Icc (s - (t - r)) (s + (t - r))
        · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy]
      rw [hy_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
    · rw [indicator_of_notMem ht]
      have hzero : ∀ y : ℝ, S.indicator (waveOp11 φ) (t, y) = 0 := fun y ↦
        indicator_of_notMem (s := S) (fun h ↦ ht h.1) _
      simp only [hzero, integral_zero]
  rw [hslice, integral_indicator measurableSet_Ioi]
  linarith [half_integral_Ioi_waveOp11 hφ hsupp r s]

private def coneSet (Dom : Set ℝ) (t₀ c : ℝ → ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ∈ Dom ∧ t₀ p.1 < p.2.1 ∧ |p.2.2 - c p.1| ≤ p.2.1 - t₀ p.1}

private def coneKer (Dom : Set ℝ) (t₀ c w : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  (coneSet Dom t₀ c).indicator fun p ↦ w p.1 * waveOp11 φ p.2

private lemma integrable_and_integral_coneKer {Dom B_s : Set ℝ} {t₀ c w : ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (hDom : MeasurableSet Dom) (hBs : IsCompact B_s)
    (ht₀_nn : ∀ s ∈ Dom, 0 ≤ t₀ s) (ht₀ : Continuous t₀) (hc : Continuous c) (hw : Continuous w)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (hbound : ∀ p : ℝ × (ℝ × ℝ), p.1 ∈ Dom → t₀ p.1 < p.2.1 →
      |p.2.2 - c p.1| ≤ p.2.1 - t₀ p.1 → p.2 ∈ tsupport φ → p.1 ∈ B_s) :
    Integrable (fun x : ℝ × ℝ ↦ ∫ s : ℝ, coneKer Dom t₀ c w φ (s, x)) volume ∧
      (∫ x : ℝ × ℝ, ∫ s : ℝ, coneKer Dom t₀ c w φ (s, x)) =
        ∫ s in Dom, w s * (2 * φ (t₀ s, c s)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  have hS_meas : MeasurableSet (coneSet Dom t₀ c) := by
    have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ∈ Dom} := hDom.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) | t₀ p.1 < p.2.1} :=
      (isOpen_lt (ht₀.comp continuous_fst) (continuous_fst.comp continuous_snd)).measurableSet
    have h3 : MeasurableSet {p : ℝ × (ℝ × ℝ) | |p.2.2 - c p.1| ≤ p.2.1 - t₀ p.1} :=
      (isClosed_le (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) ↦ |p.2.2 - c p.1|)
        (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 - t₀ p.1)).measurableSet
    exact h1.inter (h2.inter h3)
  let F₀ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ w p.1 * waveOp11 φ p.2
  have hF₀_cont : Continuous F₀ :=
    (hw.comp continuous_fst).mul ((contDiff_top_waveOp11 hφ).continuous.comp continuous_snd)
  have hK_int : Integrable (coneKer Dom t₀ c w φ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine integrable_indicator_of_subset_compact hS_meas
      (hBs.prod ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := -R) (b := R))))
      hF₀_cont fun p hpS hFp ↦ ?_
    have hw_ne : waveOp11 φ p.2 ≠ 0 := right_ne_zero_of_mul hFp
    have hx_ts : p.2 ∈ tsupport φ :=
      by_contra fun hx_not ↦ hw_ne (image_eq_zero_of_notMem_tsupport fun h ↦
        hx_not (tsupport_waveOp11_subset φ h))
    have hle : |p.2.1| ≤ R ∧ |p.2.2| ≤ R :=
      ⟨le_of_not_gt fun h1 ↦ hR p.2 (Or.inl h1) hx_ts,
        le_of_not_gt fun h2 ↦ hR p.2 (Or.inr h2) hx_ts⟩
    exact ⟨hbound p hpS.1 hpS.2.1 hpS.2.2 hx_ts,
      ⟨(ht₀_nn p.1 hpS.1).trans hpS.2.1.le, (le_abs_self p.2.1).trans hle.1⟩, abs_le.mp hle.2⟩
  have hK_unc : Integrable (Function.uncurry fun s x ↦ coneKer Dom t₀ c w φ (s, x))
      (volume.prod volume) := hK_int
  refine ⟨hK_int.integral_prod_right, ?_⟩
  rw [(integral_integral_swap hK_unc).symm, ← integral_indicator hDom]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Dom
  · rw [indicator_of_mem hs]
    dsimp only
    let Ss : Set (ℝ × ℝ) := {z : ℝ × ℝ | t₀ s < z.1 ∧ |z.2 - c s| ≤ z.1 - t₀ s}
    have heq : (fun x : ℝ × ℝ ↦ coneKer Dom t₀ c w φ (s, x)) =
        fun x ↦ w s * Ss.indicator (waveOp11 φ) x := by
      ext x
      by_cases hx : x ∈ Ss
      · have hxS : (s, x) ∈ coneSet Dom t₀ c := ⟨hs, hx.1, hx.2⟩
        simp only [coneKer, indicator_of_mem hxS, indicator_of_mem hx]
      · have hxS : (s, x) ∉ coneSet Dom t₀ c := fun h ↦ hx ⟨h.2.1, h.2.2⟩
        simp only [coneKer, indicator_of_notMem hxS, indicator_of_notMem hx, mul_zero]
    rw [heq, integral_const_mul, integral_coneSlice_waveOp11 hφ hsupp (t₀ s) (c s)]
  · rw [indicator_of_notMem hs]
    have hzero : ∀ x : ℝ × ℝ, coneKer Dom t₀ c w φ (s, x) = 0 := fun x ↦
      indicator_of_notMem (s := coneSet Dom t₀ c) (fun h ↦ hs h.1) _
    simp only [hzero, integral_zero]

private lemma half_intervalIntegral_isHomogeneousWaveCauchySolution {V₁ : ℝ → ℝ}
    (hV₁ : Continuous V₁) :
    IsHomogeneousWaveCauchySolution
      (fun x : ℝ × ℝ ↦ (1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s) 0 V₁ := by
  rw [isHomogeneousWaveCauchySolution_iff]
  refine ⟨fun y ↦ by simp only [add_zero, sub_zero, intervalIntegral.integral_same, mul_zero,
      Pi.zero_apply], fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  let K := coneKer univ (fun _ ↦ 0) (fun s ↦ s) (fun s ↦ (1 / 2) * V₁ s) φ
  obtain ⟨hK_int_x, hK_eq⟩ := integrable_and_integral_coneKer (t₀ := fun _ ↦ 0)
    (c := fun s ↦ s) (w := fun s ↦ (1 / 2) * V₁ s) MeasurableSet.univ
    (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) (fun _ _ ↦ le_rfl)
    continuous_const continuous_id' (continuous_const.mul hV₁) hφ hsupp
    fun p _ _ hp2 hx_ts ↦ by
      have hle : |p.2.1| ≤ R ∧ |p.2.2| ≤ R :=
        ⟨le_of_not_gt fun h1 ↦ hR p.2 (Or.inl h1) hx_ts,
          le_of_not_gt fun h2 ↦ hR p.2 (Or.inr h2) hx_ts⟩
      have hs_abs : |p.1| ≤ 2 * R := by
        calc
          |p.1| = |p.2.2 - (p.2.2 - p.1)| := by ring_nf
          _ ≤ |p.2.2| + |p.2.2 - p.1| := abs_sub _ _
          _ ≤ R + p.2.1 := by linarith [hle.2, hp2]
          _ ≤ 2 * R := by linarith [(le_abs_self p.2.1).trans hle.1]
      exact abs_le.mp hs_abs
  have hK_slice_x : (fun x : ℝ × ℝ ↦ ∫ s : ℝ, K (s, x)) =
      (Ioi (0 : ℝ) ×ˢ univ).indicator
        fun z : ℝ × ℝ ↦ ((1 / 2) * ∫ s in (z.2 - z.1)..(z.2 + z.1), V₁ s) * waveOp11 φ z := by
    ext x
    by_cases hx : 0 < x.1
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hx, trivial⟩)]
      have hs_eq : (fun s : ℝ ↦ K (s, x)) =
          (Icc (x.2 - x.1) (x.2 + x.1)).indicator fun s ↦ (1 / 2) * V₁ s * waveOp11 φ x := by
        ext s
        have hmem : (s, x) ∈ coneSet univ (fun _ ↦ 0) (fun s ↦ s) ↔
            s ∈ Icc (x.2 - x.1) (x.2 + x.1) := by
          simp only [coneSet, mem_ofPred_eq, mem_univ, hx, true_and, sub_zero, abs_le, mem_Icc]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hs : s ∈ Icc (x.2 - x.1) (x.2 + x.1)
        · simp only [K, coneKer, indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
        · simp only [K, coneKer, indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
      rw [hs_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      simp_rw [mul_assoc (1 / 2) (V₁ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, mul_assoc]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) ×ˢ univ from fun h ↦ hx h.1)]
      have hzero : ∀ s : ℝ, K (s, x) = 0 := fun s ↦
        indicator_of_notMem (s := coneSet univ (fun _ ↦ 0) (fun s ↦ s)) (fun h ↦ hx h.2.1) _
      simp only [hzero, integral_zero]
  have hprod_int : IntegrableOn
      (fun x : ℝ × ℝ ↦ ((1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s) * waveOp11 φ x)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
    rw [← integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ), ← hK_slice_x]
    exact hK_int_x
  have h0_int : Integrable (fun y : ℝ ↦ (0 : ℝ) * partialTime φ (0, y)) volume := by
    simp only [zero_mul]; exact integrable_zero _ _ _
  have hφ0_supp : HasCompactSupport (fun y : ℝ ↦ φ (0, y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun y hy ↦ by_contra fun hnot ↦ hy ?_
    exact image_eq_zero_of_notMem_tsupport
      (hR (0, y) (Or.inr (not_le.mp fun hle ↦ hnot (abs_le.mp hle))))
  have hV₁_int : Integrable (fun y : ℝ ↦ V₁ y * φ (0, y)) volume :=
    (hV₁.mul (hφ.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (hφ0_supp.mul_left)
  refine ⟨hprod_int, h0_int, hV₁_int, ?_⟩
  rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), ← hK_slice_x]
  have hK_eq' : (∫ x : ℝ × ℝ, ∫ s : ℝ, K (s, x)) = ∫ s : ℝ, V₁ s * φ (0, s) := by
    dsimp only [K]
    rw [hK_eq, Measure.restrict_univ]
    exact integral_congr_ae (.of_forall fun s ↦ by ring)
  rw [hK_eq']
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, sub_self]

/-- For arbitrary continuous initial data `V₀, V₁ : ℝ → ℝ`, the d'Alembert radiation field
`freeWave V₀ V₁` is a weak solution of the homogeneous `(1+1)`-dimensional wave Cauchy problem
with initial displacement `V₀` and initial velocity `V₁`. -/
theorem freeWave_isHomogeneousWaveCauchySolution {V₀ V₁ : ℝ → ℝ} (hV₀ : Continuous V₀)
    (hV₁ : Continuous V₁) :
    IsHomogeneousWaveCauchySolution (freeWave V₀ V₁) V₀ V₁ := by
  convert (half_add_sub_isHomogeneousWaveCauchySolution hV₀).add
    (half_intervalIntegral_isHomogeneousWaveCauchySolution hV₁) using 1
  · exact funext (freeWave_def V₀ V₁)
  · simp only [add_zero]
  · simp only [zero_add]

/-- Along any `C^1` proper-time worldline `z` (`IsProperTimeWorldline z`), the retarded Duhamel
field `sourceWave a (worldlineSpace z)` is a weak solution of the point-source
`(1+1)`-dimensional wave Cauchy problem with zero initial data. -/
theorem sourceWave_isPointSourceWaveCauchySolution {a : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) :
    IsPointSourceWaveCauchySolution a z (sourceWave a (worldlineSpace z)) 0 0 := by
  let Q : ℝ → ℝ := worldlineSpace z
  obtain ⟨hz_cd, hz0, hz_vel⟩ := (isProperTimeWorldline_iff z).mp hz
  have hinv_cont : ContinuousOn (properTimeOfCoord z) (Ici 0) :=
    Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε, hε, fun y hy hdist ↦ by
      rw [Real.dist_eq] at hdist ⊢
      exact (abs_properTimeOfCoord_sub_le hz hx hy).trans_lt hdist⟩
  have hτ_clamp_cont : Continuous (fun r : ℝ ↦ properTimeOfCoord z (max r 0)) :=
    hinv_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  let Q_ext : ℝ → ℝ := fun r ↦ (z (properTimeOfCoord z (max r 0))).2
  let g_ext : ℝ → ℝ := fun r ↦ (a / 2) * ((deriv z (properTimeOfCoord z (max r 0))).1)⁻¹
  have hQ_ext_cont : Continuous Q_ext := hz_cd.continuous.snd.comp hτ_clamp_cont
  have hg_ext_cont : Continuous g_ext := by
    have hfd : Continuous fun τ : ℝ ↦ fderiv ℝ z τ 1 :=
      (hz_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdz_cont : Continuous (deriv z) := by
      simpa only [fderiv_apply_one_eq_deriv] using hfd
    refine continuous_const.mul ((hdz_cont.fst.comp hτ_clamp_cont).inv₀ fun r ↦ ?_)
    exact (hz_vel _ (properTimeOfCoord_nonneg hz (le_max_right r 0))).1.ne'
  have hpos_spec : ∀ r : ℝ, 0 < r →
      0 < properTimeOfCoord z r ∧ Q_ext r = Q r ∧
        Real.sqrt (1 - deriv Q r ^ 2) = ((deriv z (properTimeOfCoord z r)).1)⁻¹ ∧
        g_ext r = (a / 2) * Real.sqrt (1 - deriv Q r ^ 2) := fun r hr ↦ by
    let τ := properTimeOfCoord z r
    have hτ_nn : 0 ≤ τ := properTimeOfCoord_nonneg hz hr.le
    have hzτ1 : (z τ).1 = r := worldline_fst_properTimeOfCoord hz hr.le
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nn fun h0 ↦ hr.ne' (by rw [← hzτ1, ← h0, hz0])
    have hdQ : deriv Q r = (deriv z τ).2 / (deriv z τ).1 := by
      have hd := hasDerivAt_worldlineSpace hz hτ_pos
      rw [hzτ1] at hd; exact hd.deriv
    obtain ⟨hu0_pos, hnorm⟩ := hz_vel τ hτ_nn
    have hsqrt : Real.sqrt (1 - deriv Q r ^ 2) = ((deriv z τ).1)⁻¹ := by
      rw [hdQ, Real.sqrt_eq_iff_eq_sq (by
          rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos hu0_pos)]; linarith)
        (inv_nonneg.mpr hu0_pos.le), inv_pow]
      field_simp [hu0_pos.ne']; linarith
    exact ⟨hτ_pos, by simp only [Q_ext, Q, worldlineSpace_def, max_eq_left hr.le],
      hsqrt, by simp only [g_ext, max_eq_left hr.le, hsqrt, τ]⟩
  have hworldline_int : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IntegrableOn (fun τ : ℝ ↦ φ (z τ)) (Ioi (0 : ℝ)) volume := fun φ hφ hsupp ↦ by
    obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
    have hind_int : IntegrableOn ((Icc (0 : ℝ) R).indicator fun τ ↦ φ (z τ)) (Ioi 0) volume :=
      (((hφ.continuous.comp hz_cd.continuous).integrableOn_Icc).integrable_indicator
        measurableSet_Icc).integrableOn
    refine hind_int.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    by_cases hle : τ ≤ R
    · exact indicator_of_mem (s := Icc (0 : ℝ) R) ⟨hτ.out.le, hle⟩ _
    · rw [indicator_of_notMem (s := Icc (0 : ℝ) R) (fun h ↦ hle h.2)]
      have hzt : R < |(z τ).1| :=
        (lt_of_not_ge hle).trans_le ((le_worldline_fst hz hτ.out.le).trans (le_abs_self _))
      exact (image_eq_zero_of_notMem_tsupport (hR (z τ) (Or.inl hzt))).symm
  refine ⟨hworldline_int, fun y ↦ sourceWave_zero_fst a Q y, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := exists_radius_notMem_tsupport hsupp
  let K := coneKer (Ioi (0 : ℝ)) (fun r ↦ r) Q_ext g_ext φ
  obtain ⟨hK_int_x, hK_eq⟩ := integrable_and_integral_coneKer (t₀ := fun r ↦ r)
    (c := Q_ext) (w := g_ext) measurableSet_Ioi
    (isCompact_Icc (a := 0) (b := R)) (fun _ hr ↦ hr.out.le)
    continuous_id' hQ_ext_cont hg_ext_cont hφ hsupp
    fun p hp0 hp1 _ hx_ts ↦ by
      have ht_le : p.2.1 ≤ R := (le_abs_self p.2.1).trans
        (le_of_not_gt fun h1 ↦ hR p.2 (Or.inl h1) hx_ts)
      exact ⟨hp0.out.le, hp1.le.trans ht_le⟩
  have hK_slice_x : (fun x : ℝ × ℝ ↦ ∫ r : ℝ, K (r, x)) =
      (Ioi (0 : ℝ) ×ˢ univ).indicator fun z ↦ sourceWave a Q z * waveOp11 φ z := by
    ext x
    by_cases hx : 0 < x.1
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hx, trivial⟩), sourceWave_def]
      have hr_eq : (fun r : ℝ ↦ K (r, x)) =
          (Ioo (0 : ℝ) x.1).indicator fun r ↦
            ((a / 2) * Real.sqrt (1 - deriv Q r ^ 2) *
              (Icc (x.2 - (x.1 - r)) (x.2 + (x.1 - r))).indicator (fun _ ↦ (1 : ℝ)) (Q r)) *
              waveOp11 φ x := by
        ext r
        by_cases hr : r ∈ Ioo (0 : ℝ) x.1
        · obtain ⟨_, hQr, _, hgr⟩ := hpos_spec r hr.1
          rw [indicator_of_mem hr]
          have hmem : (r, x) ∈ coneSet (Ioi (0 : ℝ)) (fun r ↦ r) Q_ext ↔
              Q r ∈ Icc (x.2 - (x.1 - r)) (x.2 + (x.1 - r)) := by
            simp only [coneSet, mem_ofPred_eq, mem_Ioi, hr.1, hr.2, true_and, hQr, abs_le, mem_Icc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          by_cases hQ_in : Q r ∈ Icc (x.2 - (x.1 - r)) (x.2 + (x.1 - r))
          · simp only [K, coneKer, indicator_of_mem (hmem.mpr hQ_in), indicator_of_mem hQ_in,
              hgr, mul_one]
          · simp only [K, coneKer, indicator_of_notMem (mt hmem.mp hQ_in),
              indicator_of_notMem hQ_in, mul_zero, zero_mul]
        · have hnotS : (r, x) ∉ coneSet (Ioi (0 : ℝ)) (fun r ↦ r) Q_ext := fun h ↦ hr ⟨h.1, h.2.1⟩
          simp only [K, coneKer, indicator_of_notMem hnotS, indicator_of_notMem hr]
      rw [hr_eq, integral_indicator measurableSet_Ioo, integral_mul_const,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) ×ˢ univ from fun h ↦ hx h.1)]
      have hzero : ∀ r : ℝ, K (r, x) = 0 := fun r ↦
        indicator_of_notMem (s := coneSet (Ioi (0 : ℝ)) (fun r ↦ r) Q_ext)
          (fun h ↦ hx (h.1.out.trans h.2.1)) _
      simp only [hzero, integral_zero]
  have hprod_int : IntegrableOn (fun x : ℝ × ℝ ↦ sourceWave a Q x * waveOp11 φ x)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
    rw [← integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ), ← hK_slice_x]
    exact hK_int_x
  have h0_pt : Integrable (fun y : ℝ ↦ (0 : ℝ) * partialTime φ (0, y)) volume := by
    simp only [zero_mul]; exact integrable_zero _ _ _
  have h0_φ : Integrable (fun y : ℝ ↦ (0 : ℝ) * φ (0, y)) volume := by
    simp only [zero_mul]; exact integrable_zero _ _ _
  refine ⟨hprod_int, h0_pt, h0_φ, ?_⟩
  have himg : properTimeOfCoord z '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext τ
    simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun hτ ↦ ⟨(z τ).1, ?_, properTimeOfCoord_worldline_fst hz hτ.le⟩⟩
    · rintro ⟨r, hr, rfl⟩
      exact (hpos_spec r hr).1
    · have hmono := strictMonoOn_worldline_fst hz (le_refl 0) hτ.le hτ
      dsimp only at hmono
      rwa [hz0] at hmono
  have hinj : InjOn (properTimeOfCoord z) (Ioi (0 : ℝ)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    rw [← worldline_fst_properTimeOfCoord hz hr₁.out.le,
      ← worldline_fst_properTimeOfCoord hz hr₂.out.le, heq]
  have hderiv_within : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (properTimeOfCoord z) (Real.sqrt (1 - deriv Q r ^ 2)) (Ioi 0) r :=
    fun r hr ↦ by
      obtain ⟨hτ_pos, _, hsqrt, _⟩ := hpos_spec r hr
      have hd := hasDerivAt_properTimeOfCoord hz hτ_pos
      rw [worldline_fst_properTimeOfCoord hz hr.out.le, ← hsqrt] at hd
      exact hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_within hinj
    (fun τ : ℝ ↦ φ (z τ))
  rw [himg] at hcov
  have hcov' : (∫ τ in Ioi (0 : ℝ), φ (z τ)) =
      ∫ r in Ioi (0 : ℝ), Real.sqrt (1 - deriv Q r ^ 2) * φ (r, Q r) := by
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hz_eq : z (properTimeOfCoord z r) = (r, Q r) :=
      Prod.ext (worldline_fst_properTimeOfCoord hz hr.out.le) rfl
    rw [abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul, hz_eq]
  have hK_eq' : (∫ x : ℝ × ℝ, ∫ r : ℝ, K (r, x)) =
      a * ∫ r in Ioi (0 : ℝ), Real.sqrt (1 - deriv Q r ^ 2) * φ (r, Q r) := by
    dsimp only [K]
    rw [hK_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    obtain ⟨_, hQr, _, hgr⟩ := hpos_spec r hr
    rw [hQr, hgr]
    ring
  rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), ← hK_slice_x,
    hK_eq', ← hcov']
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, sub_zero]

/-- For arbitrary continuous radiation data `V₀, V₁ : ℝ → ℝ` and any `C^1` proper-time worldline
`z` (`IsProperTimeWorldline z`), the decomposed joint field `jointField a V₀ V₁ (worldlineSpace z)`
is a weak solution of the point-source `(1+1)`-dimensional wave Cauchy problem
with initial displacement `y ↦ -(a / 2) * |y| + V₀ y` and initial velocity `V₁`. -/
theorem jointField_isPointSourceWaveCauchySolution {a : ℝ} {V₀ V₁ : ℝ → ℝ}
    {z : ℝ → ℝ × ℝ} (hV₀ : Continuous V₀) (hV₁ : Continuous V₁)
    (hz : IsProperTimeWorldline z) :
    IsPointSourceWaveCauchySolution a z (jointField a V₀ V₁ (worldlineSpace z))
      (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ := by
  have hfree := (isHomogeneousWaveCauchySolution_iff _ _ _).mp
    (freeWave_isHomogeneousWaveCauchySolution hV₀ hV₁)
  have hstat := (isHomogeneousWaveCauchySolution_iff _ _ _).mp
    (statWave_isHomogeneousWaveCauchySolution a)
  obtain ⟨hw_int, hsrc⟩ := (isPointSourceWaveCauchySolution_iff _ _ _ _ _).mp
    (sourceWave_isPointSourceWaveCauchySolution (a := a) hz)
  refine ⟨hw_int, ?_⟩
  convert (hfree.add hstat).add hsrc using 1
  · exact funext (jointField_def a V₀ V₁ (worldlineSpace z))
  · ext y; simp only [Pi.add_apply, Pi.zero_apply]; ring
  · ext y; simp only [Pi.add_apply, Pi.zero_apply]; ring
  · ext φ; simp only [Pi.add_apply, Pi.zero_apply, zero_add]

end Existence

/-! ### 3. Backward Duhamel Solvability, Global Uniqueness, and Non-Vacuity Witness -/

section Uniqueness

private lemma intervalIntegral_eq_zero_of_forall {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) h, intervalIntegral.integral_zero]

private lemma waveOp11_congr_nhds {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    waveOp11 f x = waveOp11 g x := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp h
  have hpt : partialTime f =ᶠ[𝓝 x] partialTime g := by
    filter_upwards [hU_open.mem_nhds hxU] with z hz
    have hev : (fun t ↦ f (t, z.2)) =ᶠ[𝓝 z.1] fun t ↦ g (t, z.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually_mem
        (hU_open.mem_nhds hz)] with t ht
      exact hU_sub ht
    rw [partialTime_def, partialTime_def, hev.deriv_eq]
  have hps : partialSpace f =ᶠ[𝓝 x] partialSpace g := by
    filter_upwards [hU_open.mem_nhds hxU] with z hz
    have hev : (fun y ↦ f (z.1, y)) =ᶠ[𝓝 z.2] fun y ↦ g (z.1, y) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (hU_open.mem_nhds hz)] with y hy
      exact hU_sub hy
    rw [partialSpace_def, partialSpace_def, hev.deriv_eq]
  have hpt2 : (fun t ↦ partialTime f (t, x.2)) =ᶠ[𝓝 x.1] fun t ↦ partialTime g (t, x.2) :=
    hpt.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hps2 : (fun y ↦ partialSpace f (x.1, y)) =ᶠ[𝓝 x.2] fun y ↦ partialSpace g (x.1, y) :=
    hps.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [waveOp11_def, waveOp11_def, hpt2.deriv_eq, hps2.deriv_eq]

private lemma partialTime_parametric_intervalIntegral {F : (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : ℝ) (x : ℝ × ℝ) :
    partialTime (fun z ↦ ∫ s in a..b, F (z, s)) x =
      ∫ s in a..b, partialTime (fun z ↦ F (z, s)) x := by
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F ((p.1, x.2), p.2)) :=
    (hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).of_le (by simp)
  rw [partialTime_def, (hasDerivAt_parametric_intervalIntegral hg a b x.1).deriv]
  rfl

private lemma partialSpace_parametric_intervalIntegral {F : (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : ℝ) (x : ℝ × ℝ) :
    partialSpace (fun z ↦ ∫ s in a..b, F (z, s)) x =
      ∫ s in a..b, partialSpace (fun z ↦ F (z, s)) x := by
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F ((x.1, p.1), p.2)) :=
    (hF.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp)
  rw [partialSpace_def, (hasDerivAt_parametric_intervalIntegral hg a b x.2).deriv]
  rfl

/-- Backward Duhamel solvability on `[0, ∞) × ℝ`: for every smooth compactly supported test
function `ψ : ℝ × ℝ → ℝ`, there exists a smooth compactly supported test function
`φ : ℝ × ℝ → ℝ` such that `□ φ(x) = ψ(x)` for every `x ∈ [0, ∞) × ℝ`. -/
theorem exists_contDiff_hasCompactSupport_waveOp11_eqOn {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : HasCompactSupport ψ) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ, waveOp11 φ x = ψ x := by
  obtain ⟨M, _, hM⟩ := exists_radius_notMem_tsupport hsupp
  let L : ℝ := M + 3
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let ker : (ℝ × ℝ → ℝ) → ((ℝ × ℝ) × ℝ) × ℝ → ℝ :=
    fun f p ↦ p.1.2 * f (p.1.1.1 + p.1.2, p.1.1.2 + p.1.2 * p.2)
  have hker_cd : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (ker f) :=
    fun hf ↦
      (contDiff_snd.comp contDiff_fst).mul
        (hf.comp (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
          (contDiff_snd.comp contDiff_fst)).prodMk
          ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
            ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))))
  let innerInt : (ℝ × ℝ → ℝ) → (ℝ × ℝ) × ℝ → ℝ :=
    fun f q ↦ ∫ u in (-1 : ℝ)..1, ker f (q, u)
  have hinner_cd : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) (innerInt f) :=
    fun hf ↦ ContDiff.parametric_intervalIntegral (μ := volume) (hker_cd hf)
  let outerInt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
    fun f x ↦ ∫ r in (0 : ℝ)..L, innerInt f (x, r)
  have houter_cd : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) (outerInt f) :=
    fun hf ↦ ContDiff.parametric_intervalIntegral (μ := volume) (hinner_cd hf)
  have hpt_ker : ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r u : ℝ) (x : ℝ × ℝ),
      partialTime (fun z ↦ ker f ((z, r), u)) x = ker (partialTime f) ((x, r), u) :=
    fun hf r u x ↦ by
      have hγ : HasDerivAt (fun t : ℝ ↦ (t + r, x.2 + r * u)) (1, 0) x.1 :=
        ((hasDerivAt_id x.1).add_const r).prodMk (hasDerivAt_const x.1 (x.2 + r * u))
      rw [partialTime_def, ((hasDerivAt_partial_comp hf hγ).const_mul r).deriv]
      simp only [ker]; ring
  have hps_ker : ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r u : ℝ) (x : ℝ × ℝ),
      partialSpace (fun z ↦ ker f ((z, r), u)) x = ker (partialSpace f) ((x, r), u) :=
    fun hf r u x ↦ by
      have hγ : HasDerivAt (fun y : ℝ ↦ (x.1 + r, y + r * u)) (0, 1) x.2 :=
        (hasDerivAt_const x.2 (x.1 + r)).prodMk ((hasDerivAt_id x.2).add_const (r * u))
      rw [partialSpace_def, ((hasDerivAt_partial_comp hf hγ).const_mul r).deriv]
      simp only [ker]; ring
  have hpt_outer : ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      partialTime (outerInt f) = outerInt (partialTime f) := fun {f} hf ↦ funext fun x ↦ by
    rw [partialTime_parametric_intervalIntegral (hinner_cd hf)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ ker f ((p.1, r), p.2)) :=
      (hker_cd hf).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [show (fun z ↦ innerInt f (z, r)) = fun z ↦ ∫ u in (-1 : ℝ)..1, ker f ((z, r), u) from rfl,
      partialTime_parametric_intervalIntegral hq]
    exact intervalIntegral.integral_congr fun u _ ↦ hpt_ker hf r u x
  have hps_outer : ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      partialSpace (outerInt f) = outerInt (partialSpace f) := fun {f} hf ↦ funext fun x ↦ by
    rw [partialSpace_parametric_intervalIntegral (hinner_cd hf)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ ker f ((p.1, r), p.2)) :=
      (hker_cd hf).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [show (fun z ↦ innerInt f (z, r)) = fun z ↦ ∫ u in (-1 : ℝ)..1, ker f ((z, r), u) from rfl,
      partialSpace_parametric_intervalIntegral hq]
    exact intervalIntegral.integral_congr fun u _ ↦ hps_ker hf r u x
  let φ₀ : ℝ × ℝ → ℝ := fun x ↦ (1 / 2) * outerInt ψ x
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + 2)
  let φ : ℝ × ℝ → ℝ := fun x ↦ χ x.1 * φ₀ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)).mul
      (contDiff_const.mul (houter_cd hψ))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -2) (b := M)).prod
        (isCompact_Icc (a := -(M + L)) (b := M + L)))
      fun x hx ↦ by_contra fun hnot ↦ hx ?_
    by_cases ht_lo : x.1 < -2
    · have hχ0 : χ x.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [φ, hχ0, zero_mul]
    · push Not at ht_lo
      have hφ₀_zero : φ₀ x = 0 := by
        simp only [φ₀, outerInt, innerInt, ker]
        suffices h0 : (∫ r in (0 : ℝ)..L, ∫ u in (-1 : ℝ)..1,
            r * ψ (x.1 + r, x.2 + r * u)) = 0 by rw [h0, mul_zero]
        refine intervalIntegral_eq_zero_of_forall fun r hr ↦ ?_
        rw [uIcc_of_le hL_pos.le] at hr
        refine intervalIntegral_eq_zero_of_forall fun u hu ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        have hψ0 : ψ (x.1 + r, x.2 + r * u) = 0 := by
          refine image_eq_zero_of_notMem_tsupport (hM _ ?_)
          by_cases ht_hi : M < x.1
          · exact Or.inl ((by linarith [hr.1] : M < x.1 + r).trans_le (le_abs_self _))
          · push Not at ht_hi
            have hy_gt : M + L < |x.2| :=
              not_le.mp fun hle ↦ hnot ⟨⟨ht_lo, ht_hi⟩, abs_le.mp hle⟩
            have hru_le : |r * u| ≤ L := by
              rw [abs_mul, abs_of_nonneg hr.1]
              calc
                r * |u| ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hu) hr.1
                _ ≤ L := by linarith [hr.2]
            have htri := abs_add_le (x.2 + r * u) (-(r * u))
            rw [add_neg_cancel_right, abs_neg] at htri
            exact Or.inr (by linarith)
        rw [hψ0, mul_zero]
      simp only [φ, hφ₀_zero, mul_zero]
  refine ⟨φ, hφ_cd, hφ_supp, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x.1 := hx.1
  have hev : φ =ᶠ[𝓝 x] φ₀ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (by linarith : (-1 : ℝ) < x.1)] with z hz
    change (-1 : ℝ) < z.1 at hz
    have hχ1 : χ z.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [φ, hχ1, one_mul]
  rw [waveOp11_congr_nhds hev, waveOp11_eq_partial]
  have hpt_cmul : ∀ (c : ℝ) (f : ℝ × ℝ → ℝ),
      partialTime (fun z ↦ c * f z) = fun z ↦ c * partialTime f z :=
    fun c f ↦ funext fun z ↦ by simp only [partialTime_def, deriv_const_mul_field]
  have hps_cmul : ∀ (c : ℝ) (f : ℝ × ℝ → ℝ),
      partialSpace (fun z ↦ c * f z) = fun z ↦ c * partialSpace f z :=
    fun c f ↦ funext fun z ↦ by simp only [partialSpace_def, deriv_const_mul_field]
  simp only [φ₀, hpt_cmul, hps_cmul, hpt_outer hψ, hpt_outer (contDiff_top_partialTime hψ),
    hps_outer hψ, hps_outer (contDiff_top_partialSpace hψ), ← mul_sub]
  have houter_sub : outerInt (partialTime (partialTime ψ)) x -
      outerInt (partialSpace (partialSpace ψ)) x = outerInt (waveOp11 ψ) x := by
    have hint1 : IntervalIntegrable
        (fun r ↦ innerInt (partialTime (partialTime ψ)) (x, r)) volume 0 L :=
      ((hinner_cd (contDiff_top_partialTime (contDiff_top_partialTime hψ))).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L
    have hint2 : IntervalIntegrable
        (fun r ↦ innerInt (partialSpace (partialSpace ψ)) (x, r)) volume 0 L :=
      ((hinner_cd (contDiff_top_partialSpace (contDiff_top_partialSpace hψ))).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L
    dsimp only [outerInt]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hi1 : IntervalIntegrable
        (fun u ↦ ker (partialTime (partialTime ψ)) ((x, r), u)) volume (-1) 1 :=
      ((hker_cd (contDiff_top_partialTime (contDiff_top_partialTime hψ))).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable
        (fun u ↦ ker (partialSpace (partialSpace ψ)) ((x, r), u)) volume (-1) 1 :=
      ((hker_cd (contDiff_top_partialSpace (contDiff_top_partialSpace hψ))).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1
    dsimp only [innerInt]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ker, waveOp11_eq_partial, mul_sub]
  rw [houter_sub]
  have houter_eq : outerInt (waveOp11 ψ) x =
      ∫ w in Set.Ioi x.1, ∫ ξ in (x.2 - (w - x.1))..(x.2 + (w - x.1)), waveOp11 ψ (w, ξ) := by
    have hinner_resc : ∀ r : ℝ, innerInt (waveOp11 ψ) (x, r) =
        ∫ ξ in (x.2 - r)..(x.2 + r), waveOp11 ψ (x.1 + r, ξ) := fun r ↦ by
      have h1 := intervalIntegral.smul_integral_comp_add_mul
        (f := fun ξ ↦ waveOp11 ψ (x.1 + r, ξ)) (a := -1) (b := 1) r x.2
      simp only [mul_neg_one, mul_one, ← sub_eq_add_neg, smul_eq_mul,
        ← intervalIntegral.integral_const_mul] at h1
      exact h1
    simp only [outerInt, hinner_resc]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun w ↦ ∫ ξ in (x.2 - (w - x.1))..(x.2 + (w - x.1)), waveOp11 ψ (w, ξ))
      (a := 0) (b := L) x.1
    simp only [add_zero, add_sub_cancel_left] at hshift
    rw [hshift, intervalIntegral.integral_of_le (by linarith [hL_pos] : x.1 ≤ x.1 + L)]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun w hw ↦ hw.1) fun w hw ↦ ?_
    have hw_gt : x.1 + L < w := not_le.mp fun hle ↦ hw.2 ⟨hw.1, hle⟩
    have hw_M : M < |w| :=
      (by dsimp [L] at hw_gt; linarith : M < w).trans_le (le_abs_self w)
    refine intervalIntegral_eq_zero_of_forall fun ξ _ ↦ ?_
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hM (w, ξ) (Or.inl hw_M) (tsupport_waveOp11_subset ψ h)
  rw [houter_eq, half_integral_Ioi_waveOp11 hψ hsupp x.1 x.2]

/-- Global uniqueness on `[0, ∞) × ℝ` for continuous weak solutions of the `(1+1)`-dimensional
wave Cauchy problem sharing the same initial data `(U₀, V₁)` and source functional `S`. -/
theorem eqOn_of_isWeakWaveCauchySolution {U₁ U₂ : ℝ × ℝ → ℝ} {U₀ V₁ : ℝ → ℝ}
    {S : (ℝ × ℝ → ℝ) → ℝ} (hcont₁ : ContinuousOn U₁ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hcont₂ : ContinuousOn U₂ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (h₁ : IsWeakWaveCauchySolution U₁ U₀ V₁ S)
    (h₂ : IsWeakWaveCauchySolution U₂ U₀ V₁ S) :
    Set.EqOn U₁ U₂ (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  let D : ℝ × ℝ → ℝ := U₁ - U₂
  have hD_cont : ContinuousOn D (Ici (0 : ℝ) ×ˢ univ) := hcont₁.sub hcont₂
  have hD_sol : IsWeakWaveCauchySolution D 0 0 0 := by
    simpa only [D, sub_self] using h₁.sub h₂
  intro x₀ hx₀
  suffices hD0 : D x₀ = 0 by exact sub_eq_zero.mp hD0
  by_contra hne
  have ht₀_pos : 0 < x₀.1 := lt_of_le_of_ne hx₀.1 fun h0 ↦ hne (by
    have hinit := hD_sol.1 x₀.2
    rw [← Prod.eta x₀, ← h0]
    exact hinit)
  let s : ℝ := if 0 < D x₀ then 1 else -1
  have hsD_pos : 0 < s * D x₀ := by
    dsimp [s]
    split_ifs with hp
    · linarith
    · have hneg : D x₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      linarith
  have hnhds : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 x₀ :=
    Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀_pos, trivial⟩)
      (prod_mono_left Ioi_subset_Ici_self)
  obtain ⟨δ₁, hδ₁, hball_pos⟩ :=
    Metric.continuousAt_iff.mp ((continuousAt_const (y := s)).fun_mul (hD_cont.continuousAt hnhds))
      (s * D x₀ / 2) (half_pos hsD_pos)
  let δ : ℝ := min (x₀.1 / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (half_pos ht₀_pos) (half_pos hδ₁)
  let b₁ : ContDiffBump x₀.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let b₂ : ContDiffBump x₀.2 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ψ : ℝ × ℝ → ℝ := fun x ↦ b₁ x.1 * b₂ x.2
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd)
  let B : Set (ℝ × ℝ) := closedBall x₀.1 δ ×ˢ closedBall x₀.2 δ
  have hB_comp : IsCompact B := (isCompact_closedBall x₀.1 δ).prod (isCompact_closedBall x₀.2 δ)
  have hB_pos_time : ∀ x ∈ B, 0 < x.1 := fun x hx ↦ by
    have h1 : |x.1 - x₀.1| ≤ x₀.1 / 2 := (mem_closedBall.mp hx.1).trans (min_le_left _ _)
    linarith [(abs_le.mp h1).1]
  have hB_sD_nonneg : ∀ x ∈ B, 0 ≤ s * D x := fun x hx ↦ by
    have hδ_lt : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
    have hdist : dist x x₀ < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_closedBall.mp hx.1).trans_lt hδ_lt, (mem_closedBall.mp hx.2).trans_lt hδ_lt⟩
    have hlt := hball_pos hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hψ_zero : ∀ x : ℝ × ℝ, x ∉ B → ψ x = 0 := fun x hx ↦ by
    by_contra hψ_ne
    have hx₁ : x.1 ∈ ball x₀.1 δ := by
      have hm : x.1 ∈ Function.support b₁ := left_ne_zero_of_mul hψ_ne
      rwa [b₁.support_eq] at hm
    have hx₂ : x.2 ∈ ball x₀.2 δ := by
      have hm : x.2 ∈ Function.support b₂ := right_ne_zero_of_mul hψ_ne
      rwa [b₂.support_eq] at hm
    exact hx ⟨ball_subset_closedBall hx₁, ball_subset_closedBall hx₂⟩
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hB_comp fun x hx ↦
      by_contra fun hnot ↦ hx (hψ_zero x hnot)
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_eq⟩ :=
    exists_contDiff_hasCompactSupport_waveOp11_eqOn hψ_cd hψ_supp
  have h_orth := (hD_sol.2 φ hφ_cd hφ_supp).2.2.2
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, sub_zero] at h_orth
  have h_int_zero : (∫ x in Ioi (0 : ℝ) ×ˢ univ, D x * ψ x) = 0 := by
    refine Eq.trans (setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
      fun x hx ↦ ?_) h_orth
    rw [hφ_eq x ⟨hx.1.out.le, trivial⟩]
  let F : ℝ × ℝ → ℝ := (Ioi (0 : ℝ) ×ˢ univ).indicator fun x ↦ s * (D x * ψ x)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : 0 < z.1
    · have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
      have hF_on : ContinuousOn (fun x ↦ s * (D x * ψ x)) (Ioi (0 : ℝ) ×ˢ univ) :=
        continuousOn_const.mul
          ((hD_cont.mono (prod_mono_left Ioi_subset_Ici_self)).mul hψ_cd.continuous.continuousOn)
      have hev : F =ᶠ[𝓝 z] fun x ↦ s * (D x * ψ x) :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨hz, trivial⟩) fun x hx ↦ by
          simp only [F, indicator_of_mem hx]
      exact (hF_on.continuousAt (hopen.mem_nhds ⟨hz, trivial⟩)).congr_of_eventuallyEq hev
    · have hz_notB : z ∉ B := fun hzB ↦ hz (hB_pos_time z hzB)
      have hev : F =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hB_comp.isClosed.isOpen_compl.mem_nhds hz_notB] with x hx
        by_cases hx_pos : x ∈ Ioi (0 : ℝ) ×ˢ univ
        · simp only [F, indicator_of_mem hx_pos, hψ_zero x hx, mul_zero]
        · simp only [F, indicator_of_notMem hx_pos]
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hB_comp fun x hx ↦
      by_contra fun hnot ↦ hx (by
        by_cases hx_pos : x ∈ Ioi (0 : ℝ) ×ˢ univ
        · simp only [F, indicator_of_mem hx_pos, hψ_zero x hnot, mul_zero]
        · simp only [F, indicator_of_notMem hx_pos])
  have hF_nonneg : 0 ≤ F := by
    intro x
    change 0 ≤ F x
    by_cases hx_pos : x ∈ Ioi (0 : ℝ) ×ˢ univ
    · simp only [F, indicator_of_mem hx_pos]
      by_cases hxB : x ∈ B
      · rw [← mul_assoc]
        exact mul_nonneg (hB_sD_nonneg x hxB) (mul_nonneg b₁.nonneg b₂.nonneg)
      · rw [hψ_zero x hxB, mul_zero, mul_zero]
    · simp only [F, indicator_of_notMem hx_pos, le_refl]
  have hF_x₀ : F x₀ ≠ 0 := by
    have hx₀_pos : x₀ ∈ Ioi (0 : ℝ) ×ˢ univ := ⟨ht₀_pos, trivial⟩
    have hb₁_one : b₁ x₀.1 = 1 :=
      b₁.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le)
    have hb₂_one : b₂ x₀.2 = 1 :=
      b₂.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le)
    simp only [F, indicator_of_mem hx₀_pos, ψ, hb₁_one, hb₂_one, mul_one]
    exact hsD_pos.ne'
  have hpos_int : 0 < ∫ x : ℝ × ℝ, F x :=
    hF_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hF_supp hF_nonneg hF_x₀
  have hzero_int : (∫ x : ℝ × ℝ, F x) = 0 := by
    rw [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      integral_const_mul, h_int_zero, mul_zero]
  exact hpos_int.ne' hzero_int

/-- Global uniqueness on `[0, ∞) × ℝ` for continuous weak solutions of the `(1+1)`-dimensional
point-source wave Cauchy problem sharing the same charge `a`, worldline `z`, and initial data
`(U₀, V₁)`. -/
theorem eqOn_of_isPointSourceWaveCauchySolution {a : ℝ} {z : ℝ → ℝ × ℝ}
    {U₁ U₂ : ℝ × ℝ → ℝ} {U₀ V₁ : ℝ → ℝ}
    (hcont₁ : ContinuousOn U₁ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hcont₂ : ContinuousOn U₂ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (h₁ : IsPointSourceWaveCauchySolution a z U₁ U₀ V₁)
    (h₂ : IsPointSourceWaveCauchySolution a z U₂ U₀ V₁) :
    Set.EqOn U₁ U₂ (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
  eqOn_of_isWeakWaveCauchySolution hcont₁ hcont₂ h₁.2 h₂.2

/-- Non-vacuity witness on a moving relativistic worldline: for any charge `a : ℝ`, boost velocity
component `u₁ : ℝ`, and continuous radiation data `V₀, V₁ : ℝ → ℝ`, the boosted inertial worldline
`z(τ) = (√(1 + u₁²) τ, u₁ τ)` satisfies `IsProperTimeWorldline z` and `jointField` solves
the point-source `(1+1)`-dimensional wave Cauchy problem, while
`freeWave V₀ V₁ + statWave a` is continuous on `[0, ∞) × ℝ` and uniquely solves the corresponding
homogeneous Cauchy problem. -/
theorem boosted_jointField_waveCauchy_witness (a u₁ : ℝ) {V₀ V₁ : ℝ → ℝ}
    (hV₀ : Continuous V₀) (hV₁ : Continuous V₁) :
    let u₀ : ℝ := Real.sqrt (1 + u₁ ^ 2)
    let z : ℝ → ℝ × ℝ := fun τ ↦ (u₀ * τ, u₁ * τ)
    IsProperTimeWorldline z ∧
      IsPointSourceWaveCauchySolution a z (jointField a V₀ V₁ (worldlineSpace z))
        (fun y ↦ -(a / 2) * |y| + V₀ y) V₁ ∧
      ContinuousOn (freeWave V₀ V₁ + statWave a) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      IsHomogeneousWaveCauchySolution (freeWave V₀ V₁ + statWave a)
        (fun y ↦ V₀ y + -(a / 2) * |y|) (V₁ + 0) := by
  intro u₀ z
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by positivity)
  have hu₀_sq : u₀ ^ 2 - u₁ ^ 2 = 1 := by
    have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + u₁ ^ 2)
    change u₀ ^ 2 = 1 + u₁ ^ 2 at h
    linarith
  have hdz : ∀ τ : ℝ, deriv z τ = (u₀, u₁) := fun τ ↦
    (by simpa using ((hasDerivAt_id τ).const_mul u₀).prodMk ((hasDerivAt_id τ).const_mul u₁) :
      HasDerivAt z (u₀, u₁) τ).deriv
  have hz : IsProperTimeWorldline z := by
    rw [isProperTimeWorldline_iff]
    exact ⟨(contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul contDiff_id),
      by simp [z], fun τ _ ↦ by rw [hdz τ]; exact ⟨hu₀_pos, hu₀_sq⟩⟩
  have hfree_cont : Continuous (freeWave V₀ V₁) := by
    have hprim_cont : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    have heq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦
        (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
          (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) -
            ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) := funext fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
        (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
      rw [freeWave_def]
      linarith
    rw [heq]
    exact (continuous_const.mul
      ((hV₀.comp (continuous_snd.add continuous_fst)).add
        (hV₀.comp (continuous_snd.sub continuous_fst)))).add
      (continuous_const.mul
        ((hprim_cont.comp (continuous_snd.add continuous_fst)).sub
          (hprim_cont.comp (continuous_snd.sub continuous_fst))))
  have hstat_cont : Continuous (statWave a) := by
    rw [funext (statWave_def a)]
    exact continuous_const.mul
      ((continuous_snd.add continuous_fst).abs.add (continuous_snd.sub continuous_fst).abs)
  exact ⟨hz, jointField_isPointSourceWaveCauchySolution hV₀ hV₁ hz,
    (hfree_cont.add hstat_cont).continuousOn,
    (freeWave_isHomogeneousWaveCauchySolution hV₀ hV₁).add
      (statWave_isHomogeneousWaveCauchySolution a)⟩

end Uniqueness

end Papers.arxiv_2307_03149

end

end
