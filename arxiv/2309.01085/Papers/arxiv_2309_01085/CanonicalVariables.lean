/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2309_01085.KelvinWaves

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrodynamic Impulse, Mode Excitations, and Canonical Dynamical Variables

Formalization under standard Lean axioms of Section 3 (`lines 340–512`) of S. V. Talalov,
*The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*,
`arXiv:2309.01085` (`Talalov_oct24.tex`):
1. **Impulse & kernel reduction**:
   `continuumImpulse`, `lineVortexImpulse`, `filamentImpulseVec`, and `vortexMomentum`.
2. **Ring impulse, momentum variation, & Erratum 3**: `vortexMomentum_ringTangent₀`,
   `momentumVariation`, Gateaux derivative, transversality,
   `transverseComplex_momentumVariation_kelvinComplexSol`, and `𝔧_{-1} = 0`.
3. **Mode excitations** (`lines 399–478`): Case 1, Case 2
   (`\label{j_trn1}`, **Erratum 4**, `rotateAroundEy`), and Case 3 (`m ≥ 2` helical modes).
4. **Canonical oscillator variables**: `classicalVarpi`,
   `classicalChi`, circulation constraint, `|Γ|` recovery, and joint non-vacuity.

* **Erratum 3 (`\label{var_p}`, `line 389` vs `line 444`)**: `δp_x + i δp_y = -(2π ϱ₀ R² Γ)
  exp(i φ₀) 𝔧_{-1}` (`-` at `φ₀ = 0`, `+` at `φ₀ = π`); `δp = 0 ↔ 𝔧_{-1} = 0` holds for all `φ₀`.
* **Erratum 4 (`\label{j_trn1}`, `lines 441–449`)**: `paperTiltTangent` flips `e_z` sign in
  `paperTiltExpanded` and fails closure; `mkKelvinCoeffs 0 (φ : ℂ) 0` restores closure & `SO(3)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01085
open EuclideanSpace MeasureTheory TauCeti
open scoped Papers.arxiv_2309_01085

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private lemma int2pi {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable 0 (2 * Real.pi)
private lemma hasZeroMeanTangent_add_smul {f g : ℝ → Vec3} (hf : Continuous f) (hg : Continuous g)
    (hfm : HasZeroMeanTangent f) (hgm : HasZeroMeanTangent g) (ε : ℝ) :
    HasZeroMeanTangent (fun ξ ↦ f ξ + ε • g ξ) := by
  rw [hasZeroMeanTangent_iff, intervalIntegral.integral_add (int2pi hf)
    (int2pi (continuous_const.fun_smul hg)), intervalIntegral.integral_smul,
    (hasZeroMeanTangent_iff _).1 hfm, (hasZeroMeanTangent_iff _).1 hgm, smul_zero, add_zero]

/-! ### 1. Hydrodynamic impulse and closed-filament kernel reduction -/

section HydrodynamicImpulse
private lemma ext_fin3 {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption
private lemma integral_euclidCross_left {f : ℝ → Vec3} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : Vec3) :
    ∫ x in a..b, euclidCross (f x) v = euclidCross (∫ x in a..b, f x) v :=
  (LinearMap.toContinuousLinearMap (LinearMap.mk ⟨fun u ↦ euclidCross u v,
    fun x y ↦ euclidCross_add_left x y v⟩ fun (_ : ℝ) _ ↦ by simp)).intervalIntegral_comp_comm hf
private lemma integral_euclidCross_right (u : Vec3) {g : ℝ → Vec3} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, euclidCross u (g x) = euclidCross u (∫ x in a..b, g x) :=
  (LinearMap.toContinuousLinearMap (LinearMap.mk ⟨fun v ↦ euclidCross u v,
    fun x y ↦ euclidCross_add_right u x y⟩ fun (_ : ℝ) _ ↦ by simp)).intervalIntegral_comp_comm hg
private lemma continuous_euclidCross {f g : ℝ → Vec3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ euclidCross (f x) (g x)) := by
  have hc (i : Fin 3) : Continuous (fun x ↦ f x i) := (EuclideanSpace.proj i).continuous.comp hf
  have hd (i : Fin 3) : Continuous (fun x ↦ g x i) := (EuclideanSpace.proj i).continuous.comp hg
  rw [show (fun x ↦ euclidCross (f x) (g x)) = fun x ↦
      (f x 1 * g x 2 - f x 2 * g x 1) • cylEx + (f x 2 * g x 0 - f x 0 * g x 2) • cylEy +
        (f x 0 * g x 1 - f x 1 * g x 0) • cylEz by ext x i; fin_cases i <;> simp]
  exact ((((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul continuous_const |>.add
    ((((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul continuous_const)).add
    ((((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul continuous_const)
private lemma hasDerivAt_antideriv {j : ℝ → Vec3} (hj : Continuous j) (ξ : ℝ) :
    HasDerivAt (fun u ↦ ∫ η in (0 : ℝ)..u, j η) (j ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right (hj.intervalIntegrable 0 ξ)
    (hj.stronglyMeasurableAtFilter volume (nhds ξ)) hj.continuousAt
private lemma continuous_antideriv {j : ℝ → Vec3} (hj : Continuous j) :
    Continuous (fun u ↦ ∫ η in (0 : ℝ)..u, j η) :=
  Differentiable.continuous fun ξ ↦ (hasDerivAt_antideriv hj ξ).differentiableAt
private lemma integral_two_pi_congr_Ioo {f g : ℝ → Vec3}
    (h : ∀ ξ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), f ξ = g ξ) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), f ξ = ∫ ξ in (0 : ℝ)..(2 * Real.pi), g ξ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (2 * Real.pi))] with ξ hξ_ne hξ_mem
  rw [Set.uIoc_of_le (by positivity)] at hξ_mem
  exact h ξ ⟨hξ_mem.1, lt_of_le_of_ne hξ_mem.2 (Set.mem_compl_singleton_iff.mp hξ_ne)⟩
private lemma intervalIntegrable_closedCurveKernel_on_Ico {j : ℝ → Vec3} (hj : Continuous j)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun η ↦ closedCurveKernel (ξ - η) • j η) volume 0 (2 * Real.pi) := by
  have heq1 : Set.EqOn (fun η ↦ closedCurveKernel (ξ - η) • j η) 0 (Set.uIoc 0 ξ) := fun η hη ↦ by
    rw [Set.uIoc_of_le hξ.1] at hη; simp [closedCurveKernel_eq_zero_of_mem_Ico (x := ξ - η)
      ⟨by linarith [hη.2], by linarith [hη.1, hξ.2]⟩]
  have heq2 : Set.EqOn (fun η ↦ closedCurveKernel (ξ - η) • j η) (-j)
      (Set.uIoc ξ (2 * Real.pi)) := fun η hη ↦ by
    rw [Set.uIoc_of_le hξ.2.le] at hη; simp [closedCurveKernel_eq_neg_one_of_mem_Ico (x := ξ - η)
      ⟨by linarith [hξ.1, hη.2], by linarith [hη.1]⟩]
  exact ((intervalIntegrable_const (μ := volume) (c := (0 : Vec3))).congr heq1.symm).trans
    ((hj.neg.intervalIntegrable (μ := volume) ξ (2 * Real.pi)).congr heq2.symm)
private lemma intervalIntegrable_centeredCurveKernel_on_Ico {j : ℝ → Vec3} (hj : Continuous j)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun η ↦ centeredCurveKernel (ξ - η) • j η) volume 0 (2 * Real.pi) := by
  rw [show (fun η ↦ centeredCurveKernel (ξ - η) • j η) = fun η ↦
      (closedCurveKernel (ξ - η) • j η + (1 / 2 - ξ / (2 * Real.pi)) • j η) +
        (1 / (2 * Real.pi)) • (η • j η) by
    ext η i; simp only [centeredCurveKernel_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring]
  exact ((intervalIntegrable_closedCurveKernel_on_Ico hj hξ).add
    (int2pi (continuous_const.fun_smul hj))).add
    (int2pi (continuous_const.fun_smul (continuous_id.fun_smul hj)))
/-- Continuum hydrodynamic impulse `p = (ϱ₀ / 2) • ∫ r, r × w(r)`. -/
noncomputable def continuumImpulse (ϱ₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ϱ₀ / 2) • ∫ r, euclidCross r (w r)
theorem continuumImpulse_def (ϱ₀ : ℝ) (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    continuumImpulse ϱ₀ w = (ϱ₀ / 2) • ∫ r, euclidCross r (w r) := rfl
@[simp, grind =] theorem continuumImpulse_zero_density
    (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    continuumImpulse 0 w = 0 := by simp [continuumImpulse]
@[simp, grind =] theorem continuumImpulse_zero_vorticity (ϱ₀ : ℝ) :
    continuumImpulse ϱ₀ 0 = 0 := by simp [continuumImpulse]
/-- Closed-filament line-vortex impulse (`\label{vort_w}` in `\label{p_and_m_st}`). -/
noncomputable def lineVortexImpulse (ϱ₀ Γ : ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ϱ₀ * Γ / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (r ξ) (deriv r ξ)
theorem lineVortexImpulse_def (ϱ₀ Γ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lineVortexImpulse ϱ₀ Γ r =
      (ϱ₀ * Γ / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (r ξ) (deriv r ξ) := rfl
@[simp, grind =] theorem lineVortexImpulse_zero_density (Γ : ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lineVortexImpulse 0 Γ r = 0 := by simp [lineVortexImpulse]
@[simp, grind =] theorem lineVortexImpulse_zero_circulation (ϱ₀ : ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lineVortexImpulse ϱ₀ 0 r = 0 := by simp [lineVortexImpulse]
/-- Dimensionless double-integral filament impulse `f` (`line 369`). -/
noncomputable def filamentImpulseVec (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
    ∫ η in (0 : ℝ)..(2 * Real.pi), closedCurveKernel (ξ - η) • euclidCross (j η) (j ξ)
theorem filamentImpulseVec_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentImpulseVec j = (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ∫ η in (0 : ℝ)..(2 * Real.pi), closedCurveKernel (ξ - η) • euclidCross (j η) (j ξ) := rfl
@[simp, grind =] theorem filamentImpulseVec_zero : filamentImpulseVec 0 = 0 := by
  simp [filamentImpulseVec]
/-- Canonical vortex momentum `p = (ϱ₀ R² Γ) • filamentImpulseVec j`. -/
noncomputable def vortexMomentum (ϱ₀ R Γ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (ϱ₀ * R ^ 2 * Γ) • filamentImpulseVec j
theorem vortexMomentum_def (ϱ₀ R Γ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    vortexMomentum ϱ₀ R Γ j = (ϱ₀ * R ^ 2 * Γ) • filamentImpulseVec j := rfl
@[simp, grind =] theorem vortexMomentum_zero_density (R Γ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) : vortexMomentum 0 R Γ j = 0 := by simp [vortexMomentum]
@[simp, grind =] theorem vortexMomentum_zero_radius (ϱ₀ Γ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) : vortexMomentum ϱ₀ 0 Γ j = 0 := by simp [vortexMomentum]
@[simp, grind =] theorem vortexMomentum_zero_circulation (ϱ₀ R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) : vortexMomentum ϱ₀ R 0 j = 0 := by simp [vortexMomentum]
/-- Single-antiderivative representation of `filamentImpulseVec` for continuous zero-mean `j`. -/
theorem filamentImpulseVec_eq_antideriv {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    filamentImpulseVec j = (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      euclidCross (∫ η in (0 : ℝ)..ξ, j η) (j ξ) := by
  rw [filamentImpulseVec_def]; congr 1; refine integral_two_pi_congr_Ioo fun ξ hξ ↦ ?_
  have hpull := integral_euclidCross_left
    (intervalIntegrable_closedCurveKernel_on_Ico hj ⟨hξ.1.le, hξ.2⟩) (j ξ)
  have hcurve := closedCurveFromTangent_eq_antideriv_on_Ico 0 1 hj hmean ⟨hξ.1.le, hξ.2⟩
  simp only [euclidCross_smul_left] at hpull
  simp only [closedCurveFromTangent_def, smul_zero, zero_add] at hcurve; rw [hpull, hcurve]
/-- Invariance of `filamentImpulseVec` under `centeredCurveKernel` for zero-mean `j`. -/
theorem filamentImpulseVec_eq_centeredKernel {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    filamentImpulseVec j = (1 / 2 : ℝ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ∫ η in (0 : ℝ)..(2 * Real.pi), centeredCurveKernel (ξ - η) • euclidCross (j η) (j ξ) := by
  let shift : Vec3 := (1 / (2 * Real.pi)) • ∫ η in (0 : ℝ)..(2 * Real.pi), η • j η
  have hcongr := integral_two_pi_congr_Ioo (f := fun ξ ↦ ∫ η in (0 : ℝ)..(2 * Real.pi),
      centeredCurveKernel (ξ - η) • euclidCross (j η) (j ξ))
    (g := fun ξ ↦ euclidCross (∫ η in (0 : ℝ)..ξ, j η) (j ξ) + euclidCross shift (j ξ))
    fun ξ hξ ↦ by
      have hpull := integral_euclidCross_left
        (intervalIntegrable_centeredCurveKernel_on_Ico hj ⟨hξ.1.le, hξ.2⟩) (j ξ)
      have hcent := centeredCurveFromTangent_eq_closed_add_shift 0 1 hj hmean ξ
      have hclosed := closedCurveFromTangent_eq_antideriv_on_Ico 0 1 hj hmean ⟨hξ.1.le, hξ.2⟩
      simp only [euclidCross_smul_left] at hpull
      simp only [centeredCurveFromTangent_def, hclosed, smul_zero, zero_add] at hcent
      rw [hpull, hcent, euclidCross_add_left]
  rw [filamentImpulseVec_eq_antideriv hj hmean, hcongr, intervalIntegral.integral_add
      (int2pi (continuous_euclidCross (continuous_antideriv hj) hj))
      (int2pi (continuous_euclidCross continuous_const hj)),
    integral_euclidCross_right shift (int2pi hj), (hasZeroMeanTangent_iff j).1 hmean,
    euclidCross_zero_right, add_zero]
/-- Derivation of `\label{impuls_def}` (`lines 362–369`): for continuous zero-mean `j`, `R ≠ 0`,
and any `q`, `lineVortexImpulse ϱ₀ Γ (R • closedCurveFromTangent q R j ·) = vortexMomentum`. -/
theorem lineVortexImpulse_closedCurveFromTangent_eq_vortexMomentum (ϱ₀ Γ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : R ≠ 0) {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    lineVortexImpulse ϱ₀ Γ (fun ξ ↦ R • closedCurveFromTangent q R j ξ) =
      vortexMomentum ϱ₀ R Γ j := by
  let r : ℝ → Vec3 := fun ξ ↦ R • closedCurveFromTangent q R j ξ
  have hcongr := integral_two_pi_congr_Ioo (f := fun ξ ↦ euclidCross (r ξ) (deriv r ξ))
    (g := fun ξ ↦ R • euclidCross q (j ξ) + R ^ 2 • euclidCross (∫ η in (0 : ℝ)..ξ, j η) (j ξ))
    fun ξ hξ_oo ↦ by
      have hev : r =ᶠ[nhds ξ] fun u ↦ q + R • ∫ η in (0 : ℝ)..u, j η := by
        filter_upwards [isOpen_Ioo.mem_nhds hξ_oo] with u hu
        simp only [r, closedCurveFromTangent_eq_antideriv_on_Ico q R hj hmean ⟨hu.1.le, hu.2⟩,
          smul_add, smul_smul, mul_one_div_cancel hR, one_smul]
      have hder : HasDerivAt r (R • j ξ) ξ :=
        (((hasDerivAt_antideriv hj ξ).const_smul R).const_add q).congr_of_eventuallyEq hev
      rw [hev.eq_of_nhds, hder.deriv, euclidCross_add_left, euclidCross_smul_right,
        euclidCross_smul_left, euclidCross_smul_right, smul_smul, ← sq]
  rw [lineVortexImpulse_def, vortexMomentum_def, filamentImpulseVec_eq_antideriv hj hmean,
    hcongr, intervalIntegral.integral_add
      (int2pi (continuous_const.fun_smul (continuous_euclidCross continuous_const hj)))
      (int2pi (continuous_const.fun_smul (continuous_euclidCross (continuous_antideriv hj) hj))),
    intervalIntegral.integral_smul, integral_euclidCross_right q (int2pi hj),
    (hasZeroMeanTangent_iff j).1 hmean, euclidCross_zero_right, smul_zero, zero_add,
    intervalIntegral.integral_smul, smul_smul, smul_smul]; congr 1; ring
/-- Centered-representation counterpart of `lineVortexImpulse` reduction (`R ≠ 0`). -/
theorem lineVortexImpulse_centeredCurveFromTangent_eq_vortexMomentum (ϱ₀ Γ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : R ≠ 0) {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    lineVortexImpulse ϱ₀ Γ (fun ξ ↦ R • centeredCurveFromTangent q R j ξ) =
      vortexMomentum ϱ₀ R Γ j := by
  let sh := (1 / (2 * Real.pi)) • ∫ η in (0 : ℝ)..(2 * Real.pi), η • j η; let q' := q + R • sh
  rw [show (fun ξ ↦ R • centeredCurveFromTangent q R j ξ) =
      fun ξ ↦ R • closedCurveFromTangent q' R j ξ from funext fun ξ ↦ by
    have hRR : R * (1 / R * R) = R := by field_simp
    have hsh : centeredCurveFromTangent q R j ξ = closedCurveFromTangent q R j ξ + sh :=
      centeredCurveFromTangent_eq_closed_add_shift q R hj hmean ξ
    rw [hsh, closedCurveFromTangent_def, closedCurveFromTangent_def]
    simp only [q', smul_add, smul_smul, mul_one_div_cancel hR, hRR, one_smul]; abel]
  exact lineVortexImpulse_closedCurveFromTangent_eq_vortexMomentum ϱ₀ Γ q' hR hj hmean
end HydrodynamicImpulse

/-! ### 2. Circular-ring impulse, transverse momentum variation, and Erratum 3 -/

section MomentumVariation
/-- Dimensionless impulse of the circular vortex ring (`filamentImpulseVec = π • cylEz`). -/
@[simp, grind =] theorem filamentImpulseVec_ringTangent₀ (φ₀ : ℝ) :
    filamentImpulseVec (ringTangent₀ φ₀) = Real.pi • cylEz := by
  rw [filamentImpulseVec_eq_antideriv (continuous_ringTangent₀ φ₀)
    (hasZeroMeanTangent_ringTangent₀ φ₀)]
  have hanti : ∀ ξ : ℝ, ∫ η in (0 : ℝ)..ξ, ringTangent₀ φ₀ η = cylEr φ₀ ξ - cylEr φ₀ 0 :=
    fun ξ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hasDerivAt_cylEr φ₀ η)
      ((continuous_ringTangent₀ φ₀).intervalIntegrable 0 ξ)
  rw [show (fun ξ ↦ euclidCross (∫ η in (0 : ℝ)..ξ, ringTangent₀ φ₀ η) (ringTangent₀ φ₀ ξ)) =
      fun ξ ↦ cylEz - euclidCross (cylEr φ₀ 0) (ringTangent₀ φ₀ ξ) by
      ext ξ i; rw [hanti ξ, euclidCross_sub_left, euclidCross_cylEr_ringTangent₀],
    intervalIntegral.integral_sub intervalIntegrable_const
      (int2pi (continuous_euclidCross continuous_const (continuous_ringTangent₀ φ₀))),
    integral_euclidCross_right (cylEr φ₀ 0) (int2pi (continuous_ringTangent₀ φ₀)),
    (hasZeroMeanTangent_iff _).1 (hasZeroMeanTangent_ringTangent₀ φ₀),
    euclidCross_zero_right, sub_zero, intervalIntegral.integral_const, sub_zero, smul_smul]
  congr 1; ring
/-- Circular vortex-ring hydrodynamic momentum (`\label{p_Gamma}`, `line 483`). -/
@[simp, grind =] theorem vortexMomentum_ringTangent₀ (ϱ₀ R Γ φ₀ : ℝ) :
    vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀) = (Real.pi * ϱ₀ * R ^ 2 * Γ) • cylEz := by
  rw [vortexMomentum_def, filamentImpulseVec_ringTangent₀, smul_smul]; congr 1; ring
/-- Squared norm of the circular vortex-ring momentum (`line 492`). -/
theorem norm_vortexMomentum_ringTangent₀_sq (ϱ₀ R Γ φ₀ : ℝ) :
    ‖vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)‖ ^ 2 = Real.pi ^ 2 * ϱ₀ ^ 2 * R ^ 4 * Γ ^ 2 := by
  rw [vortexMomentum_ringTangent₀, norm_smul, norm_cylEz, mul_one, Real.norm_eq_abs, sq_abs]; ring
/-- First variation `δp` of `vortexMomentum` around `ringTangent₀ φ₀` along `jp` (`line 389`). -/
noncomputable def momentumVariation (ϱ₀ R Γ φ₀ : ℝ)
    (jp : ℝ → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ϱ₀ * R ^ 2 * Γ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (cylEr φ₀ ξ) (jp ξ)
theorem momentumVariation_def (ϱ₀ R Γ φ₀ : ℝ) (jp : ℝ → EuclideanSpace ℝ (Fin 3)) :
    momentumVariation ϱ₀ R Γ φ₀ jp =
      (ϱ₀ * R ^ 2 * Γ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (cylEr φ₀ ξ) (jp ξ) := rfl
@[simp, grind =] theorem momentumVariation_zero (ϱ₀ R Γ φ₀ : ℝ) :
    momentumVariation ϱ₀ R Γ φ₀ 0 = 0 := by simp [momentumVariation]
/-- Gateaux derivative of `filamentImpulseVec` around `ringTangent₀ φ₀` along zero-mean `jp`. -/
theorem hasDerivAt_filamentImpulseVec_ringTangent₀ (φ₀ : ℝ) {jp : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjp : Continuous jp) (hmean : HasZeroMeanTangent jp) :
    HasDerivAt (fun ε : ℝ ↦ filamentImpulseVec (fun ξ ↦ ringTangent₀ φ₀ ξ + ε • jp ξ))
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (cylEr φ₀ ξ) (jp ξ)) 0 := by
  let A₀ : ℝ → Vec3 := fun ξ ↦ cylEr φ₀ ξ - cylEr φ₀ 0; let A₁ := fun ξ ↦ ∫ η in (0 : ℝ)..ξ, jp η
  let F₁ : ℝ → Vec3 := fun ξ ↦ euclidCross (A₁ ξ) (ringTangent₀ φ₀ ξ) + euclidCross (A₀ ξ) (jp ξ)
  have hA₀_cont : Continuous A₀ := (continuous_cylEr φ₀).sub continuous_const
  have hc₁ : Continuous A₁ := continuous_antideriv hjp
  have hF₁_cont : Continuous F₁ := (continuous_euclidCross hc₁
    (continuous_ringTangent₀ φ₀)).add (continuous_euclidCross hA₀_cont hjp)
  have hA₀_int (ξ : ℝ) : ∫ η in (0 : ℝ)..ξ, ringTangent₀ φ₀ η = A₀ ξ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hasDerivAt_cylEr φ₀ η)
      ((continuous_ringTangent₀ φ₀).intervalIntegrable 0 ξ)
  let c₀ := ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₀ ξ) (ringTangent₀ φ₀ ξ)
  let c₁ := ∫ ξ in (0 : ℝ)..(2 * Real.pi), F₁ ξ
  let c₂ := ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₁ ξ) (jp ξ)
  have hiA := int2pi (continuous_euclidCross hc₁ (continuous_ringTangent₀ φ₀))
  have hiB := int2pi (continuous_euclidCross hA₀_cont hjp)
  have hquad : ∀ ε : ℝ, filamentImpulseVec (fun ξ ↦ ringTangent₀ φ₀ ξ + ε • jp ξ) =
      (1 / 2 : ℝ) • ((c₀ + ε • c₁) + (ε * ε) • c₂) := fun ε ↦ by
    rw [filamentImpulseVec_eq_antideriv
      ((continuous_ringTangent₀ φ₀).fun_add (continuous_const.fun_smul hjp))
      (hasZeroMeanTangent_add_smul (continuous_ringTangent₀ φ₀) hjp
        (hasZeroMeanTangent_ringTangent₀ φ₀) hmean ε)]; congr 1
    have hi0 := int2pi (continuous_euclidCross hA₀_cont (continuous_ringTangent₀ φ₀))
    have hi1' := int2pi (continuous_const (y := ε).fun_smul hF₁_cont)
    have hi2' := int2pi (continuous_const (y := ε * ε).fun_smul (continuous_euclidCross hc₁ hjp))
    rw [show (fun ξ ↦ euclidCross (∫ η in (0 : ℝ)..ξ, (ringTangent₀ φ₀ η + ε • jp η))
          (ringTangent₀ φ₀ ξ + ε • jp ξ)) =
        fun ξ ↦ (euclidCross (A₀ ξ) (ringTangent₀ φ₀ ξ) + ε • F₁ ξ) +
          (ε * ε) • euclidCross (A₁ ξ) (jp ξ) by
        ext ξ i; rw [intervalIntegral.integral_add
          ((continuous_ringTangent₀ φ₀).intervalIntegrable (μ := volume) 0 ξ)
          ((continuous_const.fun_smul hjp).intervalIntegrable (μ := volume) 0 ξ),
          intervalIntegral.integral_smul, hA₀_int ξ]
        simp only [F₁, euclidCross_add_left, euclidCross_add_right, euclidCross_smul_left,
          euclidCross_smul_right, PiLp.add_apply, PiLp.smul_apply]; ring,
      intervalIntegral.integral_add (hi0.add hi1') hi2', intervalIntegral.integral_add hi0 hi1',
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hibp : ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₁ ξ) (ringTangent₀ φ₀ ξ) =
      ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₀ ξ) (jp ξ) := by
    have hiBA := int2pi (continuous_euclidCross hjp hA₀_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ euclidCross (A₁ u) (A₀ u)) (fun ξ _ ↦ hasDerivAt_euclidCross
        (hasDerivAt_antideriv hjp ξ) ((hasDerivAt_cylEr φ₀ ξ).sub_const _)) (hiBA.add hiA)
    rw [show A₁ 0 = 0 from intervalIntegral.integral_same,
      show A₁ (2 * Real.pi) = 0 from (hasZeroMeanTangent_iff jp).1 hmean,
      euclidCross_zero_left, euclidCross_zero_left, sub_self,
      intervalIntegral.integral_add hiBA hiA,
      show ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (jp ξ) (A₀ ξ) =
        -∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₀ ξ) (jp ξ) by
        rw [← intervalIntegral.integral_neg]; congr 1; exact funext fun ξ ↦
          euclidCross_anticomm (A₀ ξ) (jp ξ), neg_add_eq_zero] at hftc; exact hftc.symm
  have hc₁_eq : (1 / 2 : ℝ) • c₁ =
      ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (cylEr φ₀ ξ) (jp ξ) := by
    have htwo : c₁ = (2 : ℝ) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), euclidCross (A₀ ξ) (jp ξ) := by
      dsimp [c₁, F₁]; rw [intervalIntegral.integral_add hiA hiB, hibp, two_smul]
    rw [htwo, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      show (fun ξ ↦ euclidCross (A₀ ξ) (jp ξ)) =
        fun ξ ↦ euclidCross (cylEr φ₀ ξ) (jp ξ) - euclidCross (cylEr φ₀ 0) (jp ξ) by
        ext ξ i; simp [A₀, euclidCross_sub_left],
      intervalIntegral.integral_sub (int2pi (continuous_euclidCross (continuous_cylEr φ₀) hjp))
        (int2pi (continuous_euclidCross continuous_const hjp)),
      integral_euclidCross_right (cylEr φ₀ 0) (int2pi hjp),
      (hasZeroMeanTangent_iff jp).1 hmean, euclidCross_zero_right, sub_zero]
  exact ((((((hasDerivAt_id (0 : ℝ)).smul_const c₁).const_add c₀).fun_add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const c₂)).const_smul
    (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hquad)).congr_deriv
    (by rw [one_smul, id_eq, mul_zero, zero_mul, add_zero, zero_smul, add_zero, hc₁_eq])
/-- Gateaux derivative of `vortexMomentum` around `ringTangent₀ φ₀` (`lines 385–390`). -/
theorem hasDerivAt_vortexMomentum_ringTangent₀ (ϱ₀ R Γ φ₀ : ℝ)
    {jp : ℝ → EuclideanSpace ℝ (Fin 3)} (hjp : Continuous jp) (hmean : HasZeroMeanTangent jp) :
    HasDerivAt (fun ε : ℝ ↦ vortexMomentum ϱ₀ R Γ (fun ξ ↦ ringTangent₀ φ₀ ξ + ε • jp ξ))
      (momentumVariation ϱ₀ R Γ φ₀ jp) 0 :=
  ((hasDerivAt_filamentImpulseVec_ringTangent₀ φ₀ hjp hmean).const_smul
    (ϱ₀ * R ^ 2 * Γ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
/-- Complex transverse projection `v_x + i v_y` (`δp_x + i δp_y` in `\label{var_p}`). -/
def transverseComplex (v : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨v 0, v 1⟩
theorem transverseComplex_def (v : EuclideanSpace ℝ (Fin 3)) :
    transverseComplex v = ⟨v 0, v 1⟩ := rfl
@[simp, grind =] theorem transverseComplex_re (v : EuclideanSpace ℝ (Fin 3)) :
    (transverseComplex v).re = v 0 := rfl
@[simp, grind =] theorem transverseComplex_im (v : EuclideanSpace ℝ (Fin 3)) :
    (transverseComplex v).im = v 1 := rfl
@[simp, grind =] theorem transverseComplex_zero : transverseComplex 0 = 0 :=
  Complex.ext (by simp) (by simp)
@[simp, grind =] theorem transverseComplex_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    transverseComplex (c • v) = (c : ℂ) * transverseComplex v := Complex.ext (by simp) (by simp)
/-- For purely transverse `v` (`v 2 = 0`), `v = 0 ↔ transverseComplex v = 0`. -/
theorem eq_zero_iff_transverseComplex_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (hz : v 2 = 0) :
    v = 0 ↔ transverseComplex v = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ ext_fin3 (by simpa using congr_arg Complex.re h)
    (by simpa using congr_arg Complex.im h) (by simpa using hz)⟩
private noncomputable def transverseComplexCLM : Vec3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mk ⟨transverseComplex,
    fun _ _ ↦ Complex.ext (by simp [transverseComplex]) (by simp [transverseComplex])⟩
    fun _ _ ↦ Complex.ext (by simp [transverseComplex]) (by simp [transverseComplex]))
/-- Cross-product identity `cylEr φ₀ ξ × pertVecOfComplex φ₀ J τ ξ = -((J τ ξ).im • e_ξ)`. -/
@[simp, grind =] theorem euclidCross_cylEr_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    euclidCross (cylEr φ₀ ξ) (pertVecOfComplex φ₀ J τ ξ) = -((J τ ξ).im • ringTangent₀ φ₀ ξ) := by
  rw [pertVecOfComplex_def, euclidCross_add_right, euclidCross_smul_right, euclidCross_self,
    smul_zero, zero_add, euclidCross_smul_right, euclidCross_cylEr_cylEz, smul_neg]
/-- Transversality (`line 386`): `momentumVariation` on `pertVecOfComplex` has `z`-coord `0`. -/
@[simp, grind =] theorem momentumVariation_pertVecOfComplex_apply_two (ϱ₀ R Γ φ₀ : ℝ)
    (J : ℝ → ℝ → ℂ) (τ : ℝ) :
    momentumVariation ϱ₀ R Γ φ₀ (fun ξ ↦ pertVecOfComplex φ₀ J τ ξ) 2 = 0 := by
  rw [momentumVariation_def, PiLp.smul_apply, smul_eq_mul]
  let f : ℝ → Vec3 := fun ξ ↦ euclidCross (cylEr φ₀ ξ) (pertVecOfComplex φ₀ J τ ξ)
  by_cases hint : IntervalIntegrable f volume 0 (2 * Real.pi)
  · have hproj := (EuclideanSpace.proj (2 : Fin 3)).intervalIntegral_comp_comm hint
    change (ϱ₀ * R ^ 2 * Γ) * EuclideanSpace.proj (2 : Fin 3)
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), f ξ) = 0
    rw [← hproj, show ∫ x in (0 : ℝ)..(2 * Real.pi), EuclideanSpace.proj (2 : Fin 3) (f x) = 0 by
      simp [f, euclidCross_cylEr_pertVecOfComplex], mul_zero]
  · change (ϱ₀ * R ^ 2 * Γ) * (∫ ξ in (0 : ℝ)..(2 * Real.pi), f ξ) 2 = 0
    rw [intervalIntegral.integral_undef hint]; simp
/-- Transversality of `momentumVariation` for any pointwise transverse `jp`. -/
theorem momentumVariation_apply_two_eq_zero_of_transverse (ϱ₀ R Γ φ₀ : ℝ)
    {jp : ℝ → EuclideanSpace ℝ (Fin 3)} (htrans : ∀ ξ, inner ℝ (ringTangent₀ φ₀ ξ) (jp ξ) = 0) :
    momentumVariation ϱ₀ R Γ φ₀ jp 2 = 0 := by
  rw [show jp = fun ξ ↦ pertVecOfComplex φ₀ (complexPertAmp φ₀ (fun _ y ↦ jp y)) 0 ξ from
    funext fun ξ ↦ (pertVecOfComplex_complexPertAmp (φ₀ := φ₀) (jp := fun _ y ↦ jp y) (τ := 0)
      (ξ := ξ) (htrans ξ)).symm]
  exact momentumVariation_pertVecOfComplex_apply_two ϱ₀ R Γ φ₀ _ 0
private lemma integral_exp_int_mul_I_ite (k : ℤ) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * ξ) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [intervalIntegral.integral_const, Complex.real_smul, mul_comm]
  · have hkC : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk)
    have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * y) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * ξ)) ξ := fun ξ _ ↦
      (((Complex.hasDerivAt_exp _).comp ξ (by simpa [mul_one] using
        ((hasDerivAt_id ξ).ofReal_comp).const_mul (Complex.I * (k : ℂ)))).div_const _).congr_deriv
        (mul_div_cancel_right₀ _ hkC)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (int2pi (by fun_prop)),
      show Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi : ℝ)) = 1 by
        rw [show Complex.I * (k : ℂ) * (2 * Real.pi : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact Complex.ext (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero])
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add])
/-- Exact evaluation of `δp_x + i δp_y` on any Kelvin-wave perturbation satisfying
`SatisfiesKelvinConjRelation` (`\label{var_p}`, `line 389`). -/
theorem transverseComplex_momentumVariation_kelvinComplexSol {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (ϱ₀ R Γ φ₀ β₁ ω τ : ℝ) :
    transverseComplex (momentumVariation ϱ₀ R Γ φ₀
      (fun ξ ↦ pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ)) =
      -(2 * Real.pi * ϱ₀ * R ^ 2 * Γ : ℂ) * Complex.exp (Complex.I * φ₀) * jCoeff (-1) := by
  let J := kelvinComplexSol β₁ ω jCoeff τ
  let c : ℤ → ℂ := fun n ↦ jCoeff n * Complex.exp (Complex.I * ((kelvinFreqCoeff n * β₁ : ℝ) * τ))
  let g (n : ℤ) (ξ : ℝ) : ℂ := c n * Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * ξ) -
    star (c n) * Complex.exp (Complex.I * ((-n + 1 : ℤ) : ℂ) * ξ)
  have hJs : ∀ ξ : ℝ, J ξ =
      (∑ n ∈ jCoeff.support, c n * Complex.exp (Complex.I * (n : ℂ) * ξ)) - (ω : ℂ) * τ := by
    intro ξ; simp only [J, kelvinComplexSol_def, c]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hJ_cont : Continuous J := by
    rw [funext hJs]; exact (continuous_finsetSum _ fun _ _ ↦ by fun_prop).sub continuous_const
  let f : ℝ → Vec3 :=
    fun ξ ↦ euclidCross (cylEr φ₀ ξ) (pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ)
  have hf_cont : Continuous f := by
    rw [show f = fun ξ ↦ -((J ξ).im • ringTangent₀ φ₀ ξ) from
      funext fun ξ ↦ euclidCross_cylEr_pertVecOfComplex φ₀ _ τ ξ]
    exact ((Complex.continuous_im.comp hJ_cont).smul (continuous_ringTangent₀ φ₀)).neg
  have hpt : ∀ ξ : ℝ, transverseComplex (f ξ) =
      -(Complex.exp (Complex.I * φ₀) / 2) * ∑ n ∈ jCoeff.support, g n ξ := fun ξ ↦ by
    have htrig : transverseComplex (f ξ) =
        (-Complex.I * ((J ξ).im : ℂ)) * Complex.exp (Complex.I * (φ₀ + ξ : ℝ)) := by
      rw [show f ξ = -((J ξ).im • ringTangent₀ φ₀ ξ) from
        euclidCross_cylEr_pertVecOfComplex φ₀ _ τ ξ, exp_I_mul_ofReal]
      exact Complex.ext (by simp [transverseComplex]) (by simp [transverseComplex])
    have him : (-Complex.I * ((J ξ).im : ℂ)) = -(J ξ - star (J ξ)) / 2 :=
      Complex.ext (by simp) (by simp; ring)
    have hdiff : J ξ - star (J ξ) = ∑ n ∈ jCoeff.support,
        (c n * Complex.exp (Complex.I * (n : ℂ) * ξ) -
          star (c n) * Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * ξ)) := by
      rw [hJs ξ, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, sub_sub_sub_cancel_right, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [map_mul, ← Complex.exp_conj]; congr 2; congr 1; push_cast; simp
    have hexp_shift : ∀ (z : ℂ) (k : ℤ),
        z * Complex.exp (Complex.I * (k : ℂ) * ξ) * Complex.exp (Complex.I * ξ) =
          z * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * ξ) := fun z k ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hfac : ∀ S : ℂ, -S / 2 * (Complex.exp (Complex.I * φ₀) * Complex.exp (Complex.I * ξ)) =
        -(Complex.exp (Complex.I * φ₀) / 2) * (S * Complex.exp (Complex.I * ξ)) := fun _ ↦ by ring
    rw [htrig, him, hdiff, show Complex.exp (Complex.I * (φ₀ + ξ : ℝ)) =
        Complex.exp (Complex.I * φ₀) * Complex.exp (Complex.I * ξ) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring, hfac]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [g]; rw [sub_mul, hexp_shift (c n) n, hexp_shift (star (c n)) (-n)]
  have hcomm : ∫ x in (0 : ℝ)..(2 * Real.pi), transverseComplex (f x) =
      transverseComplex (∫ x in (0 : ℝ)..(2 * Real.pi), f x) :=
    transverseComplexCLM.intervalIntegral_comp_comm (int2pi hf_cont)
  rw [momentumVariation_def, transverseComplex_smul]
  change ((ϱ₀ * R ^ 2 * Γ : ℝ) : ℂ) * transverseComplex (∫ x in (0 : ℝ)..(2 * Real.pi), f x) = _
  rw [← hcomm, funext hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun n _ ↦ int2pi (by simp only [g]; fun_prop)]
  have hsum_eval : ∑ n ∈ jCoeff.support, (∫ ξ in (0 : ℝ)..(2 * Real.pi), g n ξ) =
      (4 * Real.pi : ℂ) * jCoeff (-1) := by
    have heach : ∀ n ∈ jCoeff.support, (∫ ξ in (0 : ℝ)..(2 * Real.pi), g n ξ) =
        (if n = -1 then (2 * Real.pi : ℂ) * c (-1) else 0) -
          (if n = 1 then (2 * Real.pi : ℂ) * star (c 1) else 0) := fun n _ ↦ by
      simp only [g]; rw [intervalIntegral.integral_sub (int2pi (by fun_prop))
        (int2pi (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_exp_int_mul_I_ite (n + 1),
        integral_exp_int_mul_I_ite (-n + 1)]
      simp only [show (n + 1 = 0) ↔ n = -1 by omega, show (-n + 1 = 0) ↔ n = 1 by omega]
      by_cases h1 : n = -1 <;> simp [h1, mul_comm]; by_cases h2 : n = 1 <;> simp [h2]
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hc_m1 : c (-1) = jCoeff (-1) := by simp [c]
    have hc_1 : star (c 1) = -jCoeff (-1) := by simp [c, hconj.apply_one]
    by_cases hm1 : (-1 : ℤ) ∈ jCoeff.support
    · have h1 : (1 : ℤ) ∈ jCoeff.support := by simpa using (hconj.neg_mem_support_iff (-1)).2 hm1
      simp only [hm1, h1, ↓reduceIte, hc_m1, hc_1]; ring
    · have h1 : (1 : ℤ) ∉ jCoeff.support := fun h ↦ hm1 ((hconj.neg_mem_support_iff 1).2 h)
      simp [hm1, h1, Finsupp.notMem_support_iff.1 hm1]
  rw [hsum_eval]; push_cast; ring
/-- Phase-`0` specialization: `δp_x + i δp_y = -(2π ϱ₀ R² Γ) 𝔧_{-1}`. -/
theorem transverseComplex_momentumVariation_kelvinComplexSol_zero_phase {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (ϱ₀ R Γ β₁ ω τ : ℝ) :
    transverseComplex (momentumVariation ϱ₀ R Γ 0
      (fun ξ ↦ pertVecOfComplex 0 (kelvinComplexSol β₁ ω jCoeff) τ ξ)) =
      -(2 * Real.pi * ϱ₀ * R ^ 2 * Γ : ℂ) * jCoeff (-1) := by
  simpa using transverseComplex_momentumVariation_kelvinComplexSol hconj ϱ₀ R Γ 0 β₁ ω τ
/-- Phase-`π` specialization, recovering `+2π ϱ₀ R² Γ 𝔧_{-1}` in `\label{var_p}`. -/
theorem transverseComplex_momentumVariation_kelvinComplexSol_pi_phase {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (ϱ₀ R Γ β₁ ω τ : ℝ) :
    transverseComplex (momentumVariation ϱ₀ R Γ Real.pi
      (fun ξ ↦ pertVecOfComplex Real.pi (kelvinComplexSol β₁ ω jCoeff) τ ξ)) =
      (2 * Real.pi * ϱ₀ * R ^ 2 * Γ : ℂ) * jCoeff (-1) := by
  rw [transverseComplex_momentumVariation_kelvinComplexSol hconj ϱ₀ R Γ Real.pi β₁ ω τ,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
/-- **Erratum 3** (`\label{var_p}`, `line 389` vs `line 444`): on `mkKelvinCoeffs 0 1 0` at
`ϱ₀ = R = Γ = 1, φ₀ = 0`, `δp_x + i δp_y = -2π ≠ +2π`. -/
theorem transverseComplex_momentumVariation_zero_phase_ne_paper (β₁ ω τ : ℝ) :
    let jp := fun ξ ↦ pertVecOfComplex 0 (kelvinComplexSol β₁ ω (mkKelvinCoeffs 0 1 0)) τ ξ
    SatisfiesKelvinConjRelation (mkKelvinCoeffs 0 1 0) ∧ HasZeroMeanTangent jp ∧
      transverseComplex (momentumVariation 1 1 1 0 jp) = -(2 * Real.pi : ℂ) ∧
      transverseComplex (momentumVariation 1 1 1 0 jp) ≠ (2 * Real.pi : ℂ) := by
  intro jp; have hconj := satisfiesKelvinConjRelation_mkKelvinCoeffs 0 1 0
  have heval : transverseComplex (momentumVariation 1 1 1 0 jp) = -(2 * Real.pi : ℂ) := by
    simpa [jp] using
      transverseComplex_momentumVariation_kelvinComplexSol_zero_phase hconj 1 1 1 β₁ ω τ
  refine ⟨hconj, hasZeroMeanTangent_kelvinComplexSol hconj 0 β₁ ω τ, heval, ?_⟩
  rw [heval]; intro h; have hre := congr_arg Complex.re h; simp at hre; linarith [Real.pi_pos]
/-- Independence characterization (`\label{con_j-1}`, `line 395`): for `ϱ₀ ≠ 0, R ≠ 0, Γ ≠ 0`
and *every* `φ₀`, `momentumVariation = 0 ↔ jCoeff (-1) = 0`. -/
theorem momentumVariation_kelvinComplexSol_eq_zero_iff {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) {ϱ₀ R Γ : ℝ}
    (hϱ : ϱ₀ ≠ 0) (hR : R ≠ 0) (hΓ : Γ ≠ 0) (φ₀ β₁ ω τ : ℝ) :
    momentumVariation ϱ₀ R Γ φ₀
      (fun ξ ↦ pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ) = 0 ↔
      jCoeff (-1) = 0 := by
  rw [eq_zero_iff_transverseComplex_eq_zero
      (momentumVariation_pertVecOfComplex_apply_two ϱ₀ R Γ φ₀ _ τ),
    transverseComplex_momentumVariation_kelvinComplexSol hconj ϱ₀ R Γ φ₀ β₁ ω τ]
  refine mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.2 ?_) (Complex.exp_ne_zero _))
  exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    hϱ) (pow_ne_zero 2 hR)) hΓ
end MomentumVariation

/-! ### 3. Mode-by-mode geometric excitations (Cases 1, 2 & Erratum 4, and 3) -/

section ModeExcitations
private lemma kelvinComplexSol_mkKelvinCoeffs_zero (β₁ ω j0 : ℝ) (jm1 : ℂ) (τ ξ : ℝ) :
    kelvinComplexSol β₁ ω (mkKelvinCoeffs j0 jm1 0) τ ξ =
      ((j0 - ω * τ : ℝ) : ℂ) +
        (jm1 * Complex.exp (-Complex.I * ξ) - star jm1 * Complex.exp (Complex.I * ξ)) := by
  rw [kelvinComplexSol_eq_mode_sum (satisfiesKelvinConjRelation_mkKelvinCoeffs j0 jm1 0),
    kelvinModeZero_def, mkKelvinCoeffs_zero, kelvinModeMinusOne_def, mkKelvinCoeffs_neg_one,
    Finset.sum_eq_zero fun n hn ↦ by
      simp [kelvinHelicalMode_def, mkKelvinCoeffs_neg_nat _ _ _ (Finset.mem_filter.1 hn).2]]; simp
private lemma kelvinComplexSol_helical_eq (β₁ j0 ω : ℝ) {m : ℕ} (hm : 2 ≤ m) (c : ℂ) (τ ξ : ℝ) :
    kelvinComplexSol β₁ ω (mkKelvinCoeffs j0 0 (Finsupp.single m c)) τ ξ =
      ((j0 - ω * τ : ℝ) : ℂ) +
        (kelvinHelicalMode β₁ (mkKelvinCoeffs j0 0 (Finsupp.single m c)) m τ *
          Complex.exp (-Complex.I * (m : ℂ) * ξ) +
        (kelvinConjFactor (-(m : ℤ)) : ℂ) *
          star (kelvinHelicalMode β₁ (mkKelvinCoeffs j0 0 (Finsupp.single m c)) m τ) *
          Complex.exp (Complex.I * (m : ℂ) * ξ)) := by
  rw [kelvinComplexSol_eq_mode_sum
      (satisfiesKelvinConjRelation_mkKelvinCoeffs j0 0 (Finsupp.single m c)),
    kelvinModeZero_def, mkKelvinCoeffs_zero, kelvinModeMinusOne_def, mkKelvinCoeffs_neg_one,
    Finset.sum_eq_single m (fun n hn hnm ↦ by
      simp [kelvinHelicalMode_def, mkKelvinCoeffs_neg_nat _ _ _ (Finset.mem_filter.1 hn).2,
        Finsupp.single_eq_of_ne hnm])
      (fun hnot ↦ by
        have hc0 : c = 0 := by
          by_contra hc; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨-(m : ℤ),
            Finsupp.mem_support_iff.2 (by rwa [mkKelvinCoeffs_neg_nat _ _ _ hm,
              Finsupp.single_eq_same]), by omega⟩, hm⟩)
        simp [kelvinHelicalMode_def, mkKelvinCoeffs_neg_nat _ _ _ hm, hc0])]; simp
/-- Exact `ξ`-derivative of `rotatingRingCurve` (`\label{our_sol}`, `line 418`). -/
@[simp, grind =] theorem deriv_rotatingRingCurve (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ₀ ε ω τ ξ : ℝ) :
    deriv (rotatingRingCurve q R β₁ φ₀ ε ω τ) ξ = ringTangent₀ (φ₀ + ε * ω * τ) ξ := by
  rw [show rotatingRingCurve q R β₁ φ₀ ε ω τ =
      fun u ↦ ((1 / R) • q + (β₁ * τ) • cylEz) + cylEr (φ₀ + ε * ω * τ) u by
    ext u i; simp [rotatingRingCurve_def, ringCurve₀_eq_add_cylEr]; ring]
  exact ((hasDerivAt_cylEr (φ₀ + ε * ω * τ) ξ).const_add _).deriv
/-- Case 1 (`\label{r_trn0}`, `lines 410–421`): `ε = 0` Gateaux derivative of
`R • rotatingRingCurve` with `φ₀ = φ_base - ε * j0_init`. -/
theorem hasDerivAt_rotatingRingCurve_eps_zero (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ_base j0_init ω τ ξ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ R • rotatingRingCurve q R β₁ (φ_base - ε * j0_init) ε ω τ ξ)
      (-(R * (j0_init - ω * τ)) • ringTangent₀ φ_base ξ) 0 := by
  let a := j0_init - ω * τ
  have hθ : HasDerivAt (fun ε : ℝ ↦ φ_base - ε * a + ξ) (-a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub φ_base).add_const ξ
  have hcyl : HasDerivAt (fun ε : ℝ ↦ cylEr (φ_base - ε * a) ξ)
      ((-a) • ringTangent₀ φ_base ξ) 0 :=
    ((hθ.cos.smul_const cylEx).fun_add (hθ.sin.smul_const cylEy)).congr_deriv
      (ext_fin3 (by simp; ring) (by simp; ring) (by simp))
  rw [show (fun ε : ℝ ↦ R • rotatingRingCurve q R β₁ (φ_base - ε * j0_init) ε ω τ ξ) =
      fun ε : ℝ ↦ R • ((1 / R) • q + (β₁ * τ) • cylEz) + R • cylEr (φ_base - ε * a) ξ by
    ext ε i; simp [rotatingRingCurve_def, ringCurve₀_def, cylEr_def,
      show φ_base - ε * j0_init + ε * ω * τ + ξ = φ_base - ε * a + ξ by simp [a]; ring]; ring]
  exact ((hcyl.const_smul R).const_add _).congr_deriv (by ext i; simp [a]; ring)
/-- Case 1 (`\label{j_trn0}`, `lines 408–421`): `ε = 0` Gateaux derivative of the `ξ`-tangent of
`rotatingRingCurve` with `φ₀ = φ_base - ε * j0_init`. -/
theorem hasDerivAt_deriv_rotatingRingCurve_eps_zero (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ_base j0_init ω τ ξ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ deriv (rotatingRingCurve q R β₁ (φ_base - ε * j0_init) ε ω τ) ξ)
      ((j0_init - ω * τ) • cylEr φ_base ξ) 0 := by
  let a := j0_init - ω * τ
  have hθ : HasDerivAt (fun ε : ℝ ↦ φ_base - ε * a + ξ) (-a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub φ_base).add_const ξ
  rw [show (fun ε : ℝ ↦ deriv (rotatingRingCurve q R β₁ (φ_base - ε * j0_init) ε ω τ) ξ) =
      fun ε : ℝ ↦ ringTangent₀ (φ_base - ε * a) ξ by
    ext ε i; simp [deriv_rotatingRingCurve, ringTangent₀_def,
      show φ_base - ε * j0_init + ε * ω * τ + ξ = φ_base - ε * a + ξ by simp [a]; ring]]
  exact ((hθ.sin.fun_neg.smul_const cylEx).fun_add (hθ.cos.smul_const cylEy)).congr_deriv
    (ext_fin3 (by simp; ring) (by simp; ring) (by simp))
/-- Agreement of Case-1 `O(ε)` tangent with `mkKelvinCoeffs j0_init 0 0`. -/
theorem pertVecOfComplex_kelvinComplexSol_modeZero (φ_base β₁ j0_init ω τ ξ : ℝ) :
    pertVecOfComplex φ_base (kelvinComplexSol β₁ ω (mkKelvinCoeffs j0_init 0 0)) τ ξ =
      (j0_init - ω * τ) • cylEr φ_base ξ := by
  rw [pertVecOfComplex_def, kelvinComplexSol_mkKelvinCoeffs_zero]; simp
/-- Literal single-exponential tilt tangent on `lines 442–443` of `Talalov_oct24.tex`. -/
noncomputable def paperTiltTangent (ε φ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ringTangent₀ 0 ξ + (ε * φ * Real.cos ξ) • cylEr 0 ξ - (ε * φ * Real.sin ξ) • cylEz
theorem paperTiltTangent_def (ε φ ξ : ℝ) : paperTiltTangent ε φ ξ =
    ringTangent₀ 0 ξ + (ε * φ * Real.cos ξ) • cylEr 0 ξ - (ε * φ * Real.sin ξ) • cylEz := rfl
/-- Expanded Cartesian expression on `lines 444–447` (`\label{j_trn1}`, `+ε φ sin ξ e_z`). -/
noncomputable def paperTiltExpanded (ε φ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin ξ + ε * φ * Real.cos ξ ^ 2) • cylEx +
    (Real.cos ξ + (ε * φ / 2) * Real.sin (2 * ξ)) • cylEy + (ε * φ * Real.sin ξ) • cylEz
theorem paperTiltExpanded_def (ε φ ξ : ℝ) : paperTiltExpanded ε φ ξ =
    (-Real.sin ξ + ε * φ * Real.cos ξ ^ 2) • cylEx +
      (Real.cos ξ + (ε * φ / 2) * Real.sin (2 * ξ)) • cylEy + (ε * φ * Real.sin ξ) • cylEz := rfl
/-- **Erratum 4a** (`lines 442–443` vs `line 447`): opposite `z`-signs at `ξ = π / 2`. -/
theorem paperTiltTangent_apply_two_pi_div_two_ne {ε φ : ℝ} (hε : ε ≠ 0) (hφ : φ ≠ 0) :
    paperTiltTangent ε φ (Real.pi / 2) 2 = -(ε * φ) ∧
      paperTiltExpanded ε φ (Real.pi / 2) 2 = ε * φ ∧
      paperTiltTangent ε φ (Real.pi / 2) 2 ≠ paperTiltExpanded ε φ (Real.pi / 2) 2 := by
  have h1 : paperTiltTangent ε φ (Real.pi / 2) 2 = -(ε * φ) := by simp [paperTiltTangent]
  have h2 : paperTiltExpanded ε φ (Real.pi / 2) 2 = ε * φ := by simp [paperTiltExpanded]
  exact ⟨h1, h2, fun h ↦ mul_ne_zero hε hφ (by linarith [h1, h2, h])⟩
/-- Integral of `paperTiltTangent` over `[0, 2π]`, giving non-zero mean `(ε π φ) • cylEx`. -/
theorem integral_paperTiltTangent (ε φ : ℝ) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), paperTiltTangent ε φ ξ = (ε * Real.pi * φ) • cylEx := by
  let F : ℝ → Vec3 := fun u ↦
    cylEr 0 u + ((ε * φ / 2) * u + (ε * φ / 4) * Real.sin (2 * u)) • cylEx -
      ((ε * φ / 4) * Real.cos (2 * u)) • cylEy + (ε * φ * Real.cos u) • cylEz
  have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (paperTiltTangent ε φ ξ) ξ :=
    fun ξ _ ↦ by
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 ξ := by simpa using (hasDerivAt_id ξ).const_mul 2
      have hx := (((hasDerivAt_id ξ).const_mul (ε * φ / 2)).add
        (((Real.hasDerivAt_sin (2 * ξ)).comp ξ h2).const_mul (ε * φ / 4))).smul_const cylEx
      have hy :=
        (((Real.hasDerivAt_cos (2 * ξ)).comp ξ h2).const_mul (ε * φ / 4)).smul_const cylEy
      have hz := ((Real.hasDerivAt_cos ξ).const_mul (ε * φ)).smul_const cylEz
      exact ((((hasDerivAt_cylEr 0 ξ).fun_add hx).fun_sub hy).fun_add hz).congr_deriv
        (ext_fin3 (by simp [paperTiltTangent, Real.cos_two_mul]; ring)
          (by simp [paperTiltTangent, Real.sin_two_mul]; ring) (by simp [paperTiltTangent]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (int2pi ((((continuous_ringTangent₀ 0).add
    ((continuous_const.mul Real.continuous_cos).smul (continuous_cylEr 0))).sub
    ((continuous_const.mul Real.continuous_sin).smul continuous_const))))]
  have hp : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by rw [hp, Real.sin_add_two_pi, Real.sin_two_pi]
  have hc4 : Real.cos (2 * (2 * Real.pi)) = 1 := by rw [hp, Real.cos_add_two_pi, Real.cos_two_pi]
  exact ext_fin3 (by simp [F, hs4, hc4]; ring) (by simp [F, hs4, hc4]) (by simp [F, hs4, hc4])
/-- **Erratum 4b**: single-mode `paperTiltTangent` fails closure. -/
theorem not_hasZeroMeanTangent_paperTiltTangent {ε φ : ℝ} (hε : ε ≠ 0) (hφ : φ ≠ 0) :
    ¬ HasZeroMeanTangent (paperTiltTangent ε φ) := by
  rw [hasZeroMeanTangent_iff, integral_paperTiltTangent]; intro h
  have h0 : ε * Real.pi * φ = 0 := by simpa using congr_arg (fun v : Vec3 ↦ v 0) h
  exact mul_ne_zero (mul_ne_zero hε Real.pi_ne_zero) hφ h0
/-- Spatial `SO(3)` proper rotation around `cylEy` by angle `θ`. -/
noncomputable def rotateAroundEy (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (Real.cos θ * v 0 + Real.sin θ * v 2) • cylEx + v 1 • cylEy +
    (-Real.sin θ * v 0 + Real.cos θ * v 2) • cylEz
theorem rotateAroundEy_def (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotateAroundEy θ v = (Real.cos θ * v 0 + Real.sin θ * v 2) • cylEx + v 1 • cylEy +
      (-Real.sin θ * v 0 + Real.cos θ * v 2) • cylEz := rfl
@[simp, grind =] theorem rotateAroundEy_zero (v : EuclideanSpace ℝ (Fin 3)) :
    rotateAroundEy 0 v = v := by refine ext_fin3 ?_ ?_ ?_ <;> simp [rotateAroundEy]
/-- Norm preservation (`O(3)`) of `rotateAroundEy θ`. -/
@[simp, grind =] theorem norm_rotateAroundEy (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateAroundEy θ v‖ = ‖v‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin3_eq, inner_fin3_eq]
  simp [rotateAroundEy]; linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq θ
/-- Cross-product preservation (`det = +1`, proper `SO(3)` rotation) of `rotateAroundEy θ`. -/
theorem rotateAroundEy_euclidCross (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    rotateAroundEy θ (euclidCross u v) =
      euclidCross (rotateAroundEy θ u) (rotateAroundEy θ v) := by
  refine ext_fin3 (by simp [rotateAroundEy]; ring) ?_ (by simp [rotateAroundEy]; ring)
  simp [rotateAroundEy]; linear_combination -(u 2 * v 0 - u 0 * v 2) * Real.cos_sq_add_sin_sq θ
/-- Paired-mode evaluation (`mkKelvinCoeffs 0 (φ : ℂ) 0`): `𝔧_1 = -φ` cancels `cylEr`. -/
theorem pertVecOfComplex_kelvinComplexSol_tiltMode (β₁ φ τ ξ : ℝ) :
    pertVecOfComplex 0 (kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 (φ : ℂ) 0)) τ ξ =
      (-2 * φ * Real.sin ξ) • cylEz := by
  rw [pertVecOfComplex_def, show kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 (φ : ℂ) 0) τ ξ =
      ⟨0, -2 * φ * Real.sin ξ⟩ by
    rw [kelvinComplexSol_mkKelvinCoeffs_zero, exp_I_mul_ofReal,
      show -Complex.I * (ξ : ℂ) = Complex.I * ((-ξ : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
    exact Complex.ext (by simp) (by simp; ring)]; simp
/-- **Erratum 4c (paired-mode repair, `lines 448–456`)**: exact planar tilt,
`HasZeroMeanTangent`, and `O(ε)` agreement with `rotateAroundEy (-2 * ε * φ)` around `cylEy`. -/
theorem pairedTiltMode_eq_and_hasDerivAt_rotateAroundEy (β₁ ε φ τ ξ : ℝ) :
    let jp := pertVecOfComplex 0 (kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 (φ : ℂ) 0)) τ
    (ringTangent₀ 0 ξ + ε • jp ξ = (-Real.sin ξ) • (cylEx + (2 * ε * φ) • cylEz) +
      Real.cos ξ • cylEy) ∧ HasZeroMeanTangent (fun y ↦ ringTangent₀ 0 y + ε • jp y) ∧
    HasDerivAt (fun u : ℝ ↦ rotateAroundEy (-2 * u * φ) (ringTangent₀ 0 ξ)) (jp ξ) 0 := by
  intro jp; refine ⟨?_, hasZeroMeanTangent_add_smul (continuous_ringTangent₀ 0)
    (by rw [funext (pertVecOfComplex_kelvinComplexSol_tiltMode β₁ φ τ)]; fun_prop)
    (hasZeroMeanTangent_ringTangent₀ 0) (hasZeroMeanTangent_kelvinComplexSol
      (satisfiesKelvinConjRelation_mkKelvinCoeffs 0 (φ : ℂ) 0) 0 β₁ 0 τ) ε, ?_⟩
  · dsimp [jp]; rw [pertVecOfComplex_kelvinComplexSol_tiltMode]
    exact ext_fin3 (by simp) (by simp) (by simp; ring)
  · dsimp [jp]; rw [pertVecOfComplex_kelvinComplexSol_tiltMode]
    have hθ : HasDerivAt (fun u : ℝ ↦ -2 * u * φ) (-2 * φ) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).mul_const φ
    rw [show (fun u : ℝ ↦ rotateAroundEy (-2 * u * φ) (ringTangent₀ 0 ξ)) =
        fun u : ℝ ↦ (Real.cos (-2 * u * φ) * (-Real.sin ξ)) • cylEx + Real.cos ξ • cylEy +
          (-Real.sin (-2 * u * φ) * (-Real.sin ξ)) • cylEz by ext u i; simp [rotateAroundEy]]
    exact ((((hθ.cos.mul_const (-Real.sin ξ)).smul_const cylEx).add_const
      (Real.cos ξ • cylEy)).fun_add ((hθ.sin.neg.mul_const (-Real.sin ξ)).smul_const
        cylEz)).congr_deriv (ext_fin3 (by simp) (by simp) (by simp))
private lemma exists_pertVecOfComplex_helical_ne_zero (φ₀ β₁ j0 ω : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {c : ℂ} (hc : c ≠ 0) (τ : ℝ) :
    ∃ ξ, pertVecOfComplex φ₀
      (kelvinComplexSol β₁ ω (mkKelvinCoeffs j0 0 (Finsupp.single m c))) τ ξ ≠ 0 := by
  by_contra! hall
  let jCoeff := mkKelvinCoeffs j0 0 (Finsupp.single m c)
  let d : ℂ := ((j0 - ω * τ : ℝ) : ℂ); let a := kelvinHelicalMode β₁ jCoeff m τ
  let b := (kelvinConjFactor (-(m : ℤ)) : ℂ) * star a
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heval : ∀ θ : ℝ, d + (a * ⟨Real.cos θ, -Real.sin θ⟩ + b * ⟨Real.cos θ, Real.sin θ⟩) = 0 :=
    fun θ ↦ by
      have hJ : kelvinComplexSol β₁ ω jCoeff τ (θ / m) = 0 := by
        rw [← complexPertAmp_pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ (θ / m),
          complexPertAmp_def, hall (θ / m)]; exact Complex.ext (by simp) (by simp)
      rw [kelvinComplexSol_helical_eq β₁ j0 ω hm c τ (θ / m),
        show -Complex.I * (m : ℂ) * ((θ / m : ℝ) : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by
          push_cast; field_simp,
        show Complex.I * (m : ℂ) * ((θ / m : ℝ) : ℂ) = Complex.I * (θ : ℂ) by
          push_cast; field_simp,
        exp_I_mul_ofReal, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg] at hJ; exact hJ
  have e0 := heval 0; have e1 := heval Real.pi
  have e2 := heval (Real.pi / 2); have e3 := heval (-(Real.pi / 2))
  have hm1 : (⟨-1, 0⟩ : ℂ) = -1 := Complex.ext (by simp) (by simp)
  have hmI : (⟨0, -1⟩ : ℂ) = -Complex.I := Complex.ext (by simp) (by simp)
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, neg_zero, neg_neg, hm1, hmI,
    show (⟨1, 0⟩ : ℂ) = 1 from rfl, show (⟨0, 1⟩ : ℂ) = Complex.I from rfl] at e0 e1 e2 e3
  have ha0 : a = 0 := by
    linear_combination (1 / 4 : ℂ) * e0 - (1 / 4 : ℂ) * e1 + (Complex.I / 4) * e2 -
      (Complex.I / 4) * e3 + ((1 / 2 : ℂ) * a - (1 / 2 : ℂ) * b) * Complex.I_sq
  have hnorm := congr_arg Norm.norm ha0
  rw [norm_kelvinHelicalMode, mkKelvinCoeffs_neg_nat _ _ _ hm, Finsupp.single_eq_same,
    norm_zero] at hnorm; exact hc (norm_eq_zero.1 hnorm)
private lemma deriv_pertVecOfComplex_kelvinComplexSol_helical (φ₀ β₁ : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (c : ℂ) (τ ξ : ℝ) :
    deriv (fun u ↦ pertVecOfComplex φ₀
      (kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 0 (Finsupp.single m c))) u ξ) τ =
    pertVecOfComplex φ₀ (kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 0
      (Finsupp.single m (Complex.I * (kelvinFreqCoeff (-(m : ℤ)) * β₁ : ℝ) * c)))) τ ξ := by
  let jCoeff := mkKelvinCoeffs 0 0 (Finsupp.single m c)
  let jCoeff' := mkKelvinCoeffs 0 0
    (Finsupp.single m (Complex.I * (kelvinFreqCoeff (-(m : ℤ)) * β₁ : ℝ) * c))
  have hda : HasDerivAt (kelvinHelicalMode β₁ jCoeff m) (kelvinHelicalMode β₁ jCoeff' m τ) τ :=
    (show DifferentiableAt ℝ (kelvinHelicalMode β₁ jCoeff m) τ by
      rw [funext (kelvinHelicalMode_def β₁ jCoeff m)]; fun_prop).hasDerivAt.congr_deriv
      (by rw [deriv_kelvinHelicalMode, kelvinHelicalMode_def, kelvinHelicalMode_def,
        mkKelvinCoeffs_neg_nat _ _ _ hm, mkKelvinCoeffs_neg_nat _ _ _ hm,
        Finsupp.single_eq_same, Finsupp.single_eq_same]; ring)
  have hdb : HasDerivAt (fun u ↦ star (kelvinHelicalMode β₁ jCoeff m u))
      (star (kelvinHelicalMode β₁ jCoeff' m τ)) τ :=
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hda).ofReal_comp.fun_sub
      (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hda).ofReal_comp).const_mul
        Complex.I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ Complex.ext (by simp) (by simp))).congr_deriv
      (Complex.ext (by simp) (by simp))
  let E (a' : ℂ) : ℂ := a' * Complex.exp (-Complex.I * (m : ℂ) * ξ) +
    (kelvinConjFactor (-(m : ℤ)) : ℂ) * star a' * Complex.exp (Complex.I * (m : ℂ) * ξ)
  have hdJ : HasDerivAt (fun u ↦ kelvinComplexSol β₁ 0 jCoeff u ξ)
      (kelvinComplexSol β₁ 0 jCoeff' τ ξ) τ := by
    rw [show (fun u ↦ kelvinComplexSol β₁ 0 jCoeff u ξ) =
          fun u ↦ E (kelvinHelicalMode β₁ jCoeff m u) by
        ext u; simpa [E] using kelvinComplexSol_helical_eq β₁ 0 0 hm c u ξ,
      show kelvinComplexSol β₁ 0 jCoeff' τ ξ = E (kelvinHelicalMode β₁ jCoeff' m τ) by
        simpa [E] using kelvinComplexSol_helical_eq β₁ 0 0 hm _ τ ξ]
    exact (hda.mul_const _).fun_add ((hdb.const_mul _).mul_const _)
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hdJ).smul_const (cylEr φ₀ ξ)).fun_add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hdJ).smul_const cylEz)).deriv
/-- Case 3 (`lines 467–478`): helical mode `m ≥ 2, c ≠ 0` is closed, has zero `momentumVariation`,
is non-zero at every `τ`, and has non-zero temporal velocity whenever `β₁ ≠ 0`. -/
theorem helicalMode_closed_zero_momentum_and_nontrivial (ϱ₀ R Γ φ₀ β₁ : ℝ)
    {m : ℕ} (hm : 2 ≤ m) {c : ℂ} (hc : c ≠ 0) (τ : ℝ) :
    let jp := pertVecOfComplex φ₀
      (kelvinComplexSol β₁ 0 (mkKelvinCoeffs 0 0 (Finsupp.single m c)))
    HasZeroMeanTangent (jp τ) ∧ momentumVariation ϱ₀ R Γ φ₀ (jp τ) = 0 ∧
      (∃ ξ, jp τ ξ ≠ 0) ∧ (β₁ ≠ 0 → ∃ ξ, deriv (fun u ↦ jp u ξ) τ ≠ 0) := by
  intro jp; have hconj := satisfiesKelvinConjRelation_mkKelvinCoeffs 0 0 (Finsupp.single m c)
  refine ⟨hasZeroMeanTangent_kelvinComplexSol hconj φ₀ β₁ 0 τ, ?_,
    exists_pertVecOfComplex_helical_ne_zero φ₀ β₁ 0 0 hm hc τ, fun hβ₁ ↦ ?_⟩
  · dsimp [jp]; rw [eq_zero_iff_transverseComplex_eq_zero
      (momentumVariation_pertVecOfComplex_apply_two ϱ₀ R Γ φ₀ _ τ),
      transverseComplex_momentumVariation_kelvinComplexSol hconj ϱ₀ R Γ φ₀ β₁ 0 τ]; simp
  · have hm_freq : kelvinFreqCoeff (-(m : ℤ)) ≠ 0 := fun h0 ↦
      mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.2 (by omega)))
        (sub_one_sq_pos_of_two_le_natAbs (n := -(m : ℤ)) (by omega)).ne'
        ((kelvinFreqCoeff_sq (-(m : ℤ))).symm.trans (by rw [h0]; norm_num))
    have hc' : Complex.I * (kelvinFreqCoeff (-(m : ℤ)) * β₁ : ℝ) * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast mul_ne_zero hm_freq hβ₁)) hc
    obtain ⟨ξ, hξ⟩ := exists_pertVecOfComplex_helical_ne_zero φ₀ β₁ 0 0 hm hc' τ
    exact ⟨ξ, by dsimp [jp]; rwa [deriv_pertVecOfComplex_kelvinComplexSol_helical φ₀ β₁ hm c τ ξ]⟩
end ModeExcitations

/-! ### 4. Canonical harmonic-oscillator variables and circulation constraint -/

section CanonicalOscillatorVariables
/-- Classical harmonic-oscillator coordinate `ϖ = (ΔR / Rf) cos(j0 + ω τ)` (`line 497`). -/
noncomputable def classicalVarpi (ΔR Rf j0 ω τ : ℝ) : ℝ := (ΔR / Rf) * Real.cos (j0 + ω * τ)
theorem classicalVarpi_def (ΔR Rf j0 ω τ : ℝ) :
    classicalVarpi ΔR Rf j0 ω τ = (ΔR / Rf) * Real.cos (j0 + ω * τ) := rfl
@[simp, grind =] theorem classicalVarpi_zero_excess (Rf j0 ω τ : ℝ) :
    classicalVarpi 0 Rf j0 ω τ = 0 := by simp [classicalVarpi]
/-- Classical harmonic-oscillator coordinate `χ = (ΔR / Rf) sin(j0 + ω τ)` (`line 497`). -/
noncomputable def classicalChi (ΔR Rf j0 ω τ : ℝ) : ℝ := (ΔR / Rf) * Real.sin (j0 + ω * τ)
theorem classicalChi_def (ΔR Rf j0 ω τ : ℝ) :
    classicalChi ΔR Rf j0 ω τ = (ΔR / Rf) * Real.sin (j0 + ω * τ) := rfl
@[simp, grind =] theorem classicalChi_zero_excess (Rf j0 ω τ : ℝ) :
    classicalChi 0 Rf j0 ω τ = 0 := by simp [classicalChi]
/-- `HasDerivAt` for `classicalVarpi`: `∂_τ ϖ = -ω χ` (`line 498`). -/
theorem hasDerivAt_classicalVarpi (ΔR Rf j0 ω τ : ℝ) :
    HasDerivAt (classicalVarpi ΔR Rf j0 ω) (-ω * classicalChi ΔR Rf j0 ω τ) τ :=
  (((hasDerivAt_id τ).const_mul ω |>.const_add j0).cos.const_mul (ΔR / Rf)).congr_deriv
    (by simp [classicalChi]; ring)
/-- `HasDerivAt` for `classicalChi`: `∂_τ χ = ω ϖ` (`line 498`). -/
theorem hasDerivAt_classicalChi (ΔR Rf j0 ω τ : ℝ) :
    HasDerivAt (classicalChi ΔR Rf j0 ω) (ω * classicalVarpi ΔR Rf j0 ω τ) τ :=
  (((hasDerivAt_id τ).const_mul ω |>.const_add j0).sin.const_mul (ΔR / Rf)).congr_deriv
    (by simp [classicalVarpi]; ring)
/-- Harmonic-oscillator evolution `∂_τ ϖ = -ω χ` (`line 498`). -/
@[simp, grind =] theorem deriv_classicalVarpi (ΔR Rf j0 ω τ : ℝ) :
    deriv (classicalVarpi ΔR Rf j0 ω) τ = -ω * classicalChi ΔR Rf j0 ω τ :=
  (hasDerivAt_classicalVarpi ΔR Rf j0 ω τ).deriv
/-- Harmonic-oscillator evolution `∂_τ χ = ω ϖ` (`line 498`). -/
@[simp, grind =] theorem deriv_classicalChi (ΔR Rf j0 ω τ : ℝ) :
    deriv (classicalChi ΔR Rf j0 ω) τ = ω * classicalVarpi ΔR Rf j0 ω τ :=
  (hasDerivAt_classicalChi ΔR Rf j0 ω τ).deriv
/-- Second-order harmonic-oscillator equation `∂_τ² ϖ = -ω² ϖ`. -/
theorem deriv_deriv_classicalVarpi (ΔR Rf j0 ω τ : ℝ) :
    deriv (deriv (classicalVarpi ΔR Rf j0 ω)) τ = -ω ^ 2 * classicalVarpi ΔR Rf j0 ω τ := by
  rw [funext (deriv_classicalVarpi ΔR Rf j0 ω),
    ((hasDerivAt_classicalChi ΔR Rf j0 ω τ).const_mul (-ω)).deriv]; ring
/-- Second-order harmonic-oscillator equation `∂_τ² χ = -ω² χ`. -/
theorem deriv_deriv_classicalChi (ΔR Rf j0 ω τ : ℝ) :
    deriv (deriv (classicalChi ΔR Rf j0 ω)) τ = -ω ^ 2 * classicalChi ΔR Rf j0 ω τ := by
  rw [funext (deriv_classicalChi ΔR Rf j0 ω),
    ((hasDerivAt_classicalVarpi ΔR Rf j0 ω τ).const_mul ω).deriv]; ring
/-- Sum-of-squares invariant `ϖ² + χ² = (ΔR / Rf)²`. -/
theorem classicalVarpi_sq_add_classicalChi_sq (ΔR Rf j0 ω τ : ℝ) :
    classicalVarpi ΔR Rf j0 ω τ ^ 2 + classicalChi ΔR Rf j0 ω τ ^ 2 = (ΔR / Rf) ^ 2 := by
  simp only [classicalVarpi_def, classicalChi_def]
  linear_combination (ΔR / Rf) ^ 2 * Real.cos_sq_add_sin_sq (j0 + ω * τ)
/-- Dimensionless radius-ratio identity `1 + ϖ² + χ² = (R / Rf)²` (`0 < Rf ≤ R`). -/
theorem one_add_classicalVarpi_sq_add_classicalChi_sq {R Rf : ℝ}
    (hRf : 0 < Rf) (hR : Rf ≤ R) (j0 ω τ : ℝ) :
    1 + classicalVarpi (excessRadius R Rf) Rf j0 ω τ ^ 2 +
      classicalChi (excessRadius R Rf) Rf j0 ω τ ^ 2 = (R / Rf) ^ 2 := by
  rw [add_assoc, classicalVarpi_sq_add_classicalChi_sq]; exact one_add_excessRadius_div_sq hRf hR
/-- Fundamental circulation constraint (`\label{main_con}`, `line 509`). -/
theorem vortexMomentum_norm_sq_eq_main_constraint {R Rf : ℝ}
    (hRf : 0 < Rf) (hR : Rf ≤ R) (ϱ₀ Γ φ₀ j0 ω τ : ℝ) :
    ‖vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)‖ ^ 2 = Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 *
      (1 + classicalVarpi (excessRadius R Rf) Rf j0 ω τ ^ 2 +
        classicalChi (excessRadius R Rf) Rf j0 ω τ ^ 2) ^ 2 * Γ ^ 2 := by
  have hRf0 : Rf ≠ 0 := hRf.ne'; rw [norm_vortexMomentum_ringTangent₀_sq,
    one_add_classicalVarpi_sq_add_classicalChi_sq hRf hR j0 ω τ]; field_simp
/-- Unique `|Γ|` recovery from `\label{main_con}` (`lines 506–510`, `ϱ₀ ≠ 0, Rf ≠ 0`). -/
theorem abs_circulation_eq_of_main_constraint {p : EuclideanSpace ℝ (Fin 3)}
    {ϱ₀ Rf ϖ χ Γ : ℝ} (hϱ : ϱ₀ ≠ 0) (hRf : Rf ≠ 0)
    (hcon : ‖p‖ ^ 2 = Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 * (1 + ϖ ^ 2 + χ ^ 2) ^ 2 * Γ ^ 2) :
    |Γ| = ‖p‖ / (Real.pi * |ϱ₀| * Rf ^ 2 * (1 + ϖ ^ 2 + χ ^ 2)) := by
  have hden : 0 < Real.pi * |ϱ₀| * Rf ^ 2 * (1 + ϖ ^ 2 + χ ^ 2) :=
    mul_pos (mul_pos (mul_pos Real.pi_pos (abs_pos.2 hϱ)) (sq_pos_of_ne_zero hRf)) (by positivity)
  exact (eq_div_iff hden.ne').2 ((sq_eq_sq₀ (mul_nonneg (abs_nonneg _) hden.le)
    (norm_nonneg _)).1 (by rw [hcon, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring))
/-- Specialization of `abs_circulation_eq_of_main_constraint` to `vortexMomentum`. -/
theorem abs_circulation_eq_div_vortexMomentum {R Rf ϱ₀ : ℝ}
    (hϱ : ϱ₀ ≠ 0) (hRf : 0 < Rf) (hR : Rf ≤ R) (Γ φ₀ j0 ω τ : ℝ) :
    |Γ| = ‖vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)‖ / (Real.pi * |ϱ₀| * Rf ^ 2 *
      (1 + classicalVarpi (excessRadius R Rf) Rf j0 ω τ ^ 2 +
        classicalChi (excessRadius R Rf) Rf j0 ω τ ^ 2)) :=
  abs_circulation_eq_of_main_constraint hϱ hRf.ne'
    (vortexMomentum_norm_sq_eq_main_constraint hRf hR ϱ₀ Γ φ₀ j0 ω τ)
/-- Joint Section-3 non-vacuity and canonical-variable synthesis: on any physical vortex ring with
`ϱ₀ ≠ 0`, `0 < Rf < R`, `Γ ≠ 0`, and helical mode `m ≥ 2` (`c ≠ 0`), all Section-3 hypotheses hold
with `ϖ² + χ² > 0`. -/
theorem canonicalVariables_joint_nonvacuity (q : EuclideanSpace ℝ (Fin 3))
    {ϱ₀ Rf R Γ : ℝ} (hϱ : ϱ₀ ≠ 0) (hRf : 0 < Rf) (hR : Rf < R) (hΓ : Γ ≠ 0)
    (φ₀ β₁ j0 ω τ : ℝ) {m : ℕ} (hm : 2 ≤ m) {c : ℂ} (hc : c ≠ 0) :
    let jCoeff := mkKelvinCoeffs j0 0 (Finsupp.single m c)
    let jp := pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff)
    let p := vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)
    let ϖ := classicalVarpi (excessRadius R Rf) Rf j0 ω τ
    let χ := classicalChi (excessRadius R Rf) Rf j0 ω τ
    SatisfiesKelvinConjRelation jCoeff ∧ jCoeff (-1) = 0 ∧ SatisfiesLinearizedKelvin φ₀ β₁ ω jp ∧
      HasZeroMeanTangent (jp τ) ∧ (∃ ξ, jp τ ξ ≠ 0) ∧
      lineVortexImpulse ϱ₀ Γ (fun ξ ↦ R • centeredCurveFromTangent q R (ringTangent₀ φ₀) ξ) = p ∧
      momentumVariation ϱ₀ R Γ φ₀ (jp τ) = 0 ∧ 0 < ϖ ^ 2 + χ ^ 2 ∧
      ‖p‖ ^ 2 = Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 * (1 + ϖ ^ 2 + χ ^ 2) ^ 2 * Γ ^ 2 ∧
      |Γ| = ‖p‖ / (Real.pi * |ϱ₀| * Rf ^ 2 * (1 + ϖ ^ 2 + χ ^ 2)) := by
  have hR_pos : 0 < R := hRf.trans hR
  have hconj := satisfiesKelvinConjRelation_mkKelvinCoeffs j0 0 (Finsupp.single m c)
  refine ⟨hconj, mkKelvinCoeffs_neg_one j0 0 _,
    satisfiesLinearizedKelvin_kelvinComplexSol hconj φ₀ β₁ ω,
    hasZeroMeanTangent_kelvinComplexSol hconj φ₀ β₁ ω τ,
    exists_pertVecOfComplex_helical_ne_zero φ₀ β₁ j0 ω hm hc τ,
    lineVortexImpulse_centeredCurveFromTangent_eq_vortexMomentum ϱ₀ Γ q hR_pos.ne'
      (continuous_ringTangent₀ φ₀) (hasZeroMeanTangent_ringTangent₀ φ₀),
    (momentumVariation_kelvinComplexSol_eq_zero_iff hconj hϱ hR_pos.ne' hΓ φ₀ β₁ ω τ).2
      (mkKelvinCoeffs_neg_one j0 0 _), ?_,
    vortexMomentum_norm_sq_eq_main_constraint hRf hR.le ϱ₀ Γ φ₀ j0 ω τ,
    abs_circulation_eq_div_vortexMomentum hϱ hRf hR.le Γ φ₀ j0 ω τ⟩
  rw [classicalVarpi_sq_add_classicalChi_sq]
  exact sq_pos_of_pos (div_pos (excessRadius_pos hRf.le hR) hRf)
end CanonicalOscillatorVariables

end Papers.arxiv_2309_01085
