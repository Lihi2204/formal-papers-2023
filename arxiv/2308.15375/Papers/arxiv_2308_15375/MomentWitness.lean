/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.MomentHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Two-Stage Moment Hierarchy Solution Witness

Non-degenerate positive two-group (`G = 2`) radiative transfer solution on `ℝ³ × S² × ℝ`
instantiating the continuous BTE/MEB (`NormalizedTransport`), Stage-1 multigroup LOQD and
Miften–Larsen boundary conditions (`EddingtonClosure`), and Stage-2 effective grey LOQD/MEB/BC
hierarchy (`MomentHierarchy`) from Coale and Anistratov (`arXiv:2308.15375v1`, Section 4).

## Main declarations

- `Papers.arxiv_2308_15375.exists_nontrivial_moment_hierarchy_solution`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`, Section 4,
  lines 283–576): non-vacuity instantiation of `\label{bte_mg}`–`\label{grey_meb}`.

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace
/-! ### 4. Non-degenerate space-time-angle two-stage moment hierarchy witness (`G = 2`) -/

section NontrivialMomentWitness

private def witnessIntensity (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) : ℝ :=
  10 * ((g : ℝ) + 1) + (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t) +
    Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)

private lemma witness_hasDerivAt_time (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasDerivAt (fun s ↦ witnessIntensity g r Ω s)
      ((if g = 0 then (1 : ℝ) else 6) * (-4 * Real.exp (-4 * t)) +
        (-(((g : ℝ) + 1)) * Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 *
            Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t) +
          Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 *
            (Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) * Ω.1.ofLp 0))) t := by
  have hexp4 : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
    convert hlin.exp using 1; ring
  have hbg : HasDerivAt
      (fun s : ℝ ↦ 10 * ((g : ℝ) + 1) + (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * s))
      ((if g = 0 then (1 : ℝ) else 6) * (-4 * Real.exp (-4 * t))) t := by
    convert (hasDerivAt_const t (10 * ((g : ℝ) + 1))).fun_add
      (hexp4.const_mul (if g = 0 then (1 : ℝ) else 6)) using 1; ring
  have hexpg : HasDerivAt (fun s : ℝ ↦ Real.exp (-(((g : ℝ) + 1) * s)))
      (-(((g : ℝ) + 1)) * Real.exp (-(((g : ℝ) + 1) * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(((g : ℝ) + 1) * s)) (-((g : ℝ) + 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul ((g : ℝ) + 1)).fun_neg
    convert hlin.exp using 1; ring
  have harg : HasDerivAt (fun s : ℝ ↦ r.ofLp 0 - Ω.1.ofLp 0 * s) (-Ω.1.ofLp 0) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ Ω.1.ofLp 0 * s) (Ω.1.ofLp 0) t := by
      simpa using (hasDerivAt_id t).const_mul (Ω.1.ofLp 0)
    convert (hasDerivAt_const t (r.ofLp 0)).fun_sub hmul using 1; ring
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s))
      (-Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) * (-Ω.1.ofLp 0)) t :=
    (Real.hasDerivAt_cos _).comp t harg
  convert hbg.fun_add ((hexpg.const_mul (Ω.1.ofLp 1)).fun_mul hcos) using 1
  · ext s; simp only [witnessIntensity]; ring
  · ring

private lemma witness_hasFDerivAt_space (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasFDerivAt (fun x ↦ witnessIntensity g x Ω t)
      ((-Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 *
          Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)) •
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) r := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0 - Ω.1.ofLp 0 * t) L r :=
    L.hasFDerivAt.sub_const (Ω.1.ofLp 0 * t)
  have hcos0 : HasDerivAt Real.cos (-Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t))
      (r.ofLp 0 - Ω.1.ofLp 0 * t) := Real.hasDerivAt_cos _
  have hcos : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x.ofLp 0 - Ω.1.ofLp 0 * t))
      ((-Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)) • L) r := by
    simpa only [Function.comp_def] using hcos0.comp_hasFDerivAt r harg
  have hwave := hcos.const_smul (Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1)
  have hconst := (hasFDerivAt_const
    (10 * ((g : ℝ) + 1) + (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t)) r).fun_add hwave
  convert hconst using 1
  · ext x; rfl
  · ext v; simp only [zero_add, smul_apply, smul_eq_mul]; ring

private lemma integral_sphere_coord1_mul_cos_eq_zero (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ∫ Ω : KineticTransport.UnitSphere 3,
      Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)
      ∂(KineticTransport.sphereMeasure 3) = 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let R := (Submodule.span ℝ {e₁})ᗮ.reflection
  have hmp := KineticTransport.measurePreserving_unitSphereEquiv (n := 3) R
  let me : KineticTransport.UnitSphere 3 ≃ᵐ KineticTransport.UnitSphere 3 :=
    R.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3) =
      R.unitSphereEquiv := funext fun _ ↦ Subtype.ext (by simp [me])
  have hch := (hcoe ▸ hmp : MeasurePreserving me
    (KineticTransport.sphereMeasure 3) (KineticTransport.sphereMeasure 3)).integral_comp'
    (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t))
  have hneg : ∀ Ω : KineticTransport.UnitSphere 3,
      (me Ω).1.ofLp 1 * Real.cos (r.ofLp 0 - (me Ω).1.ofLp 0 * t) =
        -(Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) := fun Ω ↦ by
    have hrefl : (me Ω).1 = Ω.1 - (2 * ⟪e₁, Ω.1⟫_ℝ) • e₁ := by
      have hm : (me Ω).1 = R Ω.1 := by simp [me]
      rw [hm, TauCeti.reflection_orthogonal_singleton_apply he₁ Ω.1]
    have hinner : ⟪e₁, Ω.1⟫_ℝ = Ω.1.ofLp 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    have hc0 : (me Ω).1.ofLp 0 = Ω.1.ofLp 0 := by rw [hrefl, hinner]; simp [e₁]
    have hc1 : (me Ω).1.ofLp 1 = -Ω.1.ofLp 1 := by rw [hrefl, hinner]; simp [e₁]; ring
    rw [hc0, hc1, neg_mul]
  simp_rw [hneg, integral_neg] at hch; linarith

private lemma ten_sub_three_exp_pos_of_gt {s : ℝ} (hs : -1 / 8 < s) :
    0 < 10 - 3 * Real.exp (-4 * s) := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hle : Real.exp (-4 * s) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **Non-Degenerate Intended-Domain Moment Hierarchy Witness (`G = 2`)**:
there exist distinct positive group opacities `ϰ 0 ≠ ϰ 1`, Stefan–Boltzmann-consistent group
Planckians `B`, material energy `ε`, positive non-constant temperature `T`, and strictly positive
space-angle-time anisotropic intensities `I` on `ℝ³ × S² × ℝ` simultaneously satisfying:
1. `SatisfiesMultigroupBTE` and `SatisfiesMEB`;
2. Stage-1 `SatisfiesMultigroupLOQD` and Miften–Larsen `SatisfiesMultigroupLOQDBC`;
3. Stage-2 `SatisfiesEffectiveGreyLOQD`, `SatisfiesEffectiveGreyBC`, `SatisfiesEffectiveGreyMEB`,
   and total energy conservation `∂_t ε(T) + ∂_t E + ∇ · F = 0`;
4. Strictly positive `totalRadEnergy`, nonzero `totalRadFlux`, symmetric positive-semidefinite
   unit-trace `greyEddingtonTensor`, and non-trivial multigroup spectral separation
   `greyOpacityE ≠ greyOpacityB`. -/
theorem exists_nontrivial_moment_hierarchy_solution :
    ∃ (aR : ℝ) (I : Fin 2 → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin 2 → ℝ → ℝ) (ε : ℝ → ℝ)
      (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
      (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      let E := fun g ↦ radEnergyDensity 1 (I g)
      let F := fun g ↦ radFlux (I g)
      let f := fun g ↦ eddingtonTensor (I g)
      let β := fun g r t ↦ boundaryFactor (nGamma r) (I g) r t
      let fluxIn := fun g r t ↦ inflowHalfFlux (nGamma r) (I g) r t
      0 < aR ∧ dGamma.Nonempty ∧ (∀ r ∈ dGamma, ‖nGamma r‖ = 1) ∧
      SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 1 ∧
      SatisfiesMEB I T ε ϰ B Set.univ 1 ∧
      SatisfiesMultigroupLOQD 1 E F f T ϰ B Set.univ 1 ∧
      SatisfiesMultigroupLOQDBC 1 E F β fluxIn dGamma nGamma 1 ∧
      SatisfiesEffectiveGreyLOQD 1 aR (totalRadEnergy E) (totalRadFlux F)
        (greyEddingtonTensor E f) (greyOpacityE ϰ T E) (greyOpacityB ϰ B T)
        (greyOpacityFluxDiag ϰ T F) (greyCompensationVec ϰ T E F) T Set.univ 1 ∧
      SatisfiesEffectiveGreyBC 1 (totalRadEnergy E) (totalRadFlux F)
        (greyBoundaryFactor β E) (totalInflowHalfFlux fluxIn) dGamma nGamma 1 ∧
      SatisfiesEffectiveGreyMEB 1 aR (totalRadEnergy E)
        (greyOpacityE ϰ T E) (greyOpacityB ϰ B T) T ε Set.univ 1 ∧
      (∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun s ↦ ε (T r s)) t + deriv (fun s ↦ totalRadEnergy E r s) t +
          spatialDiv (fun x ↦ totalRadFlux F x t) r = 0) ∧
      (∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < totalRadEnergy E r t ∧ (greyEddingtonTensor E f r t).IsSymm ∧
        (greyEddingtonTensor E f r t).PosSemidef ∧ (greyEddingtonTensor E f r t).trace = 1) ∧
      (∃ r t, t ∈ Set.Icc (0 : ℝ) 1 ∧ totalRadFlux F r t ≠ 0 ∧
        greyOpacityE ϰ T E r t ≠ greyOpacityB ϰ B T r t) := by
  let aR : ℝ := 12 * Real.pi
  let I := witnessIntensity
  let T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ t ↦ Real.sqrt (Real.sqrt (10 - 3 * Real.exp (-4 * t)))
  let ϰ : Fin 2 → ℝ → ℝ := fun g _ ↦ (g : ℝ) + 1
  let B : Fin 2 → ℝ → ℝ := fun g θ ↦ ((g : ℝ) + 1) * θ ^ 4
  let ε : ℝ → ℝ := fun θ ↦ (28 * Real.pi / 3) * θ ^ 4
  let dGamma : Set (EuclideanSpace ℝ (Fin 3)) := {r | r.ofLp 0 = 0}
  let nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ -EuclideanSpace.single 0 1
  have hT_pow4 : ∀ r s, -1 / 8 < s → (T r s) ^ 4 = 10 - 3 * Real.exp (-4 * s) := fun r s hs ↦ by
    have hu : 0 ≤ 10 - 3 * Real.exp (-4 * s) := (ten_sub_three_exp_pos_of_gt hs).le
    have hsq1 : (Real.sqrt (Real.sqrt (10 - 3 * Real.exp (-4 * s)))) ^ 2 =
        Real.sqrt (10 - 3 * Real.exp (-4 * s)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    dsimp [T]
    calc (Real.sqrt (Real.sqrt (10 - 3 * Real.exp (-4 * s)))) ^ 4
        = ((Real.sqrt (Real.sqrt (10 - 3 * Real.exp (-4 * s)))) ^ 2) ^ 2 := by ring
      _ = 10 - 3 * Real.exp (-4 * s) := by rw [hsq1, Real.sq_sqrt hu]
  have hI_cont_all : ∀ g r s, Continuous (fun Ω ↦ I g r Ω s) := fun g r s ↦ by
    have hc0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    have hc1 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
    dsimp [I, witnessIntensity]
    exact continuous_const.add ((continuous_const.mul hc1).mul
      (Real.continuous_cos.comp (continuous_const.sub (hc0.mul continuous_const))))
  have hI_int : ∀ g r s, Integrable (fun Ω ↦ I g r Ω s) (KineticTransport.sphereMeasure 3) :=
    fun g r s ↦ (hI_cont_all g r s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_pos : ∀ g r Ω t, t ∈ Set.Icc (0 : ℝ) 1 → 0 < I g r Ω t := fun g r Ω t ht ↦ by
    have hcg : (1 : ℝ) ≤ (g : ℝ) + 1 := by fin_cases g <;> norm_num
    have hag : (0 : ℝ) < if g = 0 then (1 : ℝ) else 6 := by split_ifs <;> norm_num
    have hexpg : Real.exp (-(((g : ℝ) + 1) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hΩ1 : |Ω.1.ofLp 1| ≤ 1 :=
      (PiLp.norm_apply_le Ω.1 1).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2)
    have hcos : |Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)| ≤ 1 := Real.abs_cos_le_one _
    have hwave_abs : |Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 *
        Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hp1 : Real.exp (-(((g : ℝ) + 1) * t)) * |Ω.1.ofLp 1| ≤ 1 := by
        simpa using mul_le_mul hexpg hΩ1 (abs_nonneg _) zero_le_one
      simpa using mul_le_mul hp1 hcos (abs_nonneg _) zero_le_one
    have hlow := (abs_le.mp hwave_abs).1
    have hexp4 : 0 < (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t) :=
      mul_pos hag (Real.exp_pos _)
    dsimp [I, witnessIntensity]; nlinarith
  have hφ_eval : ∀ g r t, zerothMoment (I g) r t =
      4 * Real.pi * (10 * ((g : ℝ) + 1) +
        (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t)) := fun g r t ↦ by
    have hc0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    have hc1 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
    have hwave_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
        Real.exp (-(((g : ℝ) + 1) * t)) * (Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)))
        (KineticTransport.sphereMeasure 3) :=
      (continuous_const.mul (hc1.mul (Real.continuous_cos.comp
        (continuous_const.sub (hc0.mul continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfun : (fun Ω : KineticTransport.UnitSphere 3 ↦ I g r Ω t) =
        fun Ω ↦ (10 * ((g : ℝ) + 1) + (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t)) +
          Real.exp (-(((g : ℝ) + 1) * t)) *
            (Ω.1.ofLp 1 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) := by
      ext Ω; dsimp [I, witnessIntensity]; ring
    have harea : (KineticTransport.sphereMeasure 3).real Set.univ = 4 * Real.pi := by
      rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]
    rw [zerothMoment_def, hfun, integral_add (integrable_const _) hwave_int, integral_const,
      smul_eq_mul, harea, integral_const_mul, integral_sphere_coord1_mul_cos_eq_zero,
      mul_zero, add_zero]
  have hφ_pos : ∀ g r t, 0 < zerothMoment (I g) r t := fun g r t ↦ by
    rw [hφ_eval g r t]
    have hcg : (1 : ℝ) ≤ (g : ℝ) + 1 := by fin_cases g <;> norm_num
    have hag : (0 : ℝ) < if g = 0 then (1 : ℝ) else 6 := by split_ifs <;> norm_num
    have hexp : 0 < (if g = 0 then (1 : ℝ) else 6) * Real.exp (-4 * t) :=
      mul_pos hag (Real.exp_pos _)
    nlinarith [Real.pi_pos]
  have hE_pos : ∀ g r t, 0 < radEnergyDensity 1 (I g) r t :=
    fun g r t ↦ radEnergyDensity_pos zero_lt_one (hφ_pos g r t)
  have hEtot_pos : ∀ r t, 0 < totalRadEnergy (fun g ↦ radEnergyDensity 1 (I g)) r t :=
    fun r t ↦ totalRadEnergy_pos fun g ↦ hE_pos g r t
  have hB_sum_ne : ∀ r ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ g : Fin 2, B g (T r t) ≠ 0 := fun r _ t ht ↦ by
    have hpos := ten_sub_three_exp_pos_of_gt (by linarith [ht.1] : -1 / 8 < t)
    have hsum : ∑ g : Fin 2, B g (T r t) = 3 * (10 - 3 * Real.exp (-4 * t)) := by
      rw [Fin.sum_univ_two]; dsimp [B]; rw [hT_pow4 r t (by linarith [ht.1])]; ring
    rw [hsum]; positivity
  have hPlanck_sum : ∀ r ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        4 * Real.pi * ∑ g : Fin 2, B g (T r t) = 1 * aR * (T r t) ^ 4 := fun r _ t _ ↦ by
    rw [Fin.sum_univ_two]; dsimp [B, aR]; ring
  have hBTE : SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 1 := by
    rw [satisfiesMultigroupBTE_iff]
    intro g r _ Ω t ht
    have hdt := (witness_hasDerivAt_time g r Ω t).deriv
    have hdr : advectiveDeriv (fun x ↦ I g x Ω t) r Ω =
        (-Real.exp (-(((g : ℝ) + 1) * t)) * Ω.1.ofLp 1 *
          Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)) * Ω.1.ofLp 0 := by
      rw [advectiveDeriv_def, (witness_hasFDerivAt_space g r Ω t).fderiv, smul_apply, smul_eq_mul]
      rfl
    rw [hdt, hdr]; dsimp [I, witnessIntensity, ϰ, B]
    rw [hT_pow4 r t (by linarith [ht.1])]; fin_cases g <;> norm_num <;> ring
  have hMEB : SatisfiesMEB I T ε ϰ B Set.univ 1 := by
    rw [satisfiesMEB_iff]
    intro r _ t ht
    have hε_deriv : deriv (fun s ↦ ε (T r s)) t = 112 * Real.pi * Real.exp (-4 * t) := by
      have heq : (fun s ↦ ε (T r s)) =ᶠ[𝓝 t]
          fun s ↦ (28 * Real.pi / 3) * (10 - 3 * Real.exp (-4 * s)) := by
        filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
        have hs_gt : -1 / 8 < s := by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1, ht.1]
        dsimp [ε]; rw [hT_pow4 r s hs_gt]
      rw [heq.deriv_eq]
      have hexp4 : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
          simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
        convert hlin.exp using 1; ring
      have hd : HasDerivAt (fun s : ℝ ↦ (28 * Real.pi / 3) * (10 - 3 * Real.exp (-4 * s)))
          (112 * Real.pi * Real.exp (-4 * t)) t := by
        convert ((hasDerivAt_const t (10 : ℝ)).fun_sub (hexp4.const_mul 3)).const_mul
          (28 * Real.pi / 3) using 1; ring
      exact hd.deriv
    have harea : (KineticTransport.sphereMeasure 3).real Set.univ = 4 * Real.pi := by
      rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]
    have hg_int : ∀ g : Fin 2,
        ∫ Ω, ϰ g (T r t) * (I g r Ω t - B g (T r t)) ∂(KineticTransport.sphereMeasure 3) =
          ϰ g (T r t) * (zerothMoment (I g) r t - 4 * Real.pi * B g (T r t)) := fun g ↦ by
      rw [integral_const_mul, integral_sub (hI_int g r t) (integrable_const _),
        integral_const, smul_eq_mul, harea, ← zerothMoment_def]
    rw [hε_deriv, Fin.sum_univ_two, hg_int 0, hg_int 1, hφ_eval 0 r t, hφ_eval 1 r t]
    dsimp [ϰ, B]; rw [hT_pow4 r t (by linarith [ht.1])]; norm_num; ring
  have hdt_cont : ∀ g r, Continuous
      (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ deriv (fun τ ↦ I g r p.2 τ) p.1) := fun g r ↦ by
    have hfun : (fun p : ℝ × KineticTransport.UnitSphere 3 ↦ deriv (fun τ ↦ I g r p.2 τ) p.1) =
        fun p ↦ (if g = 0 then (1 : ℝ) else 6) * (-4 * Real.exp (-4 * p.1)) +
          (-(((g : ℝ) + 1)) * Real.exp (-(((g : ℝ) + 1) * p.1)) * p.2.1.ofLp 1 *
              Real.cos (r.ofLp 0 - p.2.1.ofLp 0 * p.1) +
            Real.exp (-(((g : ℝ) + 1) * p.1)) * p.2.1.ofLp 1 *
              (Real.sin (r.ofLp 0 - p.2.1.ofLp 0 * p.1) * p.2.1.ofLp 0)) :=
      funext fun p ↦ (witness_hasDerivAt_time g r p.2 p.1).deriv
    rw [hfun]
    have hc0 : Continuous fun p : ℝ × KineticTransport.UnitSphere 3 ↦ p.2.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_snd)
    have hc1 : Continuous fun p : ℝ × KineticTransport.UnitSphere 3 ↦ p.2.1.ofLp 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp continuous_snd)
    have harg : Continuous fun p : ℝ × KineticTransport.UnitSphere 3 ↦
        r.ofLp 0 - p.2.1.ofLp 0 * p.1 := continuous_const.sub (hc0.mul continuous_fst)
    have hexpg : Continuous fun p : ℝ × KineticTransport.UnitSphere 3 ↦
        Real.exp (-(((g : ℝ) + 1) * p.1)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_fst).neg)
    exact (continuous_const.mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))).add
      ((((continuous_const.mul hexpg).mul hc1).mul (Real.continuous_cos.comp harg)).add
        (((hexpg.mul hc1).mul ((Real.continuous_sin.comp harg).mul hc0))))
  have hdr_cont : ∀ g t, Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        fderiv ℝ (fun y ↦ I g y p.2 t) p.1) := fun g t ↦ by
    have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        fderiv ℝ (fun y ↦ I g y p.2 t) p.1) =
        fun p ↦ (-Real.exp (-(((g : ℝ) + 1) * t)) * p.2.1.ofLp 1 *
            Real.sin (p.1.ofLp 0 - p.2.1.ofLp 0 * t)) •
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      funext fun p ↦ (witness_hasFDerivAt_space g p.1 p.2 t).fderiv
    rw [hfun]
    have hp0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        p.1.ofLp 0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst
    have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        p.2.1.ofLp 0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      (continuous_subtype_val.comp continuous_snd)
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
        p.2.1.ofLp 1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
      (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.mul hc1).mul
      (Real.continuous_sin.comp (hp0.sub (hc0.mul continuous_const))))).smul continuous_const
  have hLOQD := satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE one_ne_zero hBTE
    (fun g r _ t _ ↦ (hφ_pos g r t).ne')
    (fun g r _ _ _ ↦ Eventually.of_forall fun s ↦ hI_cont_all g r s)
    (fun g r _ _ _ ↦ Eventually.of_forall fun s Ω ↦
      (witness_hasDerivAt_time g r Ω s).differentiableAt)
    (fun g r _ t _ _ ↦ (hdt_cont g r).continuousAt)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x ↦ hI_cont_all g x t)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x Ω ↦
      (witness_hasFDerivAt_space g x Ω t).differentiableAt)
    (fun g _ _ t _ _ ↦ (hdr_cont g t).continuousAt)
  have hGreyLOQD := satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupBTE one_ne_zero hBTE
    (fun g r _ t _ ↦ (hφ_pos g r t).ne') (fun r _ t _ ↦ (hEtot_pos r t).ne')
    hB_sum_ne hPlanck_sum
    (fun g r _ _ _ ↦ Eventually.of_forall fun s ↦ hI_cont_all g r s)
    (fun g r _ _ _ ↦ Eventually.of_forall fun s Ω ↦
      (witness_hasDerivAt_time g r Ω s).differentiableAt)
    (fun g r _ t _ _ ↦ (hdt_cont g r).continuousAt)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x ↦ hI_cont_all g x t)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x Ω ↦
      (witness_hasFDerivAt_space g x Ω t).differentiableAt)
    (fun g _ _ t _ _ ↦ (hdr_cont g t).continuousAt)
  have hGreyMEB := satisfiesEffectiveGreyMEB_of_satisfiesMEB one_ne_zero hMEB
    (fun g r _ t _ ↦ hI_int g r t) (fun r _ t _ ↦ (hEtot_pos r t).ne') hB_sum_ne hPlanck_sum
  have hn_unit : ∀ r ∈ dGamma, ‖nGamma r‖ = 1 := fun _ _ ↦ by simp [nGamma]
  have hLOQDBC := satisfiesMultigroupLOQDBC_of_miftenLarsen one_ne_zero
    (Iin := I) (dGamma := dGamma) (nGamma := nGamma) (tEnd := 1)
    (by rw [satisfiesBTEInflowBC_iff]; intro _ _ _ _ _ _ _; rfl)
    (fun r hr h0 ↦ by have := hn_unit r hr; rw [h0, norm_zero] at this; norm_num at this)
    (fun g r _ t _ ↦ hI_int g r t) (fun g r _ t _ ↦ (hφ_pos g r t).ne')
  have hGreyBC := satisfiesEffectiveGreyBC_of_satisfiesMultigroupLOQDBC hLOQDBC
    (fun r _ t _ ↦ (hEtot_pos r t).ne')
  refine ⟨aR, I, T, ϰ, B, ε, dGamma, nGamma, by positivity, ⟨0, by simp [dGamma]⟩, hn_unit,
    hBTE, hMEB, hLOQD, hLOQDBC, hGreyLOQD, hGreyBC, hGreyMEB,
    fun r t ht ↦ total_energy_conservation_of_effectiveGrey hGreyLOQD hGreyMEB
      (Set.mem_univ r) ht,
    fun r t ht ↦ ⟨hEtot_pos r t,
      isSymm_greyEddingtonTensor (fun g ↦ isSymm_eddingtonTensor (I g) r t),
      posSemidef_greyEddingtonTensor (fun g ↦ (hE_pos g r t).le)
        (fun g ↦ posSemidef_eddingtonTensor (fun Ω ↦ (hI_pos g r Ω t ht).le) (hI_int g r t)),
      trace_greyEddingtonTensor_eq_one
        (fun g ↦ trace_eddingtonTensor_eq_one (hI_int g r t) (hφ_pos g r t).ne')
        (hEtot_pos r t).ne'⟩,
    0, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro hF0
    have hcoord1 : (totalRadFlux (fun g ↦ radFlux (I g)) 0 0).ofLp 1 = 8 * Real.pi / 3 := by
      rw [totalRadFlux_def, Fin.sum_univ_two, PiLp.add_apply,
        radFlux_ofLp (hI_int 0 0 0) 1, radFlux_ofLp (hI_int 1 0 0) 1]
      have hf0 : (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 * I 0 0 Ω 0) =
          fun Ω ↦ 11 * Ω.1.ofLp 1 + Ω.1.ofLp 1 * Ω.1.ofLp 1 := by
        ext Ω; dsimp [I, witnessIntensity]; norm_num; ring
      have hf1 : (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 * I 1 0 Ω 0) =
          fun Ω ↦ 26 * Ω.1.ofLp 1 + Ω.1.ofLp 1 * Ω.1.ofLp 1 := by
        ext Ω; dsimp [I, witnessIntensity]; norm_num; ring
      have hc1_cont : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
      have hc1_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1)
          (KineticTransport.sphereMeasure 3) :=
        hc1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc11_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 1 * Ω.1.ofLp 1)
          (KineticTransport.sphereMeasure 3) :=
        (hc1_cont.mul hc1_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsq := KineticTransport.integral_sphere_coord_mul_coord (by omega : 1 ≤ 3) 1 1
      simp only [↓reduceIte, KineticTransport.sphereArea_three] at hsq
      rw [hf0, hf1, integral_add (hc1_int.const_mul 11) hc11_int,
        integral_add (hc1_int.const_mul 26) hc11_int, integral_const_mul, integral_const_mul,
        KineticTransport.integral_sphere_coord_eq_zero 1, hsq]
      ring
    rw [hF0, PiLp.zero_apply] at hcoord1
    linarith [Real.pi_pos]
  · have hE0 : radEnergyDensity 1 (I 0) 0 0 = 44 * Real.pi := by
      rw [radEnergyDensity_eq_inv_mul_zerothMoment, hφ_eval 0 0 0]; norm_num; ring
    have hE1 : radEnergyDensity 1 (I 1) 0 0 = 104 * Real.pi := by
      rw [radEnergyDensity_eq_inv_mul_zerothMoment, hφ_eval 1 0 0]; norm_num; ring
    have hopE : greyOpacityE ϰ T (fun g ↦ radEnergyDensity 1 (I g)) 0 0 = 63 / 37 := by
      rw [greyOpacityE_def, totalRadEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two, hE0, hE1]
      dsimp [ϰ]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; norm_num
    have hopB : greyOpacityB ϰ B T 0 0 = 5 / 3 := by
      rw [greyOpacityB_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [ϰ, B]; rw [hT_pow4 0 0 (by norm_num)]; norm_num
    rw [hopE, hopB]; norm_num

end NontrivialMomentWitness


end Papers.arxiv_2308_15375
