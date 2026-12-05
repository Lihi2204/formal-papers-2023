module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import Papers.arxiv_2305_19940.DipoleBiotSavart

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Magnetorelaxometry Measurement Model and Discretization

Formalizes Sections 2.2–2.3 and Section 6 forward-model smoothness of Helin, Hyvönen, Maaninen,
and Puska, *Bayesian design of measurements for magnetorelaxometry imaging* (`arXiv:2305.19940`),
building on `Papers.arxiv_2305_19940.DipoleBiotSavart`.

We formalize the guarded Langevin function and its sharp global cubic linear-regime approximation,
the MNP magnetization and superposition magnetic field, the continuous forward kernel and integral
operator $\mathcal{K}_{\sigma, a, \alpha} : L^2(\Omega) \to L^2(D)$ together with exact
source–sensor reciprocity and Hilbert–Schmidt compactness, the pixel-discretized single-activation
and stacked multi-activation system matrices, `C^∞` smoothness in the activation design parameters,
and a concrete 2D non-vacuity witness.

## Main declarations

* Guarded Langevin function and continuous measurement model:
  `langevin`,
  `abs_langevin_sub_linear_le`,
  `isBigO_langevin_sub_linear`,
  `vecLangevin`,
  `norm_vecLangevin_sub_linear_le`,
  `mnpMagnetization`,
  `superpositionField`,
  `nondiscMeasurement`,
  `nondiscMeasurement_eq_inner_superpositionField`.
* Forward integral kernel, reciprocity, and compactness:
  `mrxiKernel`,
  `nondiscMeasurement_eq_integral_mrxiKernel`,
  `mrxiKernel_swap`,
  `nondiscMeasurement_swap`,
  `memLp_mrxiKernel_of_isBounded`,
  `memLp_mrxiKernel_of_lt_six`,
  `mrxiIntegralOp`,
  `mrxiIntegralOp_apply_ae`,
  `isCompactOperator_mrxiIntegralOp_of_isBounded`,
  `isCompactOperator_mrxiIntegralOp_of_lt_six`.
* Discretized forward matrices, smoothness, and witness:
  `mrxiPixelVec`,
  `mrxiSingleMatrix`,
  `mrxiSingleMeas`,
  `mrxiStackedMatrix`,
  `mrxiStackedMeas`,
  `mrxiSingleMatrix_smul_right`,
  `mrxiSingleMatrix_neg_right`,
  `contDiffAt_mrxiSingleMatrix`,
  `exists_nonvacuous_mrxi_witness_two`.

## Source correspondence

Corresponds to `mrxi_opt.tex`, Section 2 (`\label{sec:mm}`,
lines 171–237) and Section 6 (`\label{sec:numerics}`, lines 484–501):
* `\label{eq:mnp_magnetization}`, `\label{eq:nondisc_measurement}`
  (lines 171–193): `langevin`, `abs_langevin_sub_linear_le`, `isBigO_langevin_sub_linear`,
  `vecLangevin`, `norm_vecLangevin_sub_linear_le`, `mnpMagnetization`, `superpositionField`,
  `nondiscMeasurement`, `nondiscMeasurement_eq_inner_superpositionField`.
* `\label{eq:complete_nondisc_measurement}` and lines 195–207: `mrxiKernel`,
  `nondiscMeasurement_eq_integral_mrxiKernel`, `mrxiKernel_swap`, `nondiscMeasurement_swap`,
  `memLp_mrxiKernel_of_isBounded`, `memLp_mrxiKernel_of_lt_six`, `mrxiIntegralOp`,
  `mrxiIntegralOp_apply_ae`, `isCompactOperator_mrxiIntegralOp_of_isBounded`,
  `isCompactOperator_mrxiIntegralOp_of_lt_six`.
* `\label{eq:disc_meas}`, `\label{eq:ax_final}` (lines 208–237) and lines 488–491:
  `mrxiPixelVec`, `mrxiSingleMatrix`, `mrxiSingleMeas`, `mrxiStackedMatrix`, `mrxiStackedMeas`,
  `mrxiSingleMatrix_smul_right`, `mrxiSingleMatrix_neg_right`, `contDiffAt_mrxiSingleMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19940

open Electromagnetism Filter Function InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 4. Guarded Langevin Function, Magnetization, and Continuous Sensor Measurement -/

section LangevinAndMeasurement

/-- Guarded Langevin function $\mathcal{L}(\tau) = \coth(\tau) - \tau^{-1}$ for $\tau \neq 0$,
continuously extended by $\mathcal{L}(0) = 0$. -/
def langevin (τ : ℝ) : ℝ :=
  if τ = 0 then 0 else Real.cosh τ / Real.sinh τ - 1 / τ

theorem langevin_def (τ : ℝ) :
    langevin τ = if τ = 0 then 0 else Real.cosh τ / Real.sinh τ - 1 / τ := rfl

@[simp, grind =]
theorem langevin_zero : langevin 0 = 0 := by simp [langevin_def]

/-- Evaluation of `langevin τ` away from the origin. -/
theorem langevin_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    langevin τ = Real.cosh τ / Real.sinh τ - 1 / τ := by
  rw [langevin_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hτ

@[simp]
theorem langevin_neg (τ : ℝ) : langevin (-τ) = -langevin τ := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hneg : -τ ≠ 0 := neg_ne_zero.mpr hτ
    rw [langevin_of_ne_zero hneg, langevin_of_ne_zero hτ, Real.cosh_neg, Real.sinh_neg]
    ring

private lemma mono_nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hpos t ht.le)
  intro t ht
  simpa [hf0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma langevin_num_nonpos {t : ℝ} (ht : 0 ≤ t) :
    3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t ≤ 0 := by
  let g₁ : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hd₁ : ∀ u : ℝ, HasDerivAt g₁ (u * Real.sinh u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
    have hval : 1 * Real.cosh u + u * Real.sinh u - Real.cosh u = u * Real.sinh u := by ring
    exact hval ▸ h1
  have hg₁ : ∀ u : ℝ, 0 ≤ u → 0 ≤ g₁ u :=
    mono_nonneg_of_hasDerivAt (by simp [g₁]) hd₁ fun u hu ↦
      mul_nonneg hu (Real.sinh_nonneg_iff.mpr hu)
  let g₀ : ℝ → ℝ := fun u ↦ (3 + u ^ 2) * Real.sinh u - 3 * u * Real.cosh u
  have hd₀ : ∀ u : ℝ, HasDerivAt g₀ (u * g₁ u) u := fun u ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 2) (2 * u) u := by
      have h1 := (hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_pow 2 u)
      have hval : (0 : ℝ) + (2 : ℕ) * u ^ (2 - 1) = 2 * u := by ring
      exact hval ▸ h1
    have h3u : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 u := by
      simpa using (hasDerivAt_id u).const_mul (3 : ℝ)
    have hsub := (hp.mul (Real.hasDerivAt_sinh u)).sub (h3u.mul (Real.hasDerivAt_cosh u))
    have hfn : ((fun x : ℝ ↦ 3 + x ^ 2) * Real.sinh - (fun x : ℝ ↦ 3 * x) * Real.cosh) = g₀ := by
      ext x; rfl
    have hval : 2 * u * Real.sinh u + (3 + u ^ 2) * Real.cosh u -
        (3 * Real.cosh u + 3 * u * Real.sinh u) = u * g₁ u := by
      simp only [g₁]; ring
    rw [hfn, hval] at hsub
    exact hsub
  have hg₀ : 0 ≤ g₀ t := mono_nonneg_of_hasDerivAt (by simp [g₀]) hd₀
    (fun u hu ↦ mul_nonneg hu (hg₁ u hu)) t ht
  dsimp only [g₀] at hg₀
  linarith

private lemma langevin_num_lower {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 45 * t * Real.cosh t + (-45 - 15 * t ^ 2 + t ^ 4) * Real.sinh t := by
  let h₀ : ℝ → ℝ := fun u ↦ 45 * u * Real.cosh u + (-45 - 15 * u ^ 2 + u ^ 4) * Real.sinh u
  let h₁ : ℝ → ℝ :=
    fun u ↦ (-15 * u ^ 2 + u ^ 4) * Real.cosh u + (15 * u + 4 * u ^ 3) * Real.sinh u
  let h₂ : ℝ → ℝ :=
    fun u ↦ (-15 * u + 8 * u ^ 3) * Real.cosh u + (15 - 3 * u ^ 2 + u ^ 4) * Real.sinh u
  let h₃ : ℝ → ℝ :=
    fun u ↦ (21 * u ^ 2 + u ^ 4) * Real.cosh u + (-21 * u + 12 * u ^ 3) * Real.sinh u
  let h₄ : ℝ → ℝ :=
    fun u ↦ (21 * u + 16 * u ^ 3) * Real.cosh u + (-21 + 57 * u ^ 2 + u ^ 4) * Real.sinh u
  let h₅ : ℝ → ℝ :=
    fun u ↦ (105 * u ^ 2 + u ^ 4) * Real.cosh u + (135 * u + 20 * u ^ 3) * Real.sinh u
  have hd_cs : ∀ (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ u : ℝ),
      HasDerivAt
        (fun x : ℝ ↦ (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) * Real.cosh x +
          (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + b₄ * x ^ 4) * Real.sinh x)
        (((a₁ + b₀) + (2 * a₂ + b₁) * u + (3 * a₃ + b₂) * u ^ 2 +
            (4 * a₄ + b₃) * u ^ 3 + b₄ * u ^ 4) * Real.cosh u +
          ((b₁ + a₀) + (2 * b₂ + a₁) * u + (3 * b₃ + a₂) * u ^ 2 +
            (4 * b₄ + a₃) * u ^ 3 + a₄ * u ^ 4) * Real.sinh u) u := by
    intro a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ u
    have hpa : HasDerivAt (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4)
        (a₁ + 2 * a₂ * u + 3 * a₃ * u ^ 2 + 4 * a₄ * u ^ 3) u := by
      have hx1 : HasDerivAt (fun x : ℝ ↦ a₁ * x) a₁ u := by
        simpa using (hasDerivAt_id u).const_mul a₁
      have hx2 : HasDerivAt (fun x : ℝ ↦ a₂ * x ^ 2) (a₂ * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul a₂
      have hx3 : HasDerivAt (fun x : ℝ ↦ a₃ * x ^ 3) (a₃ * (3 * u ^ 2)) u := by
        simpa using (hasDerivAt_pow 3 u).const_mul a₃
      have hx4 : HasDerivAt (fun x : ℝ ↦ a₄ * x ^ 4) (a₄ * (4 * u ^ 3)) u := by
        simpa using (hasDerivAt_pow 4 u).const_mul a₄
      have htot := (((hasDerivAt_const u a₀).add hx1).add hx2).add hx3 |>.add hx4
      have hval : 0 + a₁ + a₂ * (2 * u) + a₃ * (3 * u ^ 2) + a₄ * (4 * u ^ 3) =
          a₁ + 2 * a₂ * u + 3 * a₃ * u ^ 2 + 4 * a₄ * u ^ 3 := by ring
      exact hval ▸ htot
    have hpb : HasDerivAt (fun x : ℝ ↦ b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3 + b₄ * x ^ 4)
        (b₁ + 2 * b₂ * u + 3 * b₃ * u ^ 2 + 4 * b₄ * u ^ 3) u := by
      have hx1 : HasDerivAt (fun x : ℝ ↦ b₁ * x) b₁ u := by
        simpa using (hasDerivAt_id u).const_mul b₁
      have hx2 : HasDerivAt (fun x : ℝ ↦ b₂ * x ^ 2) (b₂ * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul b₂
      have hx3 : HasDerivAt (fun x : ℝ ↦ b₃ * x ^ 3) (b₃ * (3 * u ^ 2)) u := by
        simpa using (hasDerivAt_pow 3 u).const_mul b₃
      have hx4 : HasDerivAt (fun x : ℝ ↦ b₄ * x ^ 4) (b₄ * (4 * u ^ 3)) u := by
        simpa using (hasDerivAt_pow 4 u).const_mul b₄
      have htot := (((hasDerivAt_const u b₀).add hx1).add hx2).add hx3 |>.add hx4
      have hval : 0 + b₁ + b₂ * (2 * u) + b₃ * (3 * u ^ 2) + b₄ * (4 * u ^ 3) =
          b₁ + 2 * b₂ * u + 3 * b₃ * u ^ 2 + 4 * b₄ * u ^ 3 := by ring
      exact hval ▸ htot
    have hprod := (hpa.mul (Real.hasDerivAt_cosh u)).add (hpb.mul (Real.hasDerivAt_sinh u))
    have hval :
        (a₁ + 2 * a₂ * u + 3 * a₃ * u ^ 2 + 4 * a₄ * u ^ 3) * Real.cosh u +
            (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) * Real.sinh u +
          ((b₁ + 2 * b₂ * u + 3 * b₃ * u ^ 2 + 4 * b₄ * u ^ 3) * Real.sinh u +
            (b₀ + b₁ * u + b₂ * u ^ 2 + b₃ * u ^ 3 + b₄ * u ^ 4) * Real.cosh u) =
          ((a₁ + b₀) + (2 * a₂ + b₁) * u + (3 * a₃ + b₂) * u ^ 2 +
              (4 * a₄ + b₃) * u ^ 3 + b₄ * u ^ 4) * Real.cosh u +
            ((b₁ + a₀) + (2 * b₂ + a₁) * u + (3 * b₃ + a₂) * u ^ 2 +
              (4 * b₄ + a₃) * u ^ 3 + a₄ * u ^ 4) * Real.sinh u := by ring
    exact hval ▸ hprod
  have hd₄ : ∀ u, HasDerivAt h₄ (h₅ u) u := fun u ↦ by
    have h := hd_cs 0 21 0 16 0 (-21) 0 57 0 1 u
    have hfn : (fun x : ℝ ↦ (0 + 21 * x + 0 * x ^ 2 + 16 * x ^ 3 + 0 * x ^ 4) * Real.cosh x +
        (-21 + 0 * x + 57 * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * Real.sinh x) = h₄ := by
      ext x; simp only [h₄]; ring
    have hval : ((21 + -21) + (2 * 0 + 0) * u + (3 * 16 + 57) * u ^ 2 +
          (4 * 0 + 0) * u ^ 3 + 1 * u ^ 4) * Real.cosh u +
        ((0 + 0) + (2 * 57 + 21) * u + (3 * 0 + 0) * u ^ 2 +
          (4 * 1 + 16) * u ^ 3 + 0 * u ^ 4) * Real.sinh u = h₅ u := by
      simp only [h₅]; ring
    rw [hfn, hval] at h; exact h
  have hd₃ : ∀ u, HasDerivAt h₃ (h₄ u) u := fun u ↦ by
    have h := hd_cs 0 0 21 0 1 0 (-21) 0 12 0 u
    have hfn : (fun x : ℝ ↦ (0 + 0 * x + 21 * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * Real.cosh x +
        (0 + -21 * x + 0 * x ^ 2 + 12 * x ^ 3 + 0 * x ^ 4) * Real.sinh x) = h₃ := by
      ext x; simp only [h₃]; ring
    have hval : ((0 + 0) + (2 * 21 + -21) * u + (3 * 0 + 0) * u ^ 2 +
          (4 * 1 + 12) * u ^ 3 + 0 * u ^ 4) * Real.cosh u +
        ((-21 + 0) + (2 * 0 + 0) * u + (3 * 12 + 21) * u ^ 2 +
          (4 * 0 + 0) * u ^ 3 + 1 * u ^ 4) * Real.sinh u = h₄ u := by
      simp only [h₄]; ring
    rw [hfn, hval] at h; exact h
  have hd₂ : ∀ u, HasDerivAt h₂ (h₃ u) u := fun u ↦ by
    have h := hd_cs 0 (-15) 0 8 0 15 0 (-3) 0 1 u
    have hfn : (fun x : ℝ ↦ (0 + -15 * x + 0 * x ^ 2 + 8 * x ^ 3 + 0 * x ^ 4) * Real.cosh x +
        (15 + 0 * x + -3 * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * Real.sinh x) = h₂ := by
      ext x; simp only [h₂]; ring
    have hval : ((-15 + 15) + (2 * 0 + 0) * u + (3 * 8 + -3) * u ^ 2 +
          (4 * 0 + 0) * u ^ 3 + 1 * u ^ 4) * Real.cosh u +
        ((0 + 0) + (2 * -3 + -15) * u + (3 * 0 + 0) * u ^ 2 +
          (4 * 1 + 8) * u ^ 3 + 0 * u ^ 4) * Real.sinh u = h₃ u := by
      simp only [h₃]; ring
    rw [hfn, hval] at h; exact h
  have hd₁ : ∀ u, HasDerivAt h₁ (h₂ u) u := fun u ↦ by
    have h := hd_cs 0 0 (-15) 0 1 0 15 0 4 0 u
    have hfn : (fun x : ℝ ↦ (0 + 0 * x + -15 * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * Real.cosh x +
        (0 + 15 * x + 0 * x ^ 2 + 4 * x ^ 3 + 0 * x ^ 4) * Real.sinh x) = h₁ := by
      ext x; simp only [h₁]; ring
    have hval : ((0 + 0) + (2 * -15 + 15) * u + (3 * 0 + 0) * u ^ 2 +
          (4 * 1 + 4) * u ^ 3 + 0 * u ^ 4) * Real.cosh u +
        ((15 + 0) + (2 * 0 + 0) * u + (3 * 4 + -15) * u ^ 2 +
          (4 * 0 + 0) * u ^ 3 + 1 * u ^ 4) * Real.sinh u = h₂ u := by
      simp only [h₂]; ring
    rw [hfn, hval] at h; exact h
  have hd₀ : ∀ u, HasDerivAt h₀ (h₁ u) u := fun u ↦ by
    have h := hd_cs 0 45 0 0 0 (-45) 0 (-15) 0 1 u
    have hfn : (fun x : ℝ ↦ (0 + 45 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) * Real.cosh x +
        (-45 + 0 * x + -15 * x ^ 2 + 0 * x ^ 3 + 1 * x ^ 4) * Real.sinh x) = h₀ := by
      ext x; simp only [h₀]; ring
    have hval : ((45 + -45) + (2 * 0 + 0) * u + (3 * 0 + -15) * u ^ 2 +
          (4 * 0 + 0) * u ^ 3 + 1 * u ^ 4) * Real.cosh u +
        ((0 + 0) + (2 * -15 + 45) * u + (3 * 0 + 0) * u ^ 2 +
          (4 * 1 + 0) * u ^ 3 + 0 * u ^ 4) * Real.sinh u = h₁ u := by
      simp only [h₁]; ring
    rw [hfn, hval] at h; exact h
  have hh₅ : ∀ u, 0 ≤ u → 0 ≤ h₅ u := fun u hu ↦ by
    dsimp only [h₅]
    have hsh : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
    have hch : 0 < Real.cosh u := Real.cosh_pos u
    positivity
  have hh₄ := mono_nonneg_of_hasDerivAt (by simp [h₄]) hd₄ hh₅
  have hh₃ := mono_nonneg_of_hasDerivAt (by simp [h₃]) hd₃ hh₄
  have hh₂ := mono_nonneg_of_hasDerivAt (by simp [h₂]) hd₂ hh₃
  have hh₁ := mono_nonneg_of_hasDerivAt (by simp [h₁]) hd₁ hh₂
  exact mono_nonneg_of_hasDerivAt (by simp [h₀]) hd₀ hh₁ t ht

/-- Sharp global cubic bound `|langevin τ - (1 / 3) * τ| ≤ (1 / 45) * |τ| ^ 3` valid for ALL
`τ ∈ ℝ`. -/
theorem abs_langevin_sub_linear_le (τ : ℝ) :
    |langevin τ - (1 / 3) * τ| ≤ (1 / 45) * |τ| ^ 3 := by
  suffices hpos : ∀ t : ℝ, 0 < t → |langevin t - (1 / 3) * t| ≤ (1 / 45) * t ^ 3 by
    rcases lt_trichotomy τ 0 with hlt | rfl | hgt
    · have h := hpos (-τ) (neg_pos.mpr hlt)
      have hneg_eq : |langevin (-τ) - (1 / 3) * (-τ)| = |langevin τ - (1 / 3) * τ| := by
        rw [langevin_neg, show -langevin τ - 1 / 3 * -τ = -(langevin τ - 1 / 3 * τ) by ring,
          abs_neg]
      rw [hneg_eq, ← abs_of_neg hlt] at h
      exact h
    · simp
    · simpa [abs_of_pos hgt] using hpos τ hgt
  intro t ht
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hden_pos : 0 < 3 * t * Real.sinh t := by positivity
  have hrew : langevin t - (1 / 3) * t =
      (3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t) / (3 * t * Real.sinh t) := by
    rw [langevin_of_ne_zero ht.ne']
    field_simp [ht.ne', hsh_pos.ne']
    ring
  rw [hrew, abs_le]
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hlow := langevin_num_lower ht.le
    linarith
  · have hup : (3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t) / (3 * t * Real.sinh t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (langevin_num_nonpos ht.le) hden_pos.le
    exact hup.trans (by positivity)

/-- Filter `Asymptotics.IsBigO` cubic Taylor asymptotics of `langevin` at the origin. -/
theorem isBigO_langevin_sub_linear :
    (fun τ ↦ langevin τ - (1 / 3) * τ) =O[𝓝 0] (fun τ ↦ |τ| ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 / 45) (Filter.Eventually.of_forall fun τ ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_langevin_sub_linear_le τ

/-- Exact derivative $\mathcal{L}'(0) = 1 / 3$ of the guarded Langevin function at the origin. -/
theorem hasDerivAt_langevin_zero : HasDerivAt langevin (1 / 3) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h : ℝ ↦ h) =O[𝓝 0] (fun h : ℝ ↦ h) := Asymptotics.isBigO_refl _ _
  have h2 : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.trans (by simp)
  have h3 : (fun h : ℝ ↦ h ^ 3) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    simpa [pow_succ'] using h1.mul_isLittleO h2
  have h4 : (fun h : ℝ ↦ langevin (0 + h) - langevin 0 - h • (1 / 3 : ℝ)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (1 / 45) (Filter.Eventually.of_forall fun h ↦ ?_)
    have hb := abs_langevin_sub_linear_le h
    simp only [zero_add, langevin_zero, sub_zero, smul_eq_mul, mul_comm h (1 / 3),
      Real.norm_eq_abs, abs_pow]
    exact hb
  exact h4.trans_isLittleO h3

/-- Global continuity of the guarded Langevin function `langevin : ℝ → ℝ`. -/
theorem continuous_langevin : Continuous langevin := by
  rw [continuous_iff_continuousAt]
  intro τ
  by_cases hτ : τ = 0
  · subst hτ
    exact hasDerivAt_langevin_zero.continuousAt
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hcont_on : ContinuousAt (fun x : ℝ ↦ Real.cosh x / Real.sinh x - 1 / x) τ := by
      have hsh : Real.sinh τ ≠ 0 := Real.sinh_ne_zero.mpr hτ
      exact (Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt hsh).sub
        (continuousAt_const.div continuousAt_id hτ)
    refine hcont_on.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hτ) fun x hx ↦ ?_)
    exact (langevin_of_ne_zero hx).symm

/-- Componentwise Langevin map on `EuclideanSpace ℝ (Fin d)`. -/
def vecLangevin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ langevin (v.ofLp i))

theorem vecLangevin_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecLangevin v = WithLp.toLp 2 (fun i ↦ langevin (v.ofLp i)) := rfl

@[simp, grind =]
theorem ofLp_vecLangevin_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (vecLangevin v).ofLp i = langevin (v.ofLp i) := rfl

@[simp]
theorem vecLangevin_zero {d : ℕ} : vecLangevin (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp

@[simp]
theorem vecLangevin_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecLangevin (-v) = -vecLangevin v := by
  ext i; simp

/-- Continuity of `vecLangevin` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_vecLangevin {d : ℕ} : Continuous (vecLangevin (d := d)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_langevin.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- Dimension-independent Euclidean cubic linear-regime bound for `vecLangevin`:
`‖vecLangevin v - (1 / 3) • v‖ ≤ (1 / 45) * ‖v‖ ^ 3`. -/
theorem norm_vecLangevin_sub_linear_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖vecLangevin v - (1 / 3 : ℝ) • v‖ ≤ (1 / 45) * ‖v‖ ^ 3 := by
  have hsum_cube : ∀ s : Finset (Fin d),
      ∑ i ∈ s, (v.ofLp i ^ 2) ^ 3 ≤ (∑ i ∈ s, v.ofLp i ^ 2) ^ 3 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have ha : 0 ≤ v.ofLp j ^ 2 := sq_nonneg _
      have hb : 0 ≤ ∑ i ∈ s, v.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (v.ofLp j ^ 2), sq_nonneg (∑ i ∈ s, v.ofLp i ^ 2)]
  have hsq : ‖vecLangevin v - (1 / 3 : ℝ) • v‖ ^ 2 ≤ ((1 / 45) * ‖v‖ ^ 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm_v : ∑ i : Fin d, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    calc ∑ i : Fin d, ‖(vecLangevin v - (1 / 3 : ℝ) • v).ofLp i‖ ^ 2
        = ∑ i : Fin d, |langevin (v.ofLp i) - (1 / 3) * v.ofLp i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, ((1 / 45) * |v.ofLp i| ^ 3) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_langevin_sub_linear_le (v.ofLp i)) 2
      _ = (1 / 45) ^ 2 * ∑ i : Fin d, (v.ofLp i ^ 2) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have habs : (|v.ofLp i| ^ 3) ^ 2 = (|v.ofLp i| ^ 2) ^ 3 := by ring
          rw [mul_pow, habs, sq_abs]
      _ ≤ (1 / 45) ^ 2 * (∑ i : Fin d, v.ofLp i ^ 2) ^ 3 := by
          gcongr; exact hsum_cube Finset.univ
      _ = ((1 / 45) * ‖v‖ ^ 3) ^ 2 := by
          rw [hnorm_v]; ring
  have hrhs_nonneg : 0 ≤ (1 / 45 : ℝ) * ‖v‖ ^ 3 := by positivity
  nlinarith [norm_nonneg (vecLangevin v - (1 / 3 : ℝ) • v)]

/-- Nonlinear paramagnetic MNP magnetization field:
$$M(x) = c(x)\, \mathcal{L}\bigl(q B_a(x)\bigr).$$ -/
def mnpMagnetization {d : ℕ} (q : ℝ) (a α : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  c x • vecLangevin (q • dipoleActivationField a α x)

theorem mnpMagnetization_def {d : ℕ} (q : ℝ) (a α : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mnpMagnetization q a α c x = c x • vecLangevin (q • dipoleActivationField a α x) := rfl

@[simp, grind =]
theorem mnpMagnetization_apply {d : ℕ} (q : ℝ) (a α : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mnpMagnetization q a α c x = c x • vecLangevin (q • dipoleActivationField a α x) := rfl

/-- Superposition magnetic field generated outside $\Omega$ by a magnetization density
$M : \mathbb{R}^d \to \mathbb{R}^d$:
$$B_M(w) = \frac{\mu_0}{4\pi} \int_\Omega D(w - x) M(x) \, dx.$$ -/
def superpositionField {d : ℕ} (μ₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (μ₀ / (4 * Real.pi)) • ∫ x in Ω, dipoleTensor (w - x) (M x)

theorem superpositionField_def {d : ℕ} (μ₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    superpositionField μ₀ Ω M w =
      (μ₀ / (4 * Real.pi)) • ∫ x in Ω, dipoleTensor (w - x) (M x) := rfl

@[grind =]
theorem superpositionField_apply {d : ℕ} (μ₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    superpositionField μ₀ Ω M w =
      (μ₀ / (4 * Real.pi)) • ∫ x in Ω, dipoleTensor (w - x) (M x) := rfl

/-- Linearized continuous sensor measurement at location `s` in direction `σ` induced by dipole
activation `(a, α)` and MNP concentration `c`. -/
def nondiscMeasurement {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ⟪σ, dipoleTensor (s - x) (c x • dipoleActivationField a α x)⟫_ℝ

theorem nondiscMeasurement_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    nondiscMeasurement Ω s σ a α c =
      ∫ x in Ω, ⟪σ, dipoleTensor (s - x) (c x • dipoleActivationField a α x)⟫_ℝ := rfl

@[grind =]
theorem nondiscMeasurement_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    nondiscMeasurement Ω s σ a α c =
      ∫ x in Ω, ⟪σ, dipoleTensor (s - x) (c x • dipoleActivationField a α x)⟫_ℝ := rfl

/-- When the vector dipole integrand is Bochner integrable on `Ω`, `nondiscMeasurement` equals
`⟪σ, superpositionField (4 * Real.pi) Ω (fun x ↦ c x • dipoleActivationField a α x) s⟫_ℝ`. -/
theorem nondiscMeasurement_eq_inner_superpositionField {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {s σ a α : EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : IntegrableOn (fun x ↦ dipoleTensor (s - x) (c x • dipoleActivationField a α x))
      Ω volume) :
    nondiscMeasurement Ω s σ a α c =
      ⟪σ, superpositionField (4 * Real.pi) Ω (fun x ↦ c x • dipoleActivationField a α x) s⟫_ℝ := by
  have hpi : (4 * Real.pi) / (4 * Real.pi) = 1 := div_self (by positivity)
  rw [superpositionField_def, hpi, one_smul, nondiscMeasurement_def]
  exact ((innerSL ℝ σ).integral_comp_comm hint)

end LangevinAndMeasurement

/-! ### 5. Complete Continuous Forward Model, Reciprocity, and Compactness -/

section CompleteForwardModel

/-- Continuous MRXI forward integral kernel:
$$\kappa_{\sigma, a, \alpha}(w, x) = \sigma^\top D(w - x) D(x - a) \alpha.$$ -/
def mrxiKernel {d : ℕ} (σ a α w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪σ, dipoleTensor (w - x) (dipoleTensor (x - a) α)⟫_ℝ

theorem mrxiKernel_def {d : ℕ} (σ a α w x : EuclideanSpace ℝ (Fin d)) :
    mrxiKernel σ a α w x = ⟪σ, dipoleTensor (w - x) (dipoleTensor (x - a) α)⟫_ℝ := rfl

@[simp, grind =]
theorem mrxiKernel_apply {d : ℕ} (σ a α w x : EuclideanSpace ℝ (Fin d)) :
    mrxiKernel σ a α w x = ⟪σ, dipoleTensor (w - x) (dipoleTensor (x - a) α)⟫_ℝ := rfl

/-- Complete continuous forward measurement representation:
$$y_{s, \sigma, a, \alpha} = \int_\Omega \kappa_{\sigma, a, \alpha}(s, x)\, c(x)\, dx.$$ -/
theorem nondiscMeasurement_eq_integral_mrxiKernel {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    nondiscMeasurement Ω s σ a α c = ∫ x in Ω, mrxiKernel σ a α s x * c x := by
  rw [nondiscMeasurement_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [mrxiKernel_apply, dipoleActivationField_apply, map_smul, inner_smul_right]
  ring

/-- Exact source–sensor reciprocity of the MRXI kernel:
$$\kappa_{\sigma, a, \alpha}(s, x) = \kappa_{\alpha, s, \sigma}(a, x)$$
for ALL `σ, a, α, s, x`. -/
theorem mrxiKernel_swap {d : ℕ} (σ a α s x : EuclideanSpace ℝ (Fin d)) :
    mrxiKernel σ a α s x = mrxiKernel α s σ a x := by
  rw [mrxiKernel_apply, mrxiKernel_apply, inner_dipoleTensor_symm, real_inner_comm,
    inner_dipoleTensor_symm, ← dipoleTensor_neg (s - x), neg_sub,
    ← dipoleTensor_neg (x - a), neg_sub]

/-- Exact source–sensor reciprocity of the continuous MRXI measurement:
$$y_{s, \sigma, a, \alpha} = y_{a, \alpha, s, \sigma}.$$ -/
theorem nondiscMeasurement_swap {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    nondiscMeasurement Ω s σ a α c = nondiscMeasurement Ω a α s σ c := by
  rw [nondiscMeasurement_eq_integral_mrxiKernel, nondiscMeasurement_eq_integral_mrxiKernel]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mrxiKernel_swap]

/-- Uniform separation `δ₁ > 0` and `δ₂ > 0` when `Bornology.IsBounded D`,
`Disjoint (closure D) (closure Ω)`, and `a ∉ closure Ω`:
`∀ w ∈ D, ∀ x ∈ Ω, δ₁ ≤ ‖w - x‖` and `∀ x ∈ Ω, δ₂ ≤ ‖x - a‖`. -/
theorem exists_pos_separation_of_disjoint_closure {d : ℕ}
    {D Ω : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (hDbdd : Bornology.IsBounded D) (hDisj : Disjoint (closure D) (closure Ω))
    (ha : a ∉ closure Ω) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      (∀ w ∈ D, ∀ x ∈ Ω, δ₁ ≤ ‖w - x‖) ∧ (∀ x ∈ Ω, δ₂ ≤ ‖x - a‖) := by
  have hδ₂ : ∃ δ₂ > (0 : ℝ), ∀ x ∈ Ω, δ₂ ≤ ‖x - a‖ := by
    by_cases hΩe : Ω = ∅
    · subst hΩe; exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
    · have hΩne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩe
      have hpos : 0 < Metric.infDist a Ω := (Metric.infDist_pos_iff_notMem_closure hΩne).mp ha
      refine ⟨Metric.infDist a Ω, hpos, fun x hx ↦ ?_⟩
      simpa [dist_eq_norm_sub'] using Metric.infDist_le_dist_of_mem hx
  have hδ₁ : ∃ δ₁ > (0 : ℝ), ∀ w ∈ D, ∀ x ∈ Ω, δ₁ ≤ ‖w - x‖ := by
    by_cases hDe : D = ∅
    · subst hDe; exact ⟨1, one_pos, fun _ hw ↦ False.elim hw⟩
    · by_cases hΩe : Ω = ∅
      · subst hΩe; exact ⟨1, one_pos, fun _ _ _ hx ↦ False.elim hx⟩
      · have hDne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDe
        have hΩne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩe
        have hcD : IsCompact (closure D) := hDbdd.isCompact_closure
        have hcDne : (closure D).Nonempty := hDne.closure
        have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist w Ω :=
          Metric.continuous_infDist_pt Ω
        obtain ⟨w₀, hw₀, hmin⟩ := hcD.exists_isMinOn hcDne hcont.continuousOn
        have hw₀_not : w₀ ∉ closure Ω := Set.disjoint_left.mp hDisj hw₀
        have hpos : 0 < Metric.infDist w₀ Ω :=
          (Metric.infDist_pos_iff_notMem_closure hΩne).mp hw₀_not
        refine ⟨Metric.infDist w₀ Ω, hpos, fun w hw x hx ↦ ?_⟩
        have h1 : Metric.infDist w₀ Ω ≤ Metric.infDist w Ω := hmin (subset_closure hw)
        have h2 : Metric.infDist w Ω ≤ dist w x := Metric.infDist_le_dist_of_mem hx
        simpa [dist_eq_norm_sub] using h1.trans h2
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂
  exact ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, hδ₁_le, hδ₂_le⟩

/-- Pointwise bound `|mrxiKernel σ a α w x| ≤ 4 * ‖σ‖ * ‖α‖ / (‖w - x‖ ^ 3 * ‖x - a‖ ^ 3)`
valid everywhere on `ℝ^d`. -/
theorem abs_mrxiKernel_le {d : ℕ} (σ a α w x : EuclideanSpace ℝ (Fin d)) :
    |mrxiKernel σ a α w x| ≤ 4 * ‖σ‖ * ‖α‖ / (‖w - x‖ ^ 3 * ‖x - a‖ ^ 3) := by
  rw [mrxiKernel_apply]
  calc |⟪σ, dipoleTensor (w - x) (dipoleTensor (x - a) α)⟫_ℝ|
      ≤ ‖σ‖ * ‖dipoleTensor (w - x) (dipoleTensor (x - a) α)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖σ‖ * (2 * ‖dipoleTensor (x - a) α‖ / ‖w - x‖ ^ 3) := by
        gcongr; exact norm_dipoleTensor_apply_le _ _
    _ ≤ ‖σ‖ * (2 * (2 * ‖α‖ / ‖x - a‖ ^ 3) / ‖w - x‖ ^ 3) := by
        gcongr; exact norm_dipoleTensor_apply_le _ _
    _ = 4 * ‖σ‖ * ‖α‖ / (‖w - x‖ ^ 3 * ‖x - a‖ ^ 3) := by ring

/-- Uniform bound and real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `mrxiKernel` on
`D ×ˢ Ω` when `D` is bounded, `closure D` and `closure Ω` are disjoint, and `a ∉ closure Ω`. -/
theorem abs_mrxiKernel_le_and_contDiffOn {d : ℕ}
    {D Ω : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (σ α : EuclideanSpace ℝ (Fin d))
    (hDbdd : Bornology.IsBounded D) (hDisj : Disjoint (closure D) (closure Ω))
    (ha : a ∉ closure Ω) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ D, ∀ x ∈ Ω, |mrxiKernel σ a α w x| ≤ M) ∧
      ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mrxiKernel σ a α p.1 p.2) (D ×ˢ Ω) := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, h1, h2⟩ :=
    exists_pos_separation_of_disjoint_closure hDbdd hDisj ha
  refine ⟨⟨4 * ‖σ‖ * ‖α‖ / (δ₁ ^ 3 * δ₂ ^ 3), by positivity, fun w hw x hx ↦ ?_⟩, ?_⟩
  · refine (abs_mrxiKernel_le σ a α w x).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hδ₁.le (h1 w hw x hx) 3)
        (pow_le_pow_left₀ hδ₂.le (h2 x hx) 3) (by positivity) (by positivity))
  · intro p hp
    have hwx_ne : p.1 - p.2 ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      exact Set.disjoint_left.mp hDisj (subset_closure hp.1) (heq ▸ subset_closure hp.2)
    have hxa_ne : p.2 - a ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      exact ha (heq ▸ subset_closure hp.2)
    have h1cd : ContDiffAt ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dipoleTensor (q.1 - q.2)) p := by
      have hdk : ContDiffAt ℝ ⊤
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Electromagnetism.dipoleKernel (q.1 - q.2)) p :=
        (Electromagnetism.contDiffAt_dipoleKernel hwx_ne).comp p
          (contDiff_fst.sub contDiff_snd).contDiffAt
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            dipoleTensor (q.1 - q.2)) =
          fun q ↦ (4 * Real.pi) • Electromagnetism.dipoleKernel (q.1 - q.2) :=
        funext fun q ↦ dipoleTensor_def (q.1 - q.2)
      rw [heq]
      exact hdk.const_smul (4 * Real.pi)
    have h2cd : ContDiffAt ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dipoleTensor (q.2 - a) α) p := by
      have hdk : ContDiffAt ℝ ⊤
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Electromagnetism.dipoleKernel (q.2 - a)) p :=
        (Electromagnetism.contDiffAt_dipoleKernel hxa_ne).comp p
          (contDiff_snd.sub contDiff_const).contDiffAt
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            dipoleTensor (q.2 - a)) =
          fun q ↦ (4 * Real.pi) • Electromagnetism.dipoleKernel (q.2 - a) :=
        funext fun q ↦ dipoleTensor_def (q.2 - a)
      exact (heq ▸ hdk.const_smul (4 * Real.pi)).clm_apply contDiffAt_const
    have hfull : ContDiffAt ℝ ⊤
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mrxiKernel σ a α q.1 q.2) p :=
      (innerSL ℝ σ).contDiff.contDiffAt.comp p (h1cd.clm_apply h2cd)
    exact hfull.contDiffWithinAt

private lemma memLp_mrxiKernel_aux_bound {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    (D Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hDbdd : Bornology.IsBounded D) (hDisj : Disjoint (closure D) (closure Ω))
    (ha : a ∉ closure Ω) :
    ∃ (δ₁ δ₂ : ℝ), 0 < δ₁ ∧ 0 < δ₂ ∧
      ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∈ D ×ˢ Ω →
        |mrxiKernel σ a α p.1 p.2| ≤
          4 * ‖σ‖ * ‖α‖ / (δ₁ ^ 3 * (max δ₂ ((‖p.2 - a‖) / 2)) ^ 3) := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, h1, h2⟩ :=
    exists_pos_separation_of_disjoint_closure hDbdd hDisj ha
  refine ⟨δ₁, δ₂ / 2, hδ₁, half_pos hδ₂, fun p hp ↦ ?_⟩
  refine (abs_mrxiKernel_le σ a α p.1 p.2).trans ?_
  have hwx : δ₁ ≤ ‖p.1 - p.2‖ := h1 p.1 hp.1 p.2 hp.2
  have hxa : δ₂ ≤ ‖p.2 - a‖ := h2 p.2 hp.2
  have hmax : max (δ₂ / 2) (‖p.2 - a‖ / 2) ≤ ‖p.2 - a‖ := by
    refine max_le (by linarith) (by linarith [norm_nonneg (p.2 - a)])
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hδ₁.le hwx 3)
      (pow_le_pow_left₀ (by positivity) hmax 3) (by positivity) (by positivity))

private lemma continuousOn_mrxiKernel_prod {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    ContinuousOn (uncurry (mrxiKernel σ a α)) (closure D ×ˢ closure Ω) := by
  intro p hp
  have hwx_ne : p.1 - p.2 ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    exact Set.disjoint_left.mp hDisj hp.1 (heq ▸ hp.2)
  have hxa_ne : p.2 - a ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    exact ha (heq ▸ hp.2)
  have hcd : ContDiffAt ℝ 0
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mrxiKernel σ a α q.1 q.2) p := by
    have h1cd : ContDiffAt ℝ 0
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dipoleTensor (q.1 - q.2)) p := by
      have hdk : ContDiffAt ℝ 0
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Electromagnetism.dipoleKernel (q.1 - q.2)) p :=
        (Electromagnetism.contDiffAt_dipoleKernel hwx_ne).comp p
          (contDiff_fst.sub contDiff_snd).contDiffAt
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            dipoleTensor (q.1 - q.2)) =
          fun q ↦ (4 * Real.pi) • Electromagnetism.dipoleKernel (q.1 - q.2) :=
        funext fun q ↦ dipoleTensor_def (q.1 - q.2)
      rw [heq]
      exact hdk.const_smul (4 * Real.pi)
    have h2cd : ContDiffAt ℝ 0
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dipoleTensor (q.2 - a) α) p := by
      have hdk : ContDiffAt ℝ 0
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Electromagnetism.dipoleKernel (q.2 - a)) p :=
        (Electromagnetism.contDiffAt_dipoleKernel hxa_ne).comp p
          (contDiff_snd.sub contDiff_const).contDiffAt
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            dipoleTensor (q.2 - a)) =
          fun q ↦ (4 * Real.pi) • Electromagnetism.dipoleKernel (q.2 - a) :=
        funext fun q ↦ dipoleTensor_def (q.2 - a)
      exact (heq ▸ hdk.const_smul (4 * Real.pi)).clm_apply contDiffAt_const
    exact (innerSL ℝ σ).contDiff.contDiffAt.comp p (h1cd.clm_apply h2cd)
  exact hcd.continuousAt.continuousWithinAt

private lemma aestronglyMeasurable_mrxiKernel_cl {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    AEStronglyMeasurable (uncurry (mrxiKernel σ a α))
      ((volume.restrict D).prod (volume.restrict Ω)) := by
  have hcont_cl := continuousOn_mrxiKernel_prod σ a α hDisj ha
  rw [Measure.prod_restrict]
  exact (hcont_cl.mono (Set.prod_mono subset_closure subset_closure)).aestronglyMeasurable
    (hDm.prod hΩm)

/-- `MemLp (uncurry (mrxiKernel σ a α)) 2 ((volume.restrict D).prod (volume.restrict Ω))`
for ALL dimensions `d : ℕ` when both `D` and `Ω` are bounded measurable sets with
`Disjoint (closure D) (closure Ω)` and `a ∉ closure Ω`. -/
theorem memLp_mrxiKernel_of_isBounded {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hDbdd : Bornology.IsBounded D) (hΩbdd : Bornology.IsBounded Ω)
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    MemLp (uncurry (mrxiKernel σ a α)) 2 ((volume.restrict D).prod (volume.restrict Ω)) := by
  have hDfin : volume D < ∞ := hDbdd.measure_lt_top
  have hΩfin : volume Ω < ∞ := hΩbdd.measure_lt_top
  have _hDF : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDfin.ne
  have _hΩF : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin.ne
  obtain ⟨M, _, hM⟩ := (abs_mrxiKernel_le_and_contDiffOn σ α hDbdd hDisj ha).1
  have haesm := aestronglyMeasurable_mrxiKernel_cl σ a α hDm hΩm hDisj ha
  refine MemLp.of_bound haesm M ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (hDm.prod hΩm)]
  refine .of_forall fun p hp ↦ ?_
  have hnorm : ‖uncurry (mrxiKernel σ a α) p‖ = |mrxiKernel σ a α p.1 p.2| := Real.norm_eq_abs _
  rw [hnorm]
  exact hM p.1 hp.1 p.2 hp.2

/-- `MemLp (uncurry (mrxiKernel σ a α)) 2 ((volume.restrict D).prod (volume.restrict Ω))`
WITHOUT `Bornology.IsBounded Ω` whenever `d < 6` (covering spatial dimensions `d = 2` and `d =
3`), using `1 / (1 + ‖x - a‖)^6 ∈ L¹(ℝ^d)` for `d < 6`. -/
theorem memLp_mrxiKernel_of_lt_six {d : ℕ} (hd : d < 6) (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hDbdd : Bornology.IsBounded D)
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    MemLp (uncurry (mrxiKernel σ a α)) 2 ((volume.restrict D).prod (volume.restrict Ω)) := by
  have hDfin : volume D < ∞ := hDbdd.measure_lt_top
  have _hDF : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDfin.ne
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hbound⟩ := memLp_mrxiKernel_aux_bound σ a α D Ω hDbdd hDisj ha
  have haesm := aestronglyMeasurable_mrxiKernel_cl σ a α hDm hΩm hDisj ha
  have hint_one :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(6 : ℝ))) volume := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have hint_trans :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x - a‖) ^ (-(6 : ℝ))) volume := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - a) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
    exact (hmp.integrable_comp_emb
      (Homeomorph.subRight a).measurableEmbedding).mpr hint_one
  have hint_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖uncurry (mrxiKernel σ a α) p‖ ^ (2 : ℕ))
      ((volume.restrict D).prod (volume.restrict Ω)) := by
    set C₀ : ℝ := (8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * min δ₂ (1 / 2) ^ 3)) ^ 2
    have hconst_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ C₀) (volume.restrict D) :=
      integrable_const C₀
    have hright_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x - a‖) ^ (-(6 : ℝ)))
        (volume.restrict Ω) :=
      hint_trans.restrict
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        C₀ * (1 + ‖p.2 - a‖) ^ (-(6 : ℝ))) ((volume.restrict D).prod (volume.restrict Ω)) :=
      hconst_int.mul_prod hright_int
    refine hprod_int.mono' (haesm.norm.pow 2) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (hDm.prod hΩm)]
    refine .of_forall fun p hp ↦ ?_
    have hm_pos : 0 < min δ₂ (1 / 2) := lt_min hδ₂ (by norm_num)
    have h1 : min δ₂ (1 / 2) ≤ δ₂ := min_le_left _ _
    have h2 : min δ₂ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hn : 0 ≤ ‖p.2 - a‖ := norm_nonneg _
    have hstep1 : min δ₂ (1 / 2) * (1 + ‖p.2 - a‖) ≤ 2 * max δ₂ (‖p.2 - a‖ / 2) := by
      have hm_le1 : min δ₂ (1 / 2) ≤ max δ₂ (‖p.2 - a‖ / 2) := h1.trans (le_max_left _ _)
      have hm_le2 : min δ₂ (1 / 2) * ‖p.2 - a‖ ≤ (1 / 2) * ‖p.2 - a‖ :=
        mul_le_mul_of_nonneg_right h2 hn
      have hm_le3 : ‖p.2 - a‖ / 2 ≤ max δ₂ (‖p.2 - a‖ / 2) := le_max_right _ _
      linarith
    have hpow_le : (4 * ‖σ‖ * ‖α‖ / (δ₁ ^ 3 * max δ₂ (‖p.2 - a‖ / 2) ^ 3)) ≤
        (8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * min δ₂ (1 / 2) ^ 3)) * (1 + ‖p.2 - a‖) ^ (-3 : ℝ) := by
      have h3 : (min δ₂ (1 / 2) * (1 + ‖p.2 - a‖)) ^ 3 ≤ (2 * max δ₂ (‖p.2 - a‖ / 2)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hstep1 3
      have h1_pos : 0 < 1 + ‖p.2 - a‖ := by positivity
      have hrpow3 : (1 + ‖p.2 - a‖) ^ (-3 : ℝ) = ((1 + ‖p.2 - a‖) ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1_pos.le,
          Real.rpow_natCast]
      have hden_le : δ₁ ^ 3 * (min δ₂ (1 / 2) ^ 3 * (1 + ‖p.2 - a‖) ^ 3) ≤
          8 * (δ₁ ^ 3 * max δ₂ (‖p.2 - a‖ / 2) ^ 3) := by
        have hmul : min δ₂ (1 / 2) ^ 3 * (1 + ‖p.2 - a‖) ^ 3 =
            (min δ₂ (1 / 2) * (1 + ‖p.2 - a‖)) ^ 3 := (mul_pow _ _ 3).symm
        have h8 : (2 * max δ₂ (‖p.2 - a‖ / 2)) ^ 3 = 8 * max δ₂ (‖p.2 - a‖ / 2) ^ 3 := by ring
        nlinarith [pow_pos hδ₁ 3]
      have hstep_div :
          4 * ‖σ‖ * ‖α‖ / (δ₁ ^ 3 * max δ₂ (‖p.2 - a‖ / 2) ^ 3) ≤
            8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * (min δ₂ (1 / 2) ^ 3 * (1 + ‖p.2 - a‖) ^ 3)) := by
        calc 4 * ‖σ‖ * ‖α‖ / (δ₁ ^ 3 * max δ₂ (‖p.2 - a‖ / 2) ^ 3)
            = 8 * (4 * ‖σ‖ * ‖α‖) / (8 * (δ₁ ^ 3 * max δ₂ (‖p.2 - a‖ / 2) ^ 3)) := by ring
          _ ≤ 8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * (min δ₂ (1 / 2) ^ 3 * (1 + ‖p.2 - a‖) ^ 3)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hrhs_rew :
          8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * (min δ₂ (1 / 2) ^ 3 * (1 + ‖p.2 - a‖) ^ 3)) =
            (8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * min δ₂ (1 / 2) ^ 3)) *
              (1 + ‖p.2 - a‖) ^ (-3 : ℝ) := by
        rw [hrpow3]
        field_simp [hδ₁.ne', (lt_min hδ₂ (by norm_num : (0 : ℝ) < 1 / 2)).ne', h1_pos.ne']
      exact hstep_div.trans_eq hrhs_rew
    have habs_le := (hbound p hp).trans hpow_le
    have hsq_rpow : ‖‖uncurry (mrxiKernel σ a α) p‖ ^ (2 : ℕ)‖ =
        |mrxiKernel σ a α p.1 p.2| ^ 2 := by
      have h1 : ‖uncurry (mrxiKernel σ a α) p‖ = |mrxiKernel σ a α p.1 p.2| := Real.norm_eq_abs _
      rw [h1, Real.norm_of_nonneg (sq_nonneg _)]
    have hrhs_eq : C₀ * (1 + ‖p.2 - a‖) ^ (-(6 : ℝ)) =
        ((8 * (4 * ‖σ‖ * ‖α‖) / (δ₁ ^ 3 * min δ₂ (1 / 2) ^ 3)) *
          (1 + ‖p.2 - a‖) ^ (-3 : ℝ)) ^ 2 := by
      have h1_pos : 0 < 1 + ‖p.2 - a‖ := by positivity
      rw [show (-(6 : ℝ)) = (-3 : ℝ) * 2 by norm_num, Real.rpow_mul h1_pos.le, Real.rpow_two]
      dsimp only [C₀]
      ring
    rw [hsq_rpow, hrhs_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  exact (memLp_two_iff_integrable_sq_norm haesm).2 hint_sq

/-- Embedding of `L²(Ω)` into `L²(ℝ^d)` by extending with zero outside a measurable set `Ω`. -/
def lpRestrictEmbed {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (Lp.memLp u)).toLp
          (Ω.indicator u)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have h_ae : (u + v : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
            fun x ↦ u x + v x := Lp.coeFn_add u v
        have h_ae' : ∀ᵐ x ∂volume, x ∈ Ω → (u + v : Lp ℝ 2 (volume.restrict Ω)) x = u x + v x :=
          (ae_restrict_iff' hΩm).mp h_ae
        filter_upwards [h_ae'] with x hx
        by_cases hxΩ : x ∈ Ω
        · simp only [Set.indicator_of_mem hxΩ, Pi.add_apply]
          exact hx hxΩ
        · simp only [Set.indicator_of_notMem hxΩ, Pi.add_apply, add_zero]
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have h_ae : (r • u : Lp ℝ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
            fun x ↦ r * u x := Lp.coeFn_smul r u
        have h_ae' : ∀ᵐ x ∂volume, x ∈ Ω → (r • u : Lp ℝ 2 (volume.restrict Ω)) x = r * u x :=
          (ae_restrict_iff' hΩm).mp h_ae
        filter_upwards [h_ae'] with x hx
        by_cases hxΩ : x ∈ Ω
        · simp only [Set.indicator_of_mem hxΩ, Pi.smul_apply, smul_eq_mul]
          exact hx hxΩ
        · simp only [Set.indicator_of_notMem hxΩ, Pi.smul_apply, smul_eq_mul, mul_zero] }
    1 fun u ↦ by
      rw [one_mul]
      change ‖((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (Lp.memLp u)).toLp
          (Ω.indicator u)‖ ≤ ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]

private lemma lpRestrictEmbed_coeFn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    (lpRestrictEmbed hΩm u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] Ω.indicator u :=
  MemLp.coeFn_toLp (f := Ω.indicator u)
    ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (Lp.memLp u))

/-- Restriction of `L²(ℝ^d)` onto `L²(D)` on a subset `D ⊆ ℝ^d`. -/
def lpRestrictProject {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).restrict D).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        exact ae_restrict_of_ae (Lp.coeFn_add f g)
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        exact ae_restrict_of_ae (Lp.coeFn_smul r f) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖((Lp.memLp f).restrict D).toLp f‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
      exact eLpNorm_restrict_le _ 2 volume D

private lemma lpRestrictProject_coeFn {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (lpRestrictProject D f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).restrict D)

/-- Zero-extension of `mrxiKernel σ a α` from `D ×ˢ Ω` to `ℝ^d × ℝ^d`. -/
def mrxiExtKernel {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    (D Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w x ↦ (D ×ˢ Ω).indicator (uncurry (mrxiKernel σ a α)) (w, x)

theorem mrxiExtKernel_memLp {d : ℕ} {σ a α : EuclideanSpace ℝ (Fin d)}
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hMem : MemLp (uncurry (mrxiKernel σ a α)) 2
      ((volume.restrict D).prod (volume.restrict Ω))) :
    MemLp (uncurry (mrxiExtKernel σ a α D Ω)) 2 (volume.prod volume) := by
  have hns : NullMeasurableSet (D ×ˢ Ω) (volume.prod volume) := (hDm.prod hΩm).nullMeasurableSet
  rw [show uncurry (mrxiExtKernel σ a α D Ω) =
      (D ×ˢ Ω).indicator (uncurry (mrxiKernel σ a α)) from rfl,
    memLp_indicator_iff_restrict hns, ← Measure.prod_restrict]
  exact hMem

/-- Continuous forward integral operator
$$\mathcal{K}_{\sigma, a, \alpha} : L^2(\Omega) \to L^2(D)$$
constructed via `MeasureTheory.regularKernelCLM`. -/
def mrxiIntegralOp {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hMem : MemLp (uncurry (mrxiKernel σ a α)) 2
      ((volume.restrict D).prod (volume.restrict Ω))) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  let hExt : MemLp (uncurry (mrxiExtKernel σ a α D Ω)) 2 (volume.prod volume) :=
    mrxiExtKernel_memLp hDm hΩm hMem
  (lpRestrictProject D).comp
    ((MeasureTheory.regularKernelCLM (mrxiExtKernel σ a α D Ω) 2
      (MeasureTheory.isRegularKernelLp_two_of_memLp hExt)).comp
      (lpRestrictEmbed hΩm))

theorem mrxiIntegralOp_def {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hMem : MemLp (uncurry (mrxiKernel σ a α)) 2
      ((volume.restrict D).prod (volume.restrict Ω))) :
    mrxiIntegralOp σ a α hDm hΩm hMem =
      (lpRestrictProject D).comp
        ((MeasureTheory.regularKernelCLM (mrxiExtKernel σ a α D Ω) 2
          (MeasureTheory.isRegularKernelLp_two_of_memLp
            (mrxiExtKernel_memLp hDm hΩm hMem))).comp
          (lpRestrictEmbed hΩm)) := rfl

/-- Almost-everywhere integral representation of `mrxiIntegralOp` on `D`:
`(mrxiIntegralOp σ a α hDm hΩm hMem u) s = ∫ x in Ω, mrxiKernel σ a α s x * u x` for a.e.
`s ∈ D`. -/
theorem mrxiIntegralOp_apply_ae {d : ℕ} (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hMem : MemLp (uncurry (mrxiKernel σ a α)) 2
      ((volume.restrict D).prod (volume.restrict Ω)))
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    (mrxiIntegralOp σ a α hDm hΩm hMem u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun s ↦ ∫ x in Ω, mrxiKernel σ a α s x * u x := by
  have hExt : MemLp (uncurry (mrxiExtKernel σ a α D Ω)) 2 (volume.prod volume) :=
    mrxiExtKernel_memLp hDm hΩm hMem
  have hreg := MeasureTheory.isRegularKernelLp_two_of_memLp hExt
  have hproj := lpRestrictProject_coeFn D
    (MeasureTheory.regularKernelCLM (mrxiExtKernel σ a α D Ω) 2 hreg (lpRestrictEmbed hΩm u))
  have hker := ae_restrict_of_ae (s := D)
    (MeasureTheory.coeFn_regularKernelCLM hreg (lpRestrictEmbed hΩm u))
  have hmemD := ae_restrict_mem (μ := volume) hDm
  filter_upwards [hproj, hker, hmemD] with s hs_proj hs_ker hsD
  rw [mrxiIntegralOp_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hs_proj, hs_ker]
  have hembed := lpRestrictEmbed_coeFn hΩm u
  have hint_eq : (fun x ↦ mrxiExtKernel σ a α D Ω s x * (lpRestrictEmbed hΩm u :
        EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
      fun x ↦ Ω.indicator (fun x ↦ mrxiKernel σ a α s x * u x) x := by
    filter_upwards [hembed] with x hx
    rw [hx]
    by_cases hxΩ : x ∈ Ω
    · simp [mrxiExtKernel, hsD, hxΩ]
    · simp [mrxiExtKernel, hsD, hxΩ]
  rw [integral_congr_ae hint_eq, integral_indicator hΩm]

/-- Compactness of the continuous MRXI integral operator
$\mathcal{K}_{\sigma, a, \alpha} : L^2(\Omega) \to L^2(D)$ for arbitrary dimension `d`
when `D` and `Ω` are bounded measurable sets with `Disjoint (closure D) (closure Ω)` and
`a ∉ closure Ω`. -/
theorem isCompactOperator_mrxiIntegralOp_of_isBounded {d : ℕ}
    (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hDbdd : Bornology.IsBounded D) (hΩbdd : Bornology.IsBounded Ω)
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    IsCompactOperator (mrxiIntegralOp σ a α hDm hΩm
      (memLp_mrxiKernel_of_isBounded σ a α hDm hΩm hDbdd hΩbdd hDisj ha)) := by
  have hMem := memLp_mrxiKernel_of_isBounded σ a α hDm hΩm hDbdd hΩbdd hDisj ha
  have hExt := mrxiExtKernel_memLp hDm hΩm hMem
  have hreg := MeasureTheory.isRegularKernelLp_two_of_memLp hExt
  have hcomp_core : IsCompactOperator
      (MeasureTheory.regularKernelCLM (mrxiExtKernel σ a α D Ω) 2 hreg) :=
    MeasureTheory.isCompactOperator_regularKernelCLM_two hExt hreg
  rw [mrxiIntegralOp_def]
  exact ((hcomp_core.comp_clm (lpRestrictEmbed hΩm)).clm_comp (lpRestrictProject D))

/-- Compactness of the continuous MRXI integral operator
$\mathcal{K}_{\sigma, a, \alpha} : L^2(\Omega) \to L^2(D)$ WITHOUT `Bornology.IsBounded Ω`
whenever `d < 6` (covering spatial dimensions `d = 2` and `d = 3`). -/
theorem isCompactOperator_mrxiIntegralOp_of_lt_six {d : ℕ} (hd : d < 6)
    (σ a α : EuclideanSpace ℝ (Fin d))
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
    (hDbdd : Bornology.IsBounded D)
    (hDisj : Disjoint (closure D) (closure Ω)) (ha : a ∉ closure Ω) :
    IsCompactOperator (mrxiIntegralOp σ a α hDm hΩm
      (memLp_mrxiKernel_of_lt_six hd σ a α hDm hΩm hDbdd hDisj ha)) := by
  have hMem := memLp_mrxiKernel_of_lt_six hd σ a α hDm hΩm hDbdd hDisj ha
  have hExt := mrxiExtKernel_memLp hDm hΩm hMem
  have hreg := MeasureTheory.isRegularKernelLp_two_of_memLp hExt
  have hcomp_core : IsCompactOperator
      (MeasureTheory.regularKernelCLM (mrxiExtKernel σ a α D Ω) 2 hreg) :=
    MeasureTheory.isCompactOperator_regularKernelCLM_two hExt hreg
  rw [mrxiIntegralOp_def]
  exact ((hcomp_core.comp_clm (lpRestrictEmbed hΩm)).clm_comp (lpRestrictProject D))

end CompleteForwardModel

/-! ### 6. Discretized Measurement Vectors, Single-Activation and Stacked Matrices -/

section Discretization

/-- Pixel-discretized measurement sensitivity vector $k_{s, \sigma, a, \alpha} \in
\mathbb{R}^{N_c}$ with quadrature weight `ω` and pixel centers `x : Fin Nc → EuclideanSpace ℝ
(Fin d)`:
$$(k_{s, \sigma, a, \alpha})_j = \omega\, \kappa_{\sigma, a, \alpha}(s, x_j).$$ -/
def mrxiPixelVec {d Nc : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ a α : EuclideanSpace ℝ (Fin d)) : Fin Nc → ℝ :=
  fun j ↦ ω * mrxiKernel σ a α s (x j)

theorem mrxiPixelVec_def {d Nc : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ a α : EuclideanSpace ℝ (Fin d)) :
    mrxiPixelVec ω x s σ a α = fun j ↦ ω * mrxiKernel σ a α s (x j) := rfl

@[simp, grind =]
theorem mrxiPixelVec_apply {d Nc : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ a α : EuclideanSpace ℝ (Fin d)) (j : Fin Nc) :
    mrxiPixelVec ω x s σ a α j = ω * mrxiKernel σ a α s (x j) := rfl

/-- Single-activation forward matrix $K(p) \in \mathbb{R}^{N_s \times N_c}$ for an activation
pair `p = (a, α)` and fixed sensor array `(s_i, σ_i)` (`i = 1, \dots, N_s`). -/
def mrxiSingleMatrix {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Matrix (Fin Ns) (Fin Nc) ℝ :=
  Matrix.of fun i j ↦ mrxiPixelVec ω x (s i) (σ i) p.1 p.2 j

theorem mrxiSingleMatrix_def {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiSingleMatrix ω x s σ p =
      Matrix.of fun i j ↦ mrxiPixelVec ω x (s i) (σ i) p.1 p.2 j := rfl

@[simp, grind =]
theorem mrxiSingleMatrix_apply {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (i : Fin Ns) (j : Fin Nc) :
    mrxiSingleMatrix ω x s σ p i j = mrxiPixelVec ω x (s i) (σ i) p.1 p.2 j := rfl

/-- Single-activation discretized noiseless measurement vector $y_p = K(p) c \in
\mathbb{R}^{N_s}$. -/
def mrxiSingleMeas {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ) : Fin Ns → ℝ :=
  Matrix.mulVec (mrxiSingleMatrix ω x s σ p) c

theorem mrxiSingleMeas_def {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ) :
    mrxiSingleMeas ω x s σ p c = Matrix.mulVec (mrxiSingleMatrix ω x s σ p) c := rfl

@[simp, grind =]
theorem mrxiSingleMeas_apply {d Nc Ns : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ) (i : Fin Ns) :
    mrxiSingleMeas ω x s σ p c i = ∑ j : Fin Nc, mrxiPixelVec ω x (s i) (σ i) p.1 p.2 j * c j :=
  rfl

/-- Multi-activation stacked forward matrix
$\mathbf{K}(\mathbf{p}_k) \in \mathbb{R}^{(k N_s) \times N_c}$
indexed by `(Fin k × Fin Ns) × Fin Nc`. -/
def mrxiStackedMatrix {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin k × Fin Ns) (Fin Nc) ℝ :=
  Matrix.of fun (m, i) j ↦ mrxiSingleMatrix ω x s σ (p m) i j

theorem mrxiStackedMatrix_def {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mrxiStackedMatrix ω x s σ p =
      Matrix.of fun (m, i) j ↦ mrxiSingleMatrix ω x s σ (p m) i j := rfl

@[simp, grind =]
theorem mrxiStackedMatrix_apply {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (m : Fin k) (i : Fin Ns) (j : Fin Nc) :
    mrxiStackedMatrix ω x s σ p (m, i) j = mrxiSingleMatrix ω x s σ (p m) i j := rfl

/-- Multi-activation stacked noiseless measurement vector
$\mathbf{y}_k = \mathbf{K}(\mathbf{p}_k) c \in \mathbb{R}^{k N_s}$. -/
def mrxiStackedMeas {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ) :
    Fin k × Fin Ns → ℝ :=
  Matrix.mulVec (mrxiStackedMatrix ω x s σ p) c

theorem mrxiStackedMeas_def {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ) :
    mrxiStackedMeas ω x s σ p c = Matrix.mulVec (mrxiStackedMatrix ω x s σ p) c := rfl

@[simp, grind =]
theorem mrxiStackedMeas_apply {d Nc Ns k : ℕ} (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (p : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : Fin Nc → ℝ)
    (m : Fin k) (i : Fin Ns) :
    mrxiStackedMeas ω x s σ p c (m, i) = mrxiSingleMeas ω x s σ (p m) c i := rfl

/-- Linearity of `mrxiSingleMatrix` in the dipole moment `α`:
`mrxiSingleMatrix ω x s σ (a, r • α) = r • mrxiSingleMatrix ω x s σ (a, α)`. -/
theorem mrxiSingleMatrix_smul_right {d Nc Ns : ℕ} (ω : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (a α : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mrxiSingleMatrix ω x s σ (a, r • α) = r • mrxiSingleMatrix ω x s σ (a, α) := by
  ext i j
  simp only [mrxiSingleMatrix_apply, mrxiPixelVec_apply, mrxiKernel_apply, Matrix.smul_apply,
    smul_eq_mul, map_smul, inner_smul_right]
  ring

/-- Orientation reversal negates the single-activation matrix:
`mrxiSingleMatrix ω x s σ (a, -α) = -mrxiSingleMatrix ω x s σ (a, α)`. -/
theorem mrxiSingleMatrix_neg_right {d Nc Ns : ℕ} (ω : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    (a α : EuclideanSpace ℝ (Fin d)) :
    mrxiSingleMatrix ω x s σ (a, -α) = -mrxiSingleMatrix ω x s σ (a, α) := by
  simpa using mrxiSingleMatrix_smul_right ω x s σ a α (-1)

/-- Real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of the design-parameter-to-matrix map
`p ↦ mrxiSingleMatrix ω x s σ p` (with the entrywise matrix norm) whenever the dipole location
`p.1` avoids all pixel centers `x j` (`∀ j, p.1 ≠ x j`). -/
theorem contDiffAt_mrxiSingleMatrix {d Nc Ns : ℕ} (ω : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hp : ∀ j, p.1 ≠ x j) :
    let _ := Matrix.normedAddCommGroup (m := Fin Ns) (n := Fin Nc) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin Ns) (n := Fin Nc) (α := ℝ)
    ContDiffAt ℝ ⊤ (fun q ↦ mrxiSingleMatrix ω x s σ q) p := by
  let _ : NormedAddCommGroup (Matrix (Fin Ns) (Fin Nc) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin Ns) (Fin Nc) ℝ) := Matrix.normedSpace
  let ofCLE : (Fin Ns → Fin Nc → ℝ) ≃L[ℝ] Matrix (Fin Ns) (Fin Nc) ℝ :=
    { toFun := Matrix.of
      invFun := fun M i j ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have hfun : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mrxiSingleMatrix ω x s σ q) =
      ofCLE ∘ fun q i j ↦ mrxiPixelVec ω x (s i) (σ i) q.1 q.2 j := rfl
  rw [hfun]
  refine ofCLE.contDiff.contDiffAt.comp p ?_
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  have hxa : x j - p.1 ≠ 0 := sub_ne_zero.mpr (hp j).symm
  have hd : ContDiffAt ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dipoleTensor (x j - q.1) q.2) p :=
    (ContDiffAt.comp p (g := dipoleTensor) (f := fun q ↦ x j - q.1)
      (contDiffAt_dipoleTensor (n := ⊤) (z := x j - p.1) hxa)
      (contDiff_const.sub contDiff_fst).contDiffAt).clm_apply contDiffAt_snd
  have hk : ContDiffAt ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mrxiKernel (σ i) q.1 q.2 (s i) (x j)) p := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mrxiKernel (σ i) q.1 q.2 (s i) (x j)) =
        fun q ↦ ⟪σ i, dipoleTensor (s i - x j) (dipoleTensor (x j - q.1) q.2)⟫_ℝ := by
      ext q; exact mrxiKernel_apply (σ i) q.1 q.2 (s i) (x j)
    rw [heq]
    exact (innerSL ℝ (σ i)).contDiff.contDiffAt.comp p (contDiffAt_const.clm_apply hd)
  exact contDiffAt_const.mul hk

/-- Concrete two-dimensional non-vacuity witness (`d = 2`):
for the unit ball `Ω = Metric.ball 0 1` and shifted sensor annulus `D = Metric.ball 3 1` in `ℝ²`,
all hypotheses of `isCompactOperator_mrxiIntegralOp_of_lt_six` (`d < 6`, measurable bounded `D`,
measurable `Ω`, disjoint closures, activation `a ∉ closure Ω`) hold jointly, and the resulting
discretized kernel entry `mrxiPixelVec` is strictly nonzero. -/
theorem exists_nonvacuous_mrxi_witness_two :
    ∃ (σ a α s x₀ : EuclideanSpace ℝ (Fin 2))
      (D Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (hDm : MeasurableSet D) (hΩm : MeasurableSet Ω)
      (hDbdd : Bornology.IsBounded D)
      (hDisj : Disjoint (closure D) (closure Ω))
      (ha : a ∉ closure Ω),
      IsCompactOperator (mrxiIntegralOp σ a α hDm hΩm
        (memLp_mrxiKernel_of_lt_six (by norm_num : (2 : ℕ) < 6) σ a α hDm hΩm hDbdd hDisj ha)) ∧
        mrxiPixelVec 1 (fun _ : Fin 1 ↦ x₀) s σ a α 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let a : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  let s : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • e₀
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball s 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hDisj : Disjoint (closure D) (closure Ω) := by
    rw [Set.disjoint_left]
    intro w hwD hwΩ
    have hD_cl : closure D = Metric.closedBall s 1 := closure_ball s one_ne_zero
    have hΩ_cl : closure Ω = Metric.closedBall x₀ 1 := closure_ball x₀ one_ne_zero
    rw [hD_cl] at hwD
    rw [hΩ_cl] at hwΩ
    have h1 : dist s x₀ ≤ dist s w + dist w x₀ := dist_triangle s w x₀
    have h2 : dist s x₀ = 4 := by
      simp [s, x₀, dist_zero_right, norm_smul, he₀_norm]
    have h3 : dist s w ≤ 1 := by simpa [dist_comm] using Metric.mem_closedBall.mp hwD
    have h4 : dist w x₀ ≤ 1 := Metric.mem_closedBall.mp hwΩ
    linarith
  have ha_not : a ∉ closure Ω := by
    intro ha_mem
    have hΩ_cl : closure Ω = Metric.closedBall x₀ 1 := closure_ball x₀ one_ne_zero
    rw [hΩ_cl] at ha_mem
    have hnorm : dist a x₀ ≤ 1 := Metric.mem_closedBall.mp ha_mem
    have h2 : dist a x₀ = 2 := by
      simp [a, x₀, dist_zero_right, norm_smul, he₀_norm]
    linarith
  refine ⟨e₀, a, e₀, s, x₀, D, Ω, measurableSet_ball, measurableSet_ball,
    Metric.isBounded_ball, hDisj, ha_not,
    isCompactOperator_mrxiIntegralOp_of_lt_six (by norm_num) e₀ a e₀
      measurableSet_ball measurableSet_ball Metric.isBounded_ball hDisj ha_not, ?_⟩
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have hx₀a : x₀ - a = -((2 : ℝ) • e₀) := by
    simp only [x₀, a, zero_sub]
  have hsx₀ : s - x₀ = (4 : ℝ) • e₀ := by
    simp only [s, x₀, sub_zero]
  have h1 : dipoleTensor (x₀ - a) e₀ = (1 / 4 : ℝ) • e₀ := by
    rw [hx₀a, dipoleTensor_neg, dipoleTensor_apply]
    simp only [inner_smul_left, he₀_inner, mul_one, norm_smul, he₀_norm,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_smul, RCLike.conj_to_real]
    module
  have h2 : dipoleTensor (s - x₀) ((1 / 4 : ℝ) • e₀) = (1 / 128 : ℝ) • e₀ := by
    rw [hsx₀, map_smul, dipoleTensor_apply]
    simp only [inner_smul_left, he₀_inner, mul_one, norm_smul, he₀_norm,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), smul_smul, RCLike.conj_to_real]
    module
  simp only [mrxiPixelVec_apply, mrxiKernel_apply, one_mul, h1, h2, inner_smul_right,
    he₀_inner, mul_one]
  norm_num

end Discretization

end Papers.arxiv_2305_19940

