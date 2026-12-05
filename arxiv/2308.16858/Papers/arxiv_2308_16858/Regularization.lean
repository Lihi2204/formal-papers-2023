module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sparsity-Promoting Regularization Functionals and Smooth Potentials

This module formalizes the separable potential plus quadratic regularization functional, the
admissible potential class, the smooth hyperbolic $\ell_1$-type potential, and the nonconvex smooth
Welsh $\ell_0$-type potential from Section 2.2 of Benfenati et al.,
*Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`).

## Main declarations

- `regFunctional`, `convexOn_regFunctional`.
- `IsPotential`, `isPotential_zero`, `IsPotential.deriv_neg`, `IsPotential.deriv_zero`.
- `hyperbolicPotential`, `isPotential_hyperbolic`, `convexOn_hyperbolicPotential`,
  `hasDerivAt_hyperbolicPotential`, `hasDerivAt_deriv_hyperbolicPotential`,
  `lipschitzWith_deriv_hyperbolicPotential`, `contDiff_hyperbolicPotential`.
- `welshPotential`, `isPotential_welsh`, `not_convexOn_welshPotential`,
  `hasDerivAt_welshPotential`, `hasDerivAt_deriv_welshPotential`,
  `lipschitzWith_deriv_welshPotential`, `contDiff_welshPotential`.

## Source correspondence

- Section 2.2, Eq. (7): `regFunctional`, `convexOn_regFunctional`, `IsPotential`,
  `isPotential_zero`.
- Section 2.2, Eq. (8) & Section 2.3, Eq. (14): `hyperbolicPotential`, `isPotential_hyperbolic`,
  `convexOn_hyperbolicPotential`, `hasDerivAt_hyperbolicPotential`,
  `lipschitzWith_deriv_hyperbolicPotential`.
- Section 2.2, Eq. (9) & Section 2.3, Eq. (15): `welshPotential`, `isPotential_welsh`,
  `not_convexOn_welshPotential`, `hasDerivAt_welshPotential`,
  `lipschitzWith_deriv_welshPotential`.
-/

public section

open Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2308_16858

/-! ### Regularization and Sparsity-Promoting Potentials -/

section Regularization

/-- Separable potential plus quadratic regularization functional
`w ↦ ∑ i, φ (w i) + (η / 2) * ‖w‖ ^ 2`. -/
noncomputable def regFunctional {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, φ (w i) + (η / 2) * ‖w‖ ^ 2

/-- Definitional unfolding of `regFunctional`. -/
theorem regFunctional_def {N : ℕ} (φ : ℝ → ℝ) (η : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    regFunctional φ η w = ∑ i : Fin N, φ (w i) + (η / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =] theorem regFunctional_zero {N : ℕ} (φ : ℝ → ℝ) (η : ℝ) :
    regFunctional φ η (0 : EuclideanSpace ℝ (Fin N)) = (N : ℝ) * φ 0 := by
  simp [regFunctional_def]

/-- Coordinatewise sum expansion of `regFunctional`. -/
theorem regFunctional_eq_sum {N : ℕ} (φ : ℝ → ℝ) (η : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    regFunctional φ η w = ∑ i : Fin N, (φ (w i) + (η / 2) * (w i) ^ 2) := by
  rw [regFunctional_def, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_add_distrib]

/-- When `φ` is convex on `ℝ` and `η ≥ 0`, `regFunctional φ η` is convex on
`EuclideanSpace ℝ (Fin N)`. -/
theorem convexOn_regFunctional {N : ℕ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ Set.univ (regFunctional φ η (N := N)) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  rw [regFunctional_eq_sum, regFunctional_eq_sum, regFunctional_eq_sum]
  have hterm : ∀ i : Fin N,
      φ ((a • w₁ + b • w₂) i) + (η / 2) * ((a • w₁ + b • w₂) i) ^ 2 ≤
        a * (φ (w₁ i) + (η / 2) * (w₁ i) ^ 2) + b * (φ (w₂ i) + (η / 2) * (w₂ i) ^ 2) := by
    intro i
    have hφ_i := @hφ.2 (w₁ i) trivial (w₂ i) trivial a b ha hb hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hφ_i ⊢
    have hsq_i : (a * w₁ i + b * w₂ i) ^ 2 ≤ a * (w₁ i) ^ 2 + b * (w₂ i) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      have hsq_id : a * (w₁ i) ^ 2 + b * (w₂ i) ^ 2 - (a * w₁ i + b * w₂ i) ^ 2 =
          a * b * (w₁ i - w₂ i) ^ 2 := by rw [hb_eq]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (w₁ i - w₂ i)]
    nlinarith [div_nonneg hη zero_le_two]
  calc
    ∑ i : Fin N, (φ ((a • w₁ + b • w₂) i) + (η / 2) * ((a • w₁ + b • w₂) i) ^ 2)
      ≤ ∑ i : Fin N, (a * (φ (w₁ i) + (η / 2) * (w₁ i) ^ 2) +
          b * (φ (w₂ i) + (η / 2) * (w₂ i) ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = a • ∑ i : Fin N, (φ (w₁ i) + (η / 2) * (w₁ i) ^ 2) +
          b • ∑ i : Fin N, (φ (w₂ i) + (η / 2) * (w₂ i) ^ 2) := by
        simp only [smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Admissibility predicate for regularization potentials `φ : ℝ → ℝ`: `φ` is even,
differentiable on `ℝ`, and `t ↦ φ (Real.sqrt t)` is concave on `[0, +∞)`. -/
def IsPotential (φ : ℝ → ℝ) : Prop :=
  Function.Even φ ∧ Differentiable ℝ φ ∧ ConcaveOn ℝ (Set.Ici 0) (fun t ↦ φ (Real.sqrt t))

/-- Definitional unfolding of `IsPotential`. -/
theorem isPotential_def (φ : ℝ → ℝ) :
    IsPotential φ ↔
      Function.Even φ ∧ Differentiable ℝ φ ∧ ConcaveOn ℝ (Set.Ici 0) (fun t ↦ φ (Real.sqrt t)) := by
  rfl

@[simp, grind =]
theorem isPotential_iff (φ : ℝ → ℝ) :
    IsPotential φ ↔
      Function.Even φ ∧ Differentiable ℝ φ ∧ ConcaveOn ℝ (Set.Ici 0) (fun t ↦ φ (Real.sqrt t)) := by
  rfl

/-- Evenness extracted from `IsPotential φ`. -/
theorem IsPotential.even {φ : ℝ → ℝ} (hφ : IsPotential φ) : Function.Even φ := by exact hφ.1

/-- Global differentiability extracted from `IsPotential φ`. -/
theorem IsPotential.differentiable {φ : ℝ → ℝ} (hφ : IsPotential φ) : Differentiable ℝ φ := by
  exact hφ.2.1

/-- Concavity of `t ↦ φ (Real.sqrt t)` on `[0, +∞)` extracted from `IsPotential φ`. -/
theorem IsPotential.concaveOn_sqrt {φ : ℝ → ℝ} (hφ : IsPotential φ) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ φ (Real.sqrt t)) := by exact hφ.2.2

/-- The derivative of an admissible potential `φ` is odd. -/
theorem IsPotential.deriv_neg {φ : ℝ → ℝ} (hφ : IsPotential φ) (w : ℝ) :
    deriv φ (-w) = -deriv φ w := by
  have hcomp := (hφ.differentiable (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
  have heq : (φ ∘ fun x : ℝ ↦ -x) = φ := funext fun u ↦ hφ.even u
  rw [heq] at hcomp
  linarith [hcomp.deriv]

/-- The derivative of an admissible potential `φ` vanishes at `0`. -/
theorem IsPotential.deriv_zero {φ : ℝ → ℝ} (hφ : IsPotential φ) : deriv φ 0 = 0 := by
  have h0 := hφ.deriv_neg 0; rw [neg_zero] at h0; linarith

/-- The zero potential `φ = 0` (yielding pure quadratic Tikhonov regularization) satisfies
`IsPotential`. -/
theorem isPotential_zero : IsPotential (0 : ℝ → ℝ) := by
  exact ⟨fun _ ↦ by simp, differentiable_const 0, concaveOn_const 0 (convex_Ici 0)⟩

/-- Hyperbolic smooth `ℓ₁` potential `w ↦ lam * Real.sqrt (w ^ 2 + δ ^ 2)`. -/
noncomputable def hyperbolicPotential (lam δ w : ℝ) : ℝ :=
  lam * Real.sqrt (w ^ 2 + δ ^ 2)

/-- Definitional unfolding of `hyperbolicPotential`. -/
theorem hyperbolicPotential_def (lam δ w : ℝ) :
    hyperbolicPotential lam δ w = lam * Real.sqrt (w ^ 2 + δ ^ 2) := by rfl

@[simp, grind =]
theorem hyperbolicPotential_neg (lam δ w : ℝ) :
    hyperbolicPotential lam δ (-w) = hyperbolicPotential lam δ w := by
  simp [hyperbolicPotential_def]

@[simp, grind =]
theorem hyperbolicPotential_zero (lam : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    hyperbolicPotential lam δ 0 = lam * δ := by
  simp [hyperbolicPotential_def, Real.sqrt_sq hδ]

/-- Derivative of `hyperbolicPotential lam δ` for `δ ≠ 0`. -/
theorem hasDerivAt_hyperbolicPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    HasDerivAt (hyperbolicPotential lam δ) (lam * w / Real.sqrt (w ^ 2 + δ ^ 2)) w := by
  have hpos : 0 < w ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_iff.mpr hδ)
  have hinner : HasDerivAt (fun u : ℝ ↦ u ^ 2 + δ ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).fun_add (hasDerivAt_const w (δ ^ 2))
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + δ ^ 2))
      (w / Real.sqrt (w ^ 2 + δ ^ 2)) w := by
    refine (hinner.sqrt hpos.ne').congr_deriv ?_
    field_simp
  have hmul : HasDerivAt (fun u : ℝ ↦ lam * Real.sqrt (u ^ 2 + δ ^ 2))
      (lam * w / Real.sqrt (w ^ 2 + δ ^ 2)) w := by
    refine (hsqrt.const_mul lam).congr_deriv ?_
    ring
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ hyperbolicPotential_def _ _ _)

/-- Explicit derivative formula for `hyperbolicPotential lam δ`. -/
theorem deriv_hyperbolicPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    deriv (hyperbolicPotential lam δ) w = lam * w / Real.sqrt (w ^ 2 + δ ^ 2) :=
  (hasDerivAt_hyperbolicPotential lam hδ w).deriv

/-- Second derivative of `hyperbolicPotential lam δ` for `δ ≠ 0`. -/
theorem hasDerivAt_deriv_hyperbolicPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    HasDerivAt (deriv (hyperbolicPotential lam δ))
      (lam * δ ^ 2 / (Real.sqrt (w ^ 2 + δ ^ 2)) ^ 3) w := by
  have heq : deriv (hyperbolicPotential lam δ) =
      fun u : ℝ ↦ lam * u / Real.sqrt (u ^ 2 + δ ^ 2) :=
    funext fun u ↦ deriv_hyperbolicPotential lam hδ u
  rw [heq]
  have hpos : 0 < w ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_iff.mpr hδ)
  have hs_ne : Real.sqrt (w ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ lam * u) lam w := by
    simpa using (hasDerivAt_id w).const_mul lam
  have hden_inner : HasDerivAt (fun u : ℝ ↦ u ^ 2 + δ ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).fun_add (hasDerivAt_const w (δ ^ 2))
  have hden : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + δ ^ 2))
      (w / Real.sqrt (w ^ 2 + δ ^ 2)) w := by
    refine (hden_inner.sqrt hpos.ne').congr_deriv ?_
    field_simp
  refine (HasDerivAt.fun_div hnum hden hs_ne).congr_deriv ?_
  have hsq : (Real.sqrt (w ^ 2 + δ ^ 2)) ^ 2 = w ^ 2 + δ ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  rw [hsq]
  ring

/-- For `lam ≥ 0` and `δ > 0`, `hyperbolicPotential lam δ` is an admissible potential. -/
theorem isPotential_hyperbolic {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    IsPotential (hyperbolicPotential lam δ) := by
  refine ⟨fun w ↦ hyperbolicPotential_neg lam δ w,
    fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ.ne' w).differentiableAt, ?_⟩
  have hsqrt_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.sqrt (t + δ ^ 2)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 ≤ x + δ ^ 2 := add_nonneg hx (sq_nonneg δ)
    have hy' : 0 ≤ y + δ ^ 2 := add_nonneg hy (sq_nonneg δ)
    have hlin : a * x + b * y + δ ^ 2 = a * (x + δ ^ 2) + b * (y + δ ^ 2) := by
      calc a * x + b * y + δ ^ 2 = a * x + b * y + (a + b) * δ ^ 2 := by rw [hab, one_mul]
        _ = a * (x + δ ^ 2) + b * (y + δ ^ 2) := by ring
    simp only [smul_eq_mul]
    rw [hlin]
    exact Real.strictConcaveOn_sqrt.concaveOn.2 hx' hy' ha hb hab
  have hsmul : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ lam * Real.sqrt (t + δ ^ 2)) :=
    hsqrt_conc.smul hlam
  refine hsmul.congr fun t ht ↦ ?_
  rw [hyperbolicPotential_def, Real.sq_sqrt ht]

/-- For `lam ≥ 0` and `δ > 0`, `hyperbolicPotential lam δ` is convex on `ℝ`. -/
theorem convexOn_hyperbolicPotential {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (hyperbolicPotential lam δ) := by
  have hf : Differentiable ℝ (hyperbolicPotential lam δ) :=
    fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ.ne' w).differentiableAt
  have hf' : Differentiable ℝ (deriv (hyperbolicPotential lam δ)) :=
    fun w ↦ (hasDerivAt_deriv_hyperbolicPotential lam hδ.ne' w).differentiableAt
  have hnonneg : ∀ w : ℝ, 0 ≤ deriv (deriv (hyperbolicPotential lam δ)) w := fun w ↦ by
    rw [(hasDerivAt_deriv_hyperbolicPotential lam hδ.ne' w).deriv]
    positivity
  exact (monotone_of_deriv_nonneg hf' hnonneg).convexOn_univ_of_deriv hf

/-- For `lam ≥ 0` and `δ > 0`, the derivative of `hyperbolicPotential lam δ` is
`(lam / δ)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_hyperbolicPotential {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    LipschitzWith ⟨lam / δ, div_nonneg hlam hδ.le⟩ (deriv (hyperbolicPotential lam δ)) := by
  have hf' : Differentiable ℝ (deriv (hyperbolicPotential lam δ)) :=
    fun w ↦ (hasDerivAt_deriv_hyperbolicPotential lam hδ.ne' w).differentiableAt
  let K : ℝ≥0 := ⟨lam / δ, div_nonneg hlam hδ.le⟩
  change LipschitzWith K (deriv (hyperbolicPotential lam δ))
  refine lipschitzWith_of_nnNorm_deriv_le hf' fun w ↦ ?_
  rw [← NNReal.coe_le_coe]
  change ‖deriv (deriv (hyperbolicPotential lam δ)) w‖ ≤ lam / δ
  rw [(hasDerivAt_deriv_hyperbolicPotential lam hδ.ne' w).deriv, Real.norm_eq_abs]
  have hpos : 0 < w ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_iff.mpr hδ.ne')
  have hs_pos : 0 < Real.sqrt (w ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [abs_of_nonneg (by positivity)]
  have hle_sq : δ ^ 2 ≤ w ^ 2 + δ ^ 2 := le_add_of_nonneg_left (sq_nonneg w)
  have hδ_le_s : δ ≤ Real.sqrt (w ^ 2 + δ ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt hle_sq
  have hpow : δ ^ 3 ≤ (Real.sqrt (w ^ 2 + δ ^ 2)) ^ 3 := pow_le_pow_left₀ hδ.le hδ_le_s 3
  calc
    lam * δ ^ 2 / (Real.sqrt (w ^ 2 + δ ^ 2)) ^ 3
      ≤ lam * δ ^ 2 / δ ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = lam / δ := by field_simp

/-- For `δ ≠ 0`, `hyperbolicPotential lam δ` is `C¹` on `ℝ`. -/
theorem contDiff_hyperbolicPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiff ℝ 1 (hyperbolicPotential lam δ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ w).differentiableAt,
      continuous_iff_continuousAt.mpr fun w ↦
        (hasDerivAt_deriv_hyperbolicPotential lam hδ w).continuousAt⟩

/-- Welsh smooth `ℓ₀` potential `w ↦ lam * (1 - Real.exp (- (w ^ 2) / (2 * δ ^ 2)))`. -/
noncomputable def welshPotential (lam δ w : ℝ) : ℝ :=
  lam * (1 - Real.exp (-(w ^ 2) / (2 * δ ^ 2)))

/-- Definitional unfolding of `welshPotential`. -/
theorem welshPotential_def (lam δ w : ℝ) :
    welshPotential lam δ w = lam * (1 - Real.exp (-(w ^ 2) / (2 * δ ^ 2))) := by rfl

@[simp, grind =] theorem welshPotential_neg (lam δ w : ℝ) :
    welshPotential lam δ (-w) = welshPotential lam δ w := by simp [welshPotential_def]

@[simp, grind =] theorem welshPotential_zero (lam δ : ℝ) :
    welshPotential lam δ 0 = 0 := by simp [welshPotential_def]

/-- Exact derivative of `welshPotential lam δ` for `δ ≠ 0`. -/
theorem hasDerivAt_welshPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    HasDerivAt (welshPotential lam δ)
      (lam * (w / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2))) w := by
  have harg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (2 * δ ^ 2)) (-(w / δ ^ 2)) w := by
    have hpow : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).fun_neg
    refine (hpow.div_const (2 * δ ^ 2)).congr_deriv ?_
    field_simp
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * δ ^ 2)))
      (Real.exp (-(w ^ 2) / (2 * δ ^ 2)) * (-(w / δ ^ 2))) w := harg.exp
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(u ^ 2) / (2 * δ ^ 2)))
      (-(Real.exp (-(w ^ 2) / (2 * δ ^ 2)) * (-(w / δ ^ 2)))) w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub hexp
  have hmul : HasDerivAt (fun u : ℝ ↦ lam * (1 - Real.exp (-(u ^ 2) / (2 * δ ^ 2))))
      (lam * (w / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2))) w := by
    refine (hsub.const_mul lam).congr_deriv ?_
    ring
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ welshPotential_def _ _ _)

/-- Explicit derivative formula for `welshPotential lam δ`. -/
theorem deriv_welshPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    deriv (welshPotential lam δ) w =
      lam * (w / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2)) :=
  (hasDerivAt_welshPotential lam hδ w).deriv

/-- Second derivative of `welshPotential lam δ` for `δ ≠ 0`. -/
theorem hasDerivAt_deriv_welshPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (w : ℝ) :
    HasDerivAt (deriv (welshPotential lam δ))
      ((lam / δ ^ 2) * (1 - (w / δ) ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2))) w := by
  have heq : deriv (welshPotential lam δ) =
      fun u : ℝ ↦ (lam * (u / δ ^ 2)) * Real.exp (-(u ^ 2) / (2 * δ ^ 2)) :=
    funext fun u ↦ deriv_welshPotential lam hδ u
  rw [heq]
  have hu : HasDerivAt (fun u : ℝ ↦ lam * (u / δ ^ 2)) (lam / δ ^ 2) w := by
    refine ((hasDerivAt_id w).div_const (δ ^ 2)).const_mul lam |>.congr_deriv ?_; ring
  have harg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (2 * δ ^ 2)) (-(w / δ ^ 2)) w := by
    have hpow : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).fun_neg
    refine (hpow.div_const (2 * δ ^ 2)).congr_deriv ?_; field_simp
  have hv : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * δ ^ 2)))
      (Real.exp (-(w ^ 2) / (2 * δ ^ 2)) * (-(w / δ ^ 2))) w := harg.exp
  refine (hu.fun_mul hv).congr_deriv ?_
  field_simp; ring

/-- For `lam ≥ 0` and `δ > 0`, `welshPotential lam δ` is an admissible potential. -/
theorem isPotential_welsh {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    IsPotential (welshPotential lam δ) := by
  refine ⟨fun w ↦ welshPotential_neg lam δ w,
    fun w ↦ (hasDerivAt_welshPotential lam hδ.ne' w).differentiableAt, ?_⟩
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun t : ℝ ↦ lam * (1 - Real.exp (-t / (2 * δ ^ 2)))) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : -(a * x + b * y) / (2 * δ ^ 2) =
        a • (-x / (2 * δ ^ 2)) + b • (-y / (2 * δ ^ 2)) := by
      simp only [smul_eq_mul]; ring
    have hexp := @convexOn_exp.2 (-x / (2 * δ ^ 2)) trivial (-y / (2 * δ ^ 2)) trivial a b ha hb hab
    rw [← hlin] at hexp
    simp only [smul_eq_mul] at hexp ⊢
    have h1 : a * (1 - Real.exp (-x / (2 * δ ^ 2))) + b * (1 - Real.exp (-y / (2 * δ ^ 2))) ≤
        1 - Real.exp (-(a * x + b * y) / (2 * δ ^ 2)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 hlam
    linarith
  refine hconc.congr fun t ht ↦ ?_
  rw [welshPotential_def, Real.sq_sqrt ht]

/-- For `lam > 0` and `δ > 0`, `welshPotential lam δ` is not convex on `ℝ`. -/
theorem not_convexOn_welshPotential {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ¬ ConvexOn ℝ Set.univ (welshPotential lam δ) := by
  intro hconv
  have hmid := @hconv.2 δ trivial (3 * δ) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • δ + (1 / 2 : ℝ) • (3 * δ) = 2 * δ := by simp only [smul_eq_mul]; ring
  rw [hcomb] at hmid
  simp only [welshPotential_def, smul_eq_mul] at hmid
  have e1 : -(δ ^ 2) / (2 * δ ^ 2) = -1 / 2 := by field_simp [hδ.ne']
  have e2 : -((2 * δ) ^ 2) / (2 * δ ^ 2) = -2 := by field_simp [hδ.ne']
  have e3 : -((3 * δ) ^ 2) / (2 * δ ^ 2) = -9 / 2 := by field_simp [hδ.ne']; ring
  rw [e1, e2, e3] at hmid
  have hexp_le : Real.exp (-1 / 2) + Real.exp (-9 / 2) ≤ 2 * Real.exp (-2) := by nlinarith
  have hmul : (Real.exp (-1 / 2) + Real.exp (-9 / 2)) * Real.exp 2 ≤
      (2 * Real.exp (-2)) * Real.exp 2 :=
    mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos 2).le
  have hsum : Real.exp (3 / 2) + Real.exp (-5 / 2) ≤ 2 := by
    have ha : Real.exp (-1 / 2) * Real.exp 2 = Real.exp (3 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hb : Real.exp (-9 / 2) * Real.exp 2 = Real.exp (-5 / 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hc : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hlt1 : (5 / 2 : ℝ) < Real.exp (3 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hpos2 : 0 < Real.exp (-5 / 2) := Real.exp_pos _
  linarith

/-- For `lam ≥ 0` and `δ > 0`, the derivative of `welshPotential lam δ` is `(lam / δ ^ 2)`-Lipschitz
on `ℝ`. -/
theorem lipschitzWith_deriv_welshPotential {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    LipschitzWith ⟨lam / δ ^ 2, div_nonneg hlam (sq_nonneg δ)⟩
      (deriv (welshPotential lam δ)) := by
  have hf' : Differentiable ℝ (deriv (welshPotential lam δ)) :=
    fun w ↦ (hasDerivAt_deriv_welshPotential lam hδ.ne' w).differentiableAt
  let K : ℝ≥0 := ⟨lam / δ ^ 2, div_nonneg hlam (sq_nonneg δ)⟩
  change LipschitzWith K (deriv (welshPotential lam δ))
  refine lipschitzWith_of_nnNorm_deriv_le hf' fun w ↦ ?_
  rw [← NNReal.coe_le_coe]
  change ‖deriv (deriv (welshPotential lam δ)) w‖ ≤ lam / δ ^ 2
  rw [(hasDerivAt_deriv_welshPotential lam hδ.ne' w).deriv, Real.norm_eq_abs]
  set t : ℝ := (w / δ) ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hexp_eq : Real.exp (-(w ^ 2) / (2 * δ ^ 2)) = Real.exp (-(t / 2)) := by
    dsimp [t]; congr 1; field_simp [hδ.ne']
  rw [hexp_eq, mul_assoc, abs_mul, abs_of_nonneg (div_nonneg hlam (sq_nonneg δ))]
  have hbound : |(1 - t) * Real.exp (-(t / 2))| ≤ 1 := by
    have hexp_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
    have habs_le : |1 - t| ≤ Real.exp (t / 2) := abs_le.mpr
      ⟨by linarith [@Real.two_mul_le_exp (t / 2)],
        by linarith [Real.one_le_exp (div_nonneg ht zero_le_two)]⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
    calc |1 - t| * (Real.exp (t / 2))⁻¹
        ≤ Real.exp (t / 2) * (Real.exp (t / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right habs_le (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  calc
    (lam / δ ^ 2) * |(1 - t) * Real.exp (-(t / 2))|
      ≤ (lam / δ ^ 2) * 1 := mul_le_mul_of_nonneg_left hbound (div_nonneg hlam (sq_nonneg δ))
    _ = lam / δ ^ 2 := mul_one _

/-- For `δ ≠ 0`, `welshPotential lam δ` is `C¹` on `ℝ`. -/
theorem contDiff_welshPotential (lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiff ℝ 1 (welshPotential lam δ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun w ↦ (hasDerivAt_welshPotential lam hδ w).differentiableAt,
      continuous_iff_continuousAt.mpr fun w ↦
        (hasDerivAt_deriv_welshPotential lam hδ w).continuousAt⟩

end Regularization

end Papers.arxiv_2308_16858
