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

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hypercomplex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Three-Dimensional Vortex Filament Geometry and Perturbed Local Induction Dynamics

Formalization under standard Lean axioms of Section 2A (`lines 107–240`) of S. V. Talalov, *The
quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*,
`arXiv:2309.01085` (`Talalov_oct24.tex`), covering:
1. **Euclidean cross-product algebra and calculus (`TauCeti.euclidCross`)**:
   `inner_fin3_eq`, orientation volume form, bilinearity, BAC-CAB,
   and derivative rules (`hasDerivAt_euclidCross`, `deriv_euclidCross`).
2. **Dimensional and dimensionless core-flow perturbed LIE**: `evolutionTime`,
   `liaCoupling`, `SatisfiesDimensionalLIE`, `dimlessTau`, `dimlessXi`, `SatisfiesPerturbedLIE`,
   and rescaling equivalences.
3. **Closed-curve floor-kernel representation and centered Bernoulli repair**:
   `HasZeroMeanTangent`, `closedCurveKernel`, `closedCurveFromTangent`, exact antiderivative,
   centroid shift, and `centeredCurveFromTangent`.
4. **Circular vortex ring and local cylindrical orthonormal frame**: `cylEx`, `cylEy`, `cylEz`,
   `cylEr`, `ringTangent₀`, `ringCurve₀`, frame completeness,
   transverse perturbations (`\label{iden_1}` ↔ `\label{j-two}`), `pertVecOfComplex`,
   `complexPertAmp`, **Erratum 1** disproof, and exact solutions of `SatisfiesPerturbedLIE`.

## Main declarations

* `inner_fin3_eq`, `inner_euclidCross_eq_volumeForm`, `euclidCross_euclidCross`,
  `hasDerivAt_euclidCross`, `differentiableAt_euclidCross`, `deriv_euclidCross`
* `evolutionTime`, `liaCoupling`, `liaCoupling_pos`, `SatisfiesDimensionalLIE`, `dimlessTau`,
  `dimlessXi`, `SatisfiesDimensionlessLIE`, `SatisfiesPerturbedLIE`,
  `satisfiesDimensionalLIE_rescale_iff`, `satisfiesDimensionalLIE_rescale_iff_perturbed`,
  `periodic_rescale_iff`
* `HasZeroMeanTangent`, `closedCurveKernel`, `closedCurveFromTangent`,
  `closedCurveFromTangent_periodic_iff`, `closedCurveFromTangent_periodic`,
  `hasDerivAt_closedCurveFromTangent`, `deriv_closedCurveFromTangent`,
  `mean_closedCurveFromTangent`, `centeredCurveKernel`, `centeredCurveFromTangent`,
  `centeredCurveFromTangent_periodic`, `mean_centeredCurveFromTangent`
* `cylEx`, `cylEy`, `cylEz`, `cylEr`, `ringTangent₀`, `ringCurve₀`, `eq_cylFrame_decomp`,
  `inner_ringTangent₀_eq_zero_iff`, `pertVecOfComplex`, `complexPertAmp`,
  `mean_closedCurveFromTangent_ringTangent₀_ne`, `ringCurve₀_eq_centeredCurveFromTangent`,
  `satisfiesPerturbedLIE_ringCurve₀`, `satisfiesPerturbedLIE_rotatingRing`

## Source correspondence

* `Talalov_oct24.tex`:
  `\label{LIE_eq}`, `\label{ten_time}` (`lines 110–127`); `\label{tau_s}`, `\label{LIE_pert}`
  (`lines 144–165`); `\label{proj_r}`, `\label{constr_j_0}` (`lines 166–189`);
  `\label{tang_v}`, `\label{j-two}` (`lines 192–240`).

## Formalization Notes

* `\label{proj_r}` and `\label{int_part}` vs `line 172` and `\label{q_def}` (`lines 168–198`):
  literal `[x] := ⌊x / (2π)⌋` omits `- x / (2π) + 1 / 2`. Under `HasZeroMeanTangent j`, literal
  `\label{proj_r}` equals `(1 / R) • q + ∫ η in 0..ξ, j η` on `[0, 2π)` with `ξ`-mean
  `(1 / R) • q - (1 / (2π)) • ∫ η in 0..(2π), η • j η` (`mean_closedCurveFromTangent`), shifting
  the centroid of `ringTangent₀ φ₀` by `-cylEr φ₀ 0 ≠ 0`
  (`mean_closedCurveFromTangent_ringTangent₀_ne`). The centered Bernoulli kernel
  `centeredCurveKernel` restores unconditional `2π`-periodicity, centroid `(1 / R) • q`
  (`mean_centeredCurveFromTangent`), and `ringCurve₀` (`ringCurve₀_eq_centeredCurveFromTangent`).
-/

@[expose] public section

namespace Papers.arxiv_2309_01085

open EuclideanSpace Matrix MeasureTheory TauCeti WithLp

/-! ### 1. Three-dimensional Euclidean cross-product algebra and calculus -/

section CrossProduct

/-- Explicit three-coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- The scalar triple product `⟪u, TauCeti.euclidCross v w⟫` agrees with `TauCeti`'s
standard-orientation volume form on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_euclidCross_eq_volumeForm (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (euclidCross v w) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![u, v, w] := by
  rw [EuclideanSpace.volumeForm_basisFun_orientation_three, inner_fin3_eq]
  simp only [vec3_dotProduct, ofLp_euclidCross, cross_apply, cons_val_zero, cons_val_one,
    cons_val_two]

@[scoped simp, scoped grind =] theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_smul_left (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_smul_right (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (-u) v = -euclidCross u v := by refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (-v) = -euclidCross u v := by refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring
@[scoped simp, scoped grind =] theorem euclidCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ - u₂) v = euclidCross u₁ v - euclidCross u₂ v := by
  rw [sub_eq_add_neg, euclidCross_add_left, euclidCross_neg_left, ← sub_eq_add_neg]
@[scoped simp, scoped grind =] theorem euclidCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ - v₂) = euclidCross u v₁ - euclidCross u v₂ := by
  rw [sub_eq_add_neg, euclidCross_add_right, euclidCross_neg_right, ← sub_eq_add_neg]

@[scoped simp, scoped grind =] theorem inner_euclidCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (euclidCross u v) = 0 := by
  rw [inner_fin3_eq]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]; ring
@[scoped simp, scoped grind =] theorem inner_euclidCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (euclidCross u v) = 0 := by
  rw [inner_fin3_eq]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]; ring
@[scoped simp, scoped grind =] theorem inner_euclidCross_self_left
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) u = 0 := by rw [real_inner_comm, inner_euclidCross_left]
@[scoped simp, scoped grind =] theorem inner_euclidCross_self_right
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) v = 0 := by rw [real_inner_comm, inner_euclidCross_right]

/-- Cyclic invariance of the Euclidean scalar triple product. -/
theorem inner_euclidCross_rot (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (euclidCross v w) = inner ℝ v (euclidCross w u) := by
  simp only [inner_fin3_eq, euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Vector triple product (BAC-CAB) identity on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidCross_euclidCross (u v w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (euclidCross v w) = inner ℝ u w • v - inner ℝ u v • w := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [inner_fin3_eq] <;> ring

private noncomputable def euclidCrossCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := euclidCross u
          map_add' := euclidCross_add_right u
          map_smul' := fun c v ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by ext v i; simp [euclidCross_add_left]
      map_smul' := fun c u ↦ by ext v i; simp [euclidCross_smul_left] }

/-- Product rule for the derivative of the Euclidean cross product of two curves in `ℝ³`. -/
theorem hasDerivAt_euclidCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ euclidCross (f y) (g y))
      (euclidCross f' (g x) + euclidCross (f x) g') x := by
  simpa [euclidCrossCLM, add_comm] using
    euclidCrossCLM.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)

/-- Differentiability of `y ↦ euclidCross (f y) (g y)` at `x`. -/
theorem differentiableAt_euclidCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ euclidCross (f y) (g y)) x :=
  (hasDerivAt_euclidCross hf.hasDerivAt hg.hasDerivAt).differentiableAt

/-- Leibniz rule for `deriv` of `y ↦ euclidCross (f y) (g y)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem deriv_euclidCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ euclidCross (f y) (g y)) x =
      euclidCross (deriv f x) (g x) + euclidCross (f x) (deriv g x) :=
  (hasDerivAt_euclidCross hf.hasDerivAt hg.hasDerivAt).deriv

end CrossProduct

/-! ### 2. Dimensional LIE and dimensionless core-flow perturbed LIE -/

section LocalInductionEquation

/-- Rescaled evolution time parameter `t* = Γ t / (4π)`. -/
noncomputable def evolutionTime (Γ t : ℝ) : ℝ := Γ * t / (4 * Real.pi)
theorem evolutionTime_def (Γ t : ℝ) : evolutionTime Γ t = Γ * t / (4 * Real.pi) := rfl
@[simp, grind =] theorem evolutionTime_zero_right (Γ : ℝ) : evolutionTime Γ 0 = 0 := by
  simp [evolutionTime]

/-- Derivative of `t ↦ evolutionTime Γ t`. -/
theorem hasDerivAt_evolutionTime (Γ t : ℝ) :
    HasDerivAt (evolutionTime Γ) (Γ / (4 * Real.pi)) t := by
  have h : evolutionTime Γ = fun u ↦ (Γ / (4 * Real.pi)) * u := by
    ext u; simp [evolutionTime, mul_div_right_comm]
  rw [h]; simpa using (hasDerivAt_id t).const_mul (Γ / (4 * Real.pi))

/-- Logarithmic local-induction coupling `ln(L / a)` for cutoff length `L` and core radius `a`. -/
noncomputable def liaCoupling (L a : ℝ) : ℝ := Real.log (L / a)
theorem liaCoupling_def (L a : ℝ) : liaCoupling L a = Real.log (L / a) := rfl

/-- Positivity of `liaCoupling L a` when the core radius satisfies `0 < a` and `a < L`. -/
theorem liaCoupling_pos {L a : ℝ} (ha : 0 < a) (hL : a < L) : 0 < liaCoupling L a :=
  Real.log_pos ((one_lt_div ha).2 hL)

/-- Relation between `liaCoupling` and `ln(2L / a) - 1` (`Talalov_oct24.tex`, `line 125`). -/
theorem liaCoupling_two_mul_div_exp {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    liaCoupling (2 * L / Real.exp 1) a = Real.log (2 * L / a) - 1 := by
  have h2La : 0 < 2 * L / a := div_pos (by positivity) ha
  rw [liaCoupling, div_right_comm, Real.log_div h2La.ne' (Real.exp_pos 1).ne', Real.log_exp]

/-- Dimensional Local Induction Equation (`\label{LIE_eq}` with `\label{ten_time}`) for `r(t, S)`:
differentiable in `t` and twice in `S`, unit speed `‖∂_S r‖ = 1`, and
`∂_t r = (Γ β₁ / (4π)) (∂_S r × ∂_S² r)`. -/
def SatisfiesDimensionalLIE (Γ β₁ : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t S, DifferentiableAt ℝ (fun u ↦ r u S) t) ∧
    (∀ t, Differentiable ℝ (r t)) ∧ (∀ t, Differentiable ℝ (deriv (r t))) ∧
    (∀ t S, ‖deriv (r t) S‖ = 1) ∧
    ∀ t S, deriv (fun u ↦ r u S) t =
      (Γ * β₁ / (4 * Real.pi)) • euclidCross (deriv (r t) S) (deriv (deriv (r t)) S)

theorem satisfiesDimensionalLIE_def (Γ β₁ : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesDimensionalLIE Γ β₁ r =
      ((∀ t S, DifferentiableAt ℝ (fun u ↦ r u S) t) ∧
        (∀ t, Differentiable ℝ (r t)) ∧ (∀ t, Differentiable ℝ (deriv (r t))) ∧
        (∀ t S, ‖deriv (r t) S‖ = 1) ∧
        ∀ t S, deriv (fun u ↦ r u S) t =
          (Γ * β₁ / (4 * Real.pi)) • euclidCross (deriv (r t) S) (deriv (deriv (r t)) S)) := rfl

/-- Dimensionless time parameter `τ = Γ t / (4π R²)`. -/
noncomputable def dimlessTau (Γ R t : ℝ) : ℝ := Γ * t / (4 * Real.pi * R ^ 2)
theorem dimlessTau_def (Γ R t : ℝ) : dimlessTau Γ R t = Γ * t / (4 * Real.pi * R ^ 2) := rfl
@[simp, grind =] theorem dimlessTau_zero_right (Γ R : ℝ) : dimlessTau Γ R 0 = 0 := by
  simp [dimlessTau]

/-- Relation `τ = t* / R²` between dimensionless time and `evolutionTime`. -/
theorem dimlessTau_eq_evolutionTime_div_sq (Γ R t : ℝ) :
    dimlessTau Γ R t = evolutionTime Γ t / R ^ 2 := by rw [dimlessTau, evolutionTime, div_div]

/-- Dimensionless angular arc-length coordinate `ξ = S / R`. -/
noncomputable def dimlessXi (R S : ℝ) : ℝ := S / R
theorem dimlessXi_def (R S : ℝ) : dimlessXi R S = S / R := rfl
@[simp, grind =] theorem dimlessXi_zero_right (R : ℝ) : dimlessXi R 0 = 0 := by simp [dimlessXi]

/-- Shifting `S` by the ring circumference `2π R` shifts `dimlessXi R S` by `2π`. -/
theorem dimlessXi_add_circumference {R : ℝ} (hR : R ≠ 0) (S : ℝ) :
    dimlessXi R (S + 2 * Real.pi * R) = dimlessXi R S + 2 * Real.pi := by
  simp [dimlessXi, add_div, mul_div_cancel_right₀ _ hR]

/-- Unperturbed dimensionless LIE `∂_τ 𝔯 = β₁ (∂_ξ 𝔯 × ∂_ξ² 𝔯)` with unit speed `‖∂_ξ 𝔯‖ = 1`. -/
def SatisfiesDimensionlessLIE (β₁ : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ 𝔯 u ξ) τ) ∧
    (∀ τ, Differentiable ℝ (𝔯 τ)) ∧ (∀ τ, Differentiable ℝ (deriv (𝔯 τ))) ∧
    (∀ τ ξ, ‖deriv (𝔯 τ) ξ‖ = 1) ∧
    ∀ τ ξ, deriv (fun u ↦ 𝔯 u ξ) τ =
      β₁ • euclidCross (deriv (𝔯 τ) ξ) (deriv (deriv (𝔯 τ)) ξ)

theorem satisfiesDimensionlessLIE_def (β₁ : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesDimensionlessLIE β₁ 𝔯 =
      ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ 𝔯 u ξ) τ) ∧
        (∀ τ, Differentiable ℝ (𝔯 τ)) ∧ (∀ τ, Differentiable ℝ (deriv (𝔯 τ))) ∧
        (∀ τ ξ, ‖deriv (𝔯 τ) ξ‖ = 1) ∧
        ∀ τ ξ, deriv (fun u ↦ 𝔯 u ξ) τ =
          β₁ • euclidCross (deriv (𝔯 τ) ξ) (deriv (deriv (𝔯 τ)) ξ)) := rfl

/-- Dimensionless core-flow perturbed LIE for `𝔯(τ, ξ) = r / R`:
`∂_τ 𝔯 = β₁ (∂_ξ 𝔯 × ∂_ξ² 𝔯) + ε ω (2 ∂_ξ³ 𝔯 + 3 ‖∂_ξ² 𝔯‖² ∂_ξ 𝔯)` with `‖∂_ξ 𝔯‖ = 1` and
differentiability in `τ` and up to third order in `ξ`. -/
def SatisfiesPerturbedLIE (β₁ ε ω : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ 𝔯 u ξ) τ) ∧
    (∀ τ, Differentiable ℝ (𝔯 τ)) ∧ (∀ τ, Differentiable ℝ (deriv (𝔯 τ))) ∧
    (∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ)))) ∧ (∀ τ ξ, ‖deriv (𝔯 τ) ξ‖ = 1) ∧
    ∀ τ ξ, deriv (fun u ↦ 𝔯 u ξ) τ =
      β₁ • euclidCross (deriv (𝔯 τ) ξ) (deriv (deriv (𝔯 τ)) ξ) +
        (ε * ω) • ((2 : ℝ) • deriv (deriv (deriv (𝔯 τ))) ξ +
          (3 * ‖deriv (deriv (𝔯 τ)) ξ‖ ^ 2) • deriv (𝔯 τ) ξ)

theorem satisfiesPerturbedLIE_def (β₁ ε ω : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesPerturbedLIE β₁ ε ω 𝔯 =
      ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ 𝔯 u ξ) τ) ∧
        (∀ τ, Differentiable ℝ (𝔯 τ)) ∧ (∀ τ, Differentiable ℝ (deriv (𝔯 τ))) ∧
        (∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ)))) ∧ (∀ τ ξ, ‖deriv (𝔯 τ) ξ‖ = 1) ∧
        ∀ τ ξ, deriv (fun u ↦ 𝔯 u ξ) τ =
          β₁ • euclidCross (deriv (𝔯 τ) ξ) (deriv (deriv (𝔯 τ)) ξ) +
            (ε * ω) • ((2 : ℝ) • deriv (deriv (deriv (𝔯 τ))) ξ +
              (3 * ‖deriv (deriv (𝔯 τ)) ξ‖ ^ 2) • deriv (𝔯 τ) ξ)) := rfl

@[simp, grind =]
theorem satisfiesPerturbedLIE_zero_eps_iff (β₁ ω : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesPerturbedLIE β₁ 0 ω 𝔯 ↔
      SatisfiesDimensionlessLIE β₁ 𝔯 ∧ ∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ))) := by
  simp only [SatisfiesPerturbedLIE, SatisfiesDimensionlessLIE, zero_mul, zero_smul, add_zero]; tauto

@[simp, grind =]
theorem satisfiesPerturbedLIE_zero_omega_iff (β₁ ε : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesPerturbedLIE β₁ ε 0 𝔯 ↔
      SatisfiesDimensionlessLIE β₁ 𝔯 ∧ ∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ))) := by
  simp only [SatisfiesPerturbedLIE, SatisfiesDimensionlessLIE, mul_zero, zero_smul, add_zero]; tauto

private lemma hasDerivAt_dimlessTau (Γ R t : ℝ) :
    HasDerivAt (dimlessTau Γ R) (Γ / (4 * Real.pi * R ^ 2)) t := by
  have h : dimlessTau Γ R = fun u ↦ (Γ / (4 * Real.pi * R ^ 2)) * u := by
    ext u; simp [dimlessTau, mul_div_right_comm]
  rw [h]; simpa using (hasDerivAt_id t).const_mul (Γ / (4 * Real.pi * R ^ 2))

private lemma hasDerivAt_dimlessXi (R S : ℝ) : HasDerivAt (dimlessXi R) (1 / R) S := by
  have h : dimlessXi R = fun u ↦ (1 / R) * u := by ext u; simp [dimlessXi, div_eq_inv_mul]
  rw [h]; simpa using (hasDerivAt_id S).const_mul (1 / R)

private lemma deriv_rescale_S {R : ℝ} (hR : R ≠ 0) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : Differentiable ℝ g) :
    deriv (fun S ↦ R • g (dimlessXi R S)) = fun S ↦ deriv g (dimlessXi R S) := by
  ext S
  have hd : HasDerivAt (fun u ↦ R • g (dimlessXi R u))
      (R • ((1 / R) • deriv g (dimlessXi R S))) S :=
    ((hg (dimlessXi R S)).hasDerivAt.scomp S (hasDerivAt_dimlessXi R S)).const_smul R
  rw [hd.deriv, smul_smul, mul_one_div_cancel hR, one_smul]

private lemma deriv2_rescale_S {R : ℝ} (hR : R ≠ 0) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)) (S : ℝ) :
    deriv (deriv (fun u ↦ R • g (dimlessXi R u))) S =
      (1 / R) • deriv (deriv g) (dimlessXi R S) := by
  rw [deriv_rescale_S hR hg]
  exact ((hg' (dimlessXi R S)).hasDerivAt.scomp S (hasDerivAt_dimlessXi R S)).deriv

/-- Exact rescaling equivalence between the dimensional LIE for
`r(t, S) = R • 𝔯(dimlessTau Γ R t, dimlessXi R S)` and the unperturbed dimensionless LIE for `𝔯`
under `0 < R` and `Γ ≠ 0`. -/
theorem satisfiesDimensionalLIE_rescale_iff {Γ R β₁ : ℝ} (hR : 0 < R) (hΓ : Γ ≠ 0)
    (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesDimensionalLIE Γ β₁ (fun t S ↦ R • 𝔯 (dimlessTau Γ R t) (dimlessXi R S)) ↔
      SatisfiesDimensionlessLIE β₁ 𝔯 := by
  have hR0 : R ≠ 0 := hR.ne'
  have h4pi : 4 * Real.pi ≠ 0 := mul_ne_zero four_ne_zero Real.pi_ne_zero
  let cτ : ℝ := Γ / (4 * Real.pi * R ^ 2)
  let invTau : ℝ → ℝ := fun τ ↦ (4 * Real.pi * R ^ 2 / Γ) * τ
  have hTau_inv : ∀ τ, dimlessTau Γ R (invTau τ) = τ := fun τ ↦ by
    simp only [dimlessTau, invTau]; field_simp
  have hXi_inv : ∀ ξ, dimlessXi R (R * ξ) = ξ := fun ξ ↦ by
    simp [dimlessXi, mul_div_cancel_left₀ _ hR0]
  constructor
  · rintro ⟨ht_diff, hS_diff, hS2_diff, hnorm, hpde⟩
    have h𝔯_τ : ∀ τ ξ, DifferentiableAt ℝ (fun u ↦ 𝔯 u ξ) τ := fun τ ξ ↦ by
      have heq : (fun u ↦ 𝔯 u ξ) = fun u ↦
          R⁻¹ • (R • 𝔯 (dimlessTau Γ R (invTau u)) (dimlessXi R (R * ξ))) := by
        ext u; rw [hTau_inv, hXi_inv, inv_smul_smul₀ hR0]
      rw [heq]
      exact ((ht_diff (invTau τ) (R * ξ)).comp τ (differentiableAt_id.const_mul _)).const_smul R⁻¹
    have h𝔯_ξ : ∀ τ, Differentiable ℝ (𝔯 τ) := fun τ ξ ↦ by
      have heq : 𝔯 τ = fun u ↦
          R⁻¹ • (R • 𝔯 (dimlessTau Γ R (invTau τ)) (dimlessXi R (R * u))) := by
        ext u; rw [hTau_inv, hXi_inv, inv_smul_smul₀ hR0]
      rw [heq]
      exact ((hS_diff (invTau τ) (R * ξ)).comp ξ (differentiableAt_id.const_mul R)).const_smul R⁻¹
    have h𝔯_ξ2 : ∀ τ, Differentiable ℝ (deriv (𝔯 τ)) := fun τ ξ ↦ by
      have hsub : DifferentiableAt ℝ
          (deriv (fun S ↦ R • 𝔯 (dimlessTau Γ R (invTau τ)) (dimlessXi R S))) (R * ξ) :=
        hS2_diff (invTau τ) (R * ξ)
      rw [hTau_inv τ, deriv_rescale_S hR0 (h𝔯_ξ τ)] at hsub
      have heq : deriv (𝔯 τ) = fun u ↦ deriv (𝔯 τ) (dimlessXi R (R * u)) := by
        ext u; rw [hXi_inv]
      rw [heq]; exact hsub.comp ξ (differentiableAt_id.const_mul R)
    refine ⟨h𝔯_τ, h𝔯_ξ, h𝔯_ξ2, fun τ ξ ↦ ?_, fun τ ξ ↦ ?_⟩
    · have hn : ‖deriv (fun S ↦ R • 𝔯 (dimlessTau Γ R (invTau τ)) (dimlessXi R S)) (R * ξ)‖ = 1 :=
        hnorm (invTau τ) (R * ξ)
      rw [hTau_inv τ, deriv_rescale_S hR0 (h𝔯_ξ τ)] at hn; simpa [hXi_inv] using hn
    · have hp : deriv (fun u ↦ R • 𝔯 (dimlessTau Γ R u) (dimlessXi R (R * ξ))) (invTau τ) =
          (Γ * β₁ / (4 * Real.pi)) • euclidCross
            (deriv (fun S ↦ R • 𝔯 (dimlessTau Γ R (invTau τ)) (dimlessXi R S)) (R * ξ))
            (deriv (deriv (fun S ↦ R • 𝔯 (dimlessTau Γ R (invTau τ)) (dimlessXi R S))) (R * ξ)) :=
        hpde (invTau τ) (R * ξ)
      have ht_eq : deriv (fun u ↦ R • 𝔯 (dimlessTau Γ R u) (dimlessXi R (R * ξ))) (invTau τ) =
          (Γ / (4 * Real.pi * R)) • deriv (fun u ↦ 𝔯 u ξ) τ := by
        rw [hXi_inv]
        have hd : HasDerivAt (fun u ↦ R • 𝔯 (dimlessTau Γ R u) ξ)
            (R • (cτ • deriv (fun u ↦ 𝔯 u ξ) (dimlessTau Γ R (invTau τ)))) (invTau τ) :=
          (((h𝔯_τ _ ξ).hasDerivAt.scomp (invTau τ)
            (hasDerivAt_dimlessTau Γ R (invTau τ)))).const_smul R
        rw [hd.deriv, hTau_inv, smul_smul]; congr 1; simp only [cτ]; field_simp
      rw [ht_eq, hTau_inv τ, deriv2_rescale_S hR0 (h𝔯_ξ τ) (h𝔯_ξ2 τ),
        deriv_rescale_S hR0 (h𝔯_ξ τ)] at hp
      dsimp only at hp; rw [hXi_inv, euclidCross_smul_right, smul_smul] at hp
      have hscale : Γ / (4 * Real.pi * R) ≠ 0 := div_ne_zero hΓ (mul_ne_zero h4pi hR0)
      have hrhs : Γ * β₁ / (4 * Real.pi) * (1 / R) = Γ / (4 * Real.pi * R) * β₁ := by field_simp
      rw [hrhs, ← smul_smul] at hp; exact (smul_right_inj hscale).mp hp
  · rintro ⟨h𝔯_τ, h𝔯_ξ, h𝔯_ξ2, hnorm, hpde⟩
    refine ⟨fun t S ↦
        ((h𝔯_τ _ _).comp t (hasDerivAt_dimlessTau Γ R t).differentiableAt).const_smul R,
      fun t S ↦ ((h𝔯_ξ _ _).comp S (hasDerivAt_dimlessXi R S).differentiableAt).const_smul R,
      fun t S ↦ ?_, fun t S ↦ ?_, fun t S ↦ ?_⟩
    · rw [deriv_rescale_S hR0 (h𝔯_ξ _)]
      exact (h𝔯_ξ2 _ _).comp S (hasDerivAt_dimlessXi R S).differentiableAt
    · rw [deriv_rescale_S hR0 (h𝔯_ξ _)]; exact hnorm _ _
    · have hd : HasDerivAt (fun u ↦ R • 𝔯 (dimlessTau Γ R u) (dimlessXi R S))
          (R • (cτ • deriv (fun u ↦ 𝔯 u (dimlessXi R S)) (dimlessTau Γ R t))) t :=
        (((h𝔯_τ _ _).hasDerivAt.scomp t (hasDerivAt_dimlessTau Γ R t))).const_smul R
      rw [hd.deriv, hpde, deriv2_rescale_S hR0 (h𝔯_ξ _) (h𝔯_ξ2 _),
        deriv_rescale_S hR0 (h𝔯_ξ _), euclidCross_smul_right, smul_smul, smul_smul, smul_smul]
      congr 1; simp only [cτ]; field_simp

/-- When `𝔯` has third-order `ξ`-differentiability,
`r(t, S) = R • 𝔯(dimlessTau Γ R t, dimlessXi R S)` satisfies `SatisfiesDimensionalLIE Γ β₁ r`
if and only if `𝔯` satisfies `SatisfiesPerturbedLIE β₁ 0 ω 𝔯` (`0 < R`, `Γ ≠ 0`). -/
theorem satisfiesDimensionalLIE_rescale_iff_perturbed {Γ R β₁ ω : ℝ} (hR : 0 < R) (hΓ : Γ ≠ 0)
    {𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h3 : ∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ)))) :
    SatisfiesDimensionalLIE Γ β₁ (fun t S ↦ R • 𝔯 (dimlessTau Γ R t) (dimlessXi R S)) ↔
      SatisfiesPerturbedLIE β₁ 0 ω 𝔯 := by
  rw [satisfiesDimensionalLIE_rescale_iff hR hΓ, satisfiesPerturbedLIE_zero_eps_iff]
  exact ⟨fun h ↦ ⟨h, h3⟩, And.left⟩

/-- Spatial `2π R`-periodicity in arc length `S` is equivalent to `2π`-periodicity in the
dimensionless angle `ξ = S / R` for `0 < R`. -/
theorem periodic_rescale_iff {R : ℝ} (hR : 0 < R) (f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun S ↦ R • f (dimlessXi R S)) (2 * Real.pi * R) ↔
      Function.Periodic f (2 * Real.pi) := by
  have hR0 : R ≠ 0 := hR.ne'
  constructor
  · intro h ξ
    have hS : R • f (dimlessXi R (R * ξ + 2 * Real.pi * R)) = R • f (dimlessXi R (R * ξ)) :=
      h (R * ξ)
    rw [dimlessXi_add_circumference hR0, dimlessXi, mul_div_cancel_left₀ _ hR0] at hS
    exact (smul_right_inj hR0).mp hS
  · intro h S
    dsimp only; rw [dimlessXi_add_circumference hR0, h (dimlessXi R S)]

end LocalInductionEquation

/-! ### 3. Closed-curve floor-kernel representation and centered Bernoulli repair -/

section ClosedCurveKernel

/-- Zero-mean tangent closure condition `∫_{0..2π} j(ξ) dξ = 0`. -/
def HasZeroMeanTangent (j : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∫ ξ in 0..(2 * Real.pi), j ξ = 0

theorem hasZeroMeanTangent_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    HasZeroMeanTangent j = (∫ ξ in 0..(2 * Real.pi), j ξ = 0) := rfl

@[simp, grind =] theorem hasZeroMeanTangent_iff (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    HasZeroMeanTangent j ↔ ∫ ξ in 0..(2 * Real.pi), j ξ = 0 := Iff.rfl

/-- Componentwise formulation of `HasZeroMeanTangent` (`\label{constr_j_0}`, `k = x, y, z`). -/
theorem hasZeroMeanTangent_iff_coord {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) :
    HasZeroMeanTangent j ↔ ∀ i : Fin 3, ∫ ξ in 0..(2 * Real.pi), j ξ i = 0 := by
  rw [hasZeroMeanTangent_iff]
  have hint : IntervalIntegrable j volume 0 (2 * Real.pi) := hj.intervalIntegrable 0 (2 * Real.pi)
  constructor
  · intro h i
    simpa [h] using (EuclideanSpace.proj i).intervalIntegral_comp_comm hint
  · intro h
    ext i
    simpa [h i] using ((EuclideanSpace.proj i).intervalIntegral_comp_comm hint).symm

/-- Literal floor kernel `[x] = ⌊x / (2π)⌋` of `\label{int_part}` (`line 176`). -/
noncomputable def closedCurveKernel (x : ℝ) : ℝ := (⌊x / (2 * Real.pi)⌋ : ℝ)
theorem closedCurveKernel_def (x : ℝ) : closedCurveKernel x = (⌊x / (2 * Real.pi)⌋ : ℝ) := rfl
@[simp, grind =] theorem closedCurveKernel_zero : closedCurveKernel 0 = 0 := by
  simp [closedCurveKernel]

/-- Shift law `[x + 2π] = [x] + 1`. -/
@[simp, grind =] theorem closedCurveKernel_add_two_pi (x : ℝ) :
    closedCurveKernel (x + 2 * Real.pi) = closedCurveKernel x + 1 := by
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiv : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + 1 := by field_simp
  rw [closedCurveKernel, closedCurveKernel, hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]

/-- Evaluation `closedCurveKernel x = 0` on `[0, 2π)`. -/
theorem closedCurveKernel_eq_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    closedCurveKernel x = 0 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [closedCurveKernel, Int.cast_eq_zero, Int.floor_eq_zero_iff]
  exact ⟨div_nonneg hx.1 h2pi.le, (div_lt_one h2pi).2 hx.2⟩

/-- Evaluation `closedCurveKernel x = -1` on `[-2π, 0)`. -/
theorem closedCurveKernel_eq_neg_one_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-2 * Real.pi) 0) :
    closedCurveKernel x = -1 := by
  have h := closedCurveKernel_add_two_pi x
  have hx' : x + 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [closedCurveKernel_eq_zero_of_mem_Ico hx'] at h; linarith

/-- Literal closed-curve representation `𝔯(ξ) = (1 / R) • q + ∫_{0..2π} [ξ - η] • j(η) dη`
matching `\label{proj_r}` verbatim (`Talalov_oct24.tex`, `line 170`). -/
noncomputable def closedCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / R) • q + ∫ η in 0..(2 * Real.pi), closedCurveKernel (ξ - η) • j η
theorem closedCurveFromTangent_def (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    closedCurveFromTangent q R j ξ =
      (1 / R) • q + ∫ η in 0..(2 * Real.pi), closedCurveKernel (ξ - η) • j η := rfl

private lemma closedCurveKernel_decomp (ξ : ℝ) :
    ∃ k : ℤ, ∃ ξ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ξ = ξ₀ + k * (2 * Real.pi) ∧
      ∀ η : ℝ, closedCurveKernel (ξ - η) = closedCurveKernel (ξ₀ - η) + k := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ξ / (2 * Real.pi)⌋
  let ξ₀ : ℝ := ξ - k * (2 * Real.pi)
  have hle := (le_div_iff₀ h2pi).1 (Int.floor_le (ξ / (2 * Real.pi)))
  have hlt := (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one (ξ / (2 * Real.pi)))
  refine ⟨k, ξ₀, ⟨by linarith, by linarith⟩, by ring, fun η ↦ ?_⟩
  have hdiv : (ξ - η) / (2 * Real.pi) = (ξ₀ - η) / (2 * Real.pi) + (k : ℤ) := by
    simp only [ξ₀]; field_simp [h2pi.ne']; ring
  rw [closedCurveKernel, closedCurveKernel, hdiv, Int.floor_add_intCast, Int.cast_add]

private lemma intervalIntegrable_closedCurveKernel_smul {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (ξ : ℝ) :
    IntervalIntegrable (fun η ↦ closedCurveKernel (ξ - η) • j η) volume 0 (2 * Real.pi) := by
  obtain ⟨k, ξ₀, hξ₀, -, hker⟩ := closedCurveKernel_decomp ξ
  have h1 : IntervalIntegrable (fun η ↦ closedCurveKernel (ξ - η) • j η) volume 0 ξ₀ := by
    refine ((hj.const_smul (k : ℝ)).intervalIntegrable 0 ξ₀).congr fun η hη ↦ ?_
    rw [Set.uIoc_of_le hξ₀.1] at hη
    simp [hker η, closedCurveKernel_eq_zero_of_mem_Ico (x := ξ₀ - η)
      ⟨by linarith [hη.2], by linarith [hη.1, hξ₀.2]⟩]
  have h2 : IntervalIntegrable (fun η ↦ closedCurveKernel (ξ - η) • j η) volume
      ξ₀ (2 * Real.pi) := by
    refine ((hj.const_smul ((k : ℝ) - 1)).intervalIntegrable ξ₀ (2 * Real.pi)).congr fun η hη ↦ ?_
    rw [Set.uIoc_of_le hξ₀.2.le] at hη
    change ((k : ℝ) - 1) • j η = closedCurveKernel (ξ - η) • j η
    rw [hker η, closedCurveKernel_eq_neg_one_of_mem_Ico
      ⟨by linarith [hξ₀.1, hη.2], by linarith [hη.1]⟩]; congr 1; ring
  exact h1.trans h2

/-- Shifting `ξ` by `2π` in `closedCurveFromTangent` adds the tangent mean `∫_{0..2π} j(η) dη`. -/
theorem closedCurveFromTangent_add_two_pi (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (ξ : ℝ) :
    closedCurveFromTangent q R j (ξ + 2 * Real.pi) =
      closedCurveFromTangent q R j ξ + ∫ η in 0..(2 * Real.pi), j η := by
  simp only [closedCurveFromTangent]
  have hfun : (fun η ↦ closedCurveKernel (ξ + 2 * Real.pi - η) • j η) =
      fun η ↦ closedCurveKernel (ξ - η) • j η + j η := by
    ext η; have harg : ξ + 2 * Real.pi - η = (ξ - η) + 2 * Real.pi := by ring
    rw [harg, closedCurveKernel_add_two_pi, add_smul, one_smul]
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_closedCurveKernel_smul hj ξ)
    (hj.intervalIntegrable 0 (2 * Real.pi)), add_assoc]

/-- `closedCurveFromTangent q R j` is `2π`-periodic iff `HasZeroMeanTangent j` (`lines 184–187`). -/
theorem closedCurveFromTangent_periodic_iff (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) :
    Function.Periodic (closedCurveFromTangent q R j) (2 * Real.pi) ↔ HasZeroMeanTangent j := by
  rw [hasZeroMeanTangent_iff]
  refine ⟨fun hper ↦ ?_, fun hzero ξ ↦ ?_⟩
  · have h0 := hper 0; rw [closedCurveFromTangent_add_two_pi q R hj 0] at h0; simpa using h0
  · rw [closedCurveFromTangent_add_two_pi q R hj ξ, hzero, add_zero]

/-- Closure sufficiency: `closedCurveFromTangent q R j` is `2π`-periodic under zero-mean tangent. -/
theorem closedCurveFromTangent_periodic (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    Function.Periodic (closedCurveFromTangent q R j) (2 * Real.pi) :=
  (closedCurveFromTangent_periodic_iff q R hj).2 hmean

/-- Exact antiderivative formula on `ξ ∈ [0, 2π)`: under `Continuous j` and `HasZeroMeanTangent j`,
`closedCurveFromTangent q R j ξ = (1 / R) • q + ∫ η in 0..ξ, j η`. -/
theorem closedCurveFromTangent_eq_antideriv_on_Ico (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico 0 (2 * Real.pi)) :
    closedCurveFromTangent q R j ξ = (1 / R) • q + ∫ η in 0..ξ, j η := by
  rw [closedCurveFromTangent]; congr 1
  have heq1 : Set.EqOn (fun η ↦ closedCurveKernel (ξ - η) • j η) 0 (Set.uIoc 0 ξ) := by
    intro η hη; rw [Set.uIoc_of_le hξ.1] at hη
    simp [closedCurveKernel_eq_zero_of_mem_Ico (x := ξ - η) ⟨by linarith [hη.2],
      by linarith [hη.1, hξ.2]⟩]
  have heq2 : Set.EqOn (fun η ↦ closedCurveKernel (ξ - η) • j η) (-j)
      (Set.uIoc ξ (2 * Real.pi)) := by
    intro η hη; rw [Set.uIoc_of_le hξ.2.le] at hη
    simp [closedCurveKernel_eq_neg_one_of_mem_Ico (x := ξ - η) ⟨by linarith [hξ.1, hη.2],
      by linarith [hη.1]⟩]
  have hint1 := (intervalIntegrable_const (μ := volume)
    (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr heq1.symm
  have hint2 := (hj.neg.intervalIntegrable (μ := volume) ξ (2 * Real.pi)).congr heq2.symm
  have hval1 : ∫ η in 0..ξ, closedCurveKernel (ξ - η) • j η = 0 := by
    simpa using intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq1)
  have hval2 : ∫ η in ξ..(2 * Real.pi), closedCurveKernel (ξ - η) • j η =
      -∫ η in ξ..(2 * Real.pi), j η :=
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq2)).trans
      intervalIntegral.integral_neg
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hj.intervalIntegrable (μ := volume) 0 ξ) (hj.intervalIntegrable (μ := volume) ξ (2 * Real.pi))
  rw [(hasZeroMeanTangent_iff j).1 hmean] at hadj
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2, zero_add,
    neg_eq_iff_add_eq_zero, add_comm]; exact hadj

/-- Global antiderivative identity on all of `ℝ`: when `j` is continuous, `2π`-periodic, and has
zero mean, `closedCurveFromTangent q R j ξ = (1 / R) • q + ∫ η in 0..ξ, j η` for every `ξ : ℝ`. -/
theorem closedCurveFromTangent_eq_antideriv (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j)
    (hper : Function.Periodic j (2 * Real.pi)) (hmean : HasZeroMeanTangent j) (ξ : ℝ) :
    closedCurveFromTangent q R j ξ = (1 / R) • q + ∫ η in 0..ξ, j η := by
  let F₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (1 / R) • q + ∫ η in 0..u, j η
  have hF₀_per : Function.Periodic F₀ (2 * Real.pi) := fun u ↦ by
    simp only [F₀]
    rw [hper.intervalIntegral_add_eq_add 0 u (fun a b ↦ hj.intervalIntegrable a b), zero_add,
      (hasZeroMeanTangent_iff j).1 hmean, add_zero]
  have hclosed_per := closedCurveFromTangent_periodic q R hj hmean
  obtain ⟨k, ξ₀, hξ₀, hξ_eq, -⟩ := closedCurveKernel_decomp ξ
  have hshift : ξ₀ + k • (2 * Real.pi) = ξ := by simpa [zsmul_eq_mul] using hξ_eq.symm
  rw [← hshift, hclosed_per.zsmul k ξ₀,
    closedCurveFromTangent_eq_antideriv_on_Ico q R hj hmean hξ₀]
  exact (hF₀_per.zsmul k ξ₀).symm

/-- Basepoint evaluation `closedCurveFromTangent q R j 0 = (1 / R) • q` under zero-mean tangent. -/
theorem closedCurveFromTangent_zero (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    closedCurveFromTangent q R j 0 = (1 / R) • q := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  rw [closedCurveFromTangent_eq_antideriv_on_Ico q R hj hmean h0, intervalIntegral.integral_same,
    add_zero]

private lemma hasDerivAt_antideriv {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (ξ : ℝ) :
    HasDerivAt (fun u ↦ ∫ η in 0..u, j η) (j ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right (hj.intervalIntegrable 0 ξ)
    (hj.stronglyMeasurableAtFilter volume (nhds ξ)) hj.continuousAt

private lemma continuous_antideriv {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) :
    Continuous (fun u ↦ ∫ η in 0..u, j η) :=
  Differentiable.continuous fun ξ ↦ (hasDerivAt_antideriv hj ξ).differentiableAt

/-- `closedCurveFromTangent q R j` has derivative `j ξ` at every `ξ : ℝ` when `j` is continuous,
`2π`-periodic, and satisfies `HasZeroMeanTangent j`. -/
theorem hasDerivAt_closedCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j)
    (hper : Function.Periodic j (2 * Real.pi)) (hmean : HasZeroMeanTangent j) (ξ : ℝ) :
    HasDerivAt (closedCurveFromTangent q R j) (j ξ) ξ := by
  rw [funext (closedCurveFromTangent_eq_antideriv q R hj hper hmean)]
  exact (hasDerivAt_antideriv hj ξ).const_add ((1 / R) • q)

/-- `deriv (closedCurveFromTangent q R j) ξ = j ξ` for every `ξ : ℝ` under continuity,
`2π`-periodicity, and `HasZeroMeanTangent j`. -/
theorem deriv_closedCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j)
    (hper : Function.Periodic j (2 * Real.pi)) (hmean : HasZeroMeanTangent j) (ξ : ℝ) :
    deriv (closedCurveFromTangent q R j) ξ = j ξ :=
  (hasDerivAt_closedCurveFromTangent q R hj hper hmean ξ).deriv

/-- Converse closure necessity: the derivative of any differentiable `2π`-periodic curve with
continuous derivative has zero mean over `[0, 2π]`. -/
theorem hasZeroMeanTangent_deriv_of_periodic {𝔯 : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdiff : Differentiable ℝ 𝔯) (hcont : Continuous (deriv 𝔯))
    (hper : Function.Periodic 𝔯 (2 * Real.pi)) :
    HasZeroMeanTangent (deriv 𝔯) := by
  rw [hasZeroMeanTangent_iff, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ (hdiff ξ).hasDerivAt) (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have h2pi : 𝔯 (2 * Real.pi) = 𝔯 0 := by simpa using hper 0
  rw [h2pi, sub_self]

/-- Exact `ξ`-mean of the literal `closedCurveFromTangent`:
`(1 / (2π)) • ∫_{0..2π} closedCurveFromTangent q R j ξ` equals
`(1 / R) • q - (1 / (2π)) • ∫_{0..2π} η • j η` whenever `j` is continuous and has zero mean. -/
theorem mean_closedCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    (1 / (2 * Real.pi)) • ∫ ξ in 0..(2 * Real.pi), closedCurveFromTangent q R j ξ =
      (1 / R) • q - (1 / (2 * Real.pi)) • ∫ η in 0..(2 * Real.pi), η • j η := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun ξ ↦ ∫ η in 0..ξ, j η
  have hG_cont : Continuous G := continuous_antideriv hj
  have hcongr : ∫ ξ in 0..(2 * Real.pi), closedCurveFromTangent q R j ξ =
      ∫ ξ in 0..(2 * Real.pi), ((1 / R) • q + G ξ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (2 * Real.pi))] with ξ hξ_ne hξ_mem
    rw [Set.uIoc_of_le h2pi.le] at hξ_mem
    exact closedCurveFromTangent_eq_antideriv_on_Ico q R hj hmean
      ⟨hξ_mem.1.le, lt_of_le_of_ne hξ_mem.2 (Set.mem_compl_singleton_iff.mp hξ_ne)⟩
  have hibp_deriv : ∀ ξ ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun u ↦ u • G u) (G ξ + ξ • j ξ) ξ := fun ξ _ ↦
    (((hasDerivAt_id ξ).fun_smul (hasDerivAt_antideriv hj ξ)).congr_deriv (by simp [G, add_comm]))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp_deriv
    ((hG_cont.fun_add (continuous_id.fun_smul hj)).intervalIntegrable 0 (2 * Real.pi))
  have hG_end : G (2 * Real.pi) = 0 := (hasZeroMeanTangent_iff j).1 hmean
  rw [hG_end, smul_zero, zero_smul, sub_zero,
    intervalIntegral.integral_add (hG_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((continuous_id'.fun_smul hj).intervalIntegrable (μ := volume) 0 (2 * Real.pi))] at hibp
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
    (hG_cont.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const, sub_zero,
    eq_neg_of_add_eq_zero_left hibp, smul_add, smul_smul, one_div_mul_cancel h2pi.ne', one_smul,
    smul_neg, sub_eq_add_neg]

/-- Repaired centered Bernoulli sawtooth kernel `⌊x / (2π)⌋ - x / (2π) + 1 / 2`. -/
noncomputable def centeredCurveKernel (x : ℝ) : ℝ :=
  closedCurveKernel x - x / (2 * Real.pi) + 1 / 2
theorem centeredCurveKernel_def (x : ℝ) :
    centeredCurveKernel x = closedCurveKernel x - x / (2 * Real.pi) + 1 / 2 := rfl

/-- The centered Bernoulli sawtooth kernel is `2π`-periodic on all of `ℝ`. -/
theorem centeredCurveKernel_periodic : Function.Periodic centeredCurveKernel (2 * Real.pi) := by
  intro x
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiv : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + 1 := by field_simp
  rw [centeredCurveKernel, centeredCurveKernel, closedCurveKernel_add_two_pi, hdiv]; ring

/-- Repaired centered closed-curve representation using `centeredCurveKernel`. -/
noncomputable def centeredCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / R) • q + ∫ η in 0..(2 * Real.pi), centeredCurveKernel (ξ - η) • j η
theorem centeredCurveFromTangent_def (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    centeredCurveFromTangent q R j ξ =
      (1 / R) • q + ∫ η in 0..(2 * Real.pi), centeredCurveKernel (ξ - η) • j η := rfl

/-- Unconditional `2π`-periodicity of `centeredCurveFromTangent q R j` for any `j`. -/
theorem centeredCurveFromTangent_periodic (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (centeredCurveFromTangent q R j) (2 * Real.pi) := by
  intro ξ; simp only [centeredCurveFromTangent]; congr 1
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have harg : ξ + 2 * Real.pi - η = (ξ - η) + 2 * Real.pi := by ring
  rw [harg, centeredCurveKernel_periodic (ξ - η)]

/-- Under `Continuous j` and `HasZeroMeanTangent j`, `centeredCurveFromTangent` differs from
literal `closedCurveFromTangent` by the `ξ`-independent shift `(1 / (2π)) • ∫_{0..2π} η • j η`. -/
theorem centeredCurveFromTangent_eq_closed_add_shift (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j)
    (ξ : ℝ) :
    centeredCurveFromTangent q R j ξ =
      closedCurveFromTangent q R j ξ + (1 / (2 * Real.pi)) • ∫ η in 0..(2 * Real.pi), η • j η := by
  simp only [centeredCurveFromTangent, closedCurveFromTangent, add_assoc]; congr 1
  have hfun : (fun η ↦ centeredCurveKernel (ξ - η) • j η) =
      fun η ↦ (closedCurveKernel (ξ - η) • j η + (1 / 2 - ξ / (2 * Real.pi)) • j η) +
        (1 / (2 * Real.pi)) • (η • j η) := by
    ext η i; simp only [centeredCurveKernel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hint1 := intervalIntegrable_closedCurveKernel_smul hj ξ
  have hint2 : IntervalIntegrable (fun η ↦ (1 / 2 - ξ / (2 * Real.pi)) • j η) volume
      0 (2 * Real.pi) := (continuous_const.fun_smul hj).intervalIntegrable 0 (2 * Real.pi)
  have hint3 : IntervalIntegrable (fun η ↦ (1 / (2 * Real.pi)) • (η • j η)) volume
      0 (2 * Real.pi) :=
    (continuous_const.fun_smul (continuous_id.fun_smul hj)).intervalIntegrable 0 (2 * Real.pi)
  rw [hfun, intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, (hasZeroMeanTangent_iff j).1 hmean, smul_zero, add_zero]

/-- `centeredCurveFromTangent q R j` has derivative `j ξ` at every `ξ : ℝ` when `j` is continuous,
`2π`-periodic, and satisfies `HasZeroMeanTangent j`. -/
theorem hasDerivAt_centeredCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j)
    (hper : Function.Periodic j (2 * Real.pi)) (hmean : HasZeroMeanTangent j) (ξ : ℝ) :
    HasDerivAt (centeredCurveFromTangent q R j) (j ξ) ξ := by
  rw [funext (centeredCurveFromTangent_eq_closed_add_shift q R hj hmean)]
  exact (hasDerivAt_closedCurveFromTangent q R hj hper hmean ξ).add_const _

/-- `deriv (centeredCurveFromTangent q R j) ξ = j ξ` for all `ξ : ℝ` under continuity,
`2π`-periodicity, and `HasZeroMeanTangent j`. -/
theorem deriv_centeredCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j)
    (hper : Function.Periodic j (2 * Real.pi)) (hmean : HasZeroMeanTangent j) (ξ : ℝ) :
    deriv (centeredCurveFromTangent q R j) ξ = j ξ :=
  (hasDerivAt_centeredCurveFromTangent q R hj hper hmean ξ).deriv

/-- Center-of-curve recovery for the repaired centered representation:
`(1 / (2π)) • ∫_{0..2π} centeredCurveFromTangent q R j ξ = (1 / R) • q` when `j` is continuous and
satisfies `HasZeroMeanTangent j`. -/
theorem mean_centeredCurveFromTangent (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : Continuous j) (hmean : HasZeroMeanTangent j) :
    (1 / (2 * Real.pi)) • ∫ ξ in 0..(2 * Real.pi), centeredCurveFromTangent q R j ξ =
      (1 / R) • q := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous (fun ξ ↦ (1 / R) • q + ∫ η in 0..ξ, j η) :=
    continuous_const.add (continuous_antideriv hj)
  have hclosed_int : IntervalIntegrable (closedCurveFromTangent q R j) volume 0 (2 * Real.pi) := by
    refine (hcont.intervalIntegrable 0 (2 * Real.pi)).congr_uIoo fun ξ hξ ↦ ?_
    rw [Set.uIoo_of_lt h2pi_pos] at hξ
    exact (closedCurveFromTangent_eq_antideriv_on_Ico q R hj hmean ⟨hξ.1.le, hξ.2⟩).symm
  rw [funext (centeredCurveFromTangent_eq_closed_add_shift q R hj hmean),
    intervalIntegral.integral_add hclosed_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_add,
    mean_closedCurveFromTangent q R hj hmean, smul_smul, one_div_mul_cancel h2pi_pos.ne', one_smul]
  simp

end ClosedCurveKernel

/-! ### 4. Circular vortex ring and local cylindrical orthonormal frame -/

section CylindricalFrame

/-- Cartesian unit basis vector `e_x = (1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylEx : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
/-- Cartesian unit basis vector `e_y = (0, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylEy : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
/-- Cartesian unit basis vector `e_z = (0, 0, 1)` along the vortex ring axis. -/
noncomputable def cylEz : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
theorem cylEx_def : cylEx = EuclideanSpace.single 0 1 := rfl
theorem cylEy_def : cylEy = EuclideanSpace.single 1 1 := rfl
theorem cylEz_def : cylEz = EuclideanSpace.single 2 1 := rfl
@[simp, grind =] theorem cylEx_apply_zero : cylEx 0 = 1 := by simp [cylEx]
@[simp, grind =] theorem cylEx_apply_one : cylEx 1 = 0 := by simp [cylEx]
@[simp, grind =] theorem cylEx_apply_two : cylEx 2 = 0 := by simp [cylEx]
@[simp, grind =] theorem cylEy_apply_zero : cylEy 0 = 0 := by simp [cylEy]
@[simp, grind =] theorem cylEy_apply_one : cylEy 1 = 1 := by simp [cylEy]
@[simp, grind =] theorem cylEy_apply_two : cylEy 2 = 0 := by simp [cylEy]
@[simp, grind =] theorem cylEz_apply_zero : cylEz 0 = 0 := by simp [cylEz]
@[simp, grind =] theorem cylEz_apply_one : cylEz 1 = 0 := by simp [cylEz]
@[simp, grind =] theorem cylEz_apply_two : cylEz 2 = 1 := by simp [cylEz]

/-- Local radial unit vector `e_ρ(φ₀, ξ) = cos(φ₀ + ξ) e_x + sin(φ₀ + ξ) e_y`. -/
noncomputable def cylEr (φ₀ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (φ₀ + ξ) • cylEx + Real.sin (φ₀ + ξ) • cylEy
theorem cylEr_def (φ₀ ξ : ℝ) :
    cylEr φ₀ ξ = Real.cos (φ₀ + ξ) • cylEx + Real.sin (φ₀ + ξ) • cylEy := rfl
@[simp, grind =] theorem cylEr_apply_zero (φ₀ ξ : ℝ) : cylEr φ₀ ξ 0 = Real.cos (φ₀ + ξ) := by
  simp [cylEr]
@[simp, grind =] theorem cylEr_apply_one (φ₀ ξ : ℝ) : cylEr φ₀ ξ 1 = Real.sin (φ₀ + ξ) := by
  simp [cylEr]
@[simp, grind =] theorem cylEr_apply_two (φ₀ ξ : ℝ) : cylEr φ₀ ξ 2 = 0 := by simp [cylEr]

/-- Unperturbed circular vortex ring unit tangent vector
`j₀(φ₀, ξ) = -sin(φ₀ + ξ) e_x + cos(φ₀ + ξ) e_y`. -/
noncomputable def ringTangent₀ (φ₀ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin (φ₀ + ξ)) • cylEx + Real.cos (φ₀ + ξ) • cylEy
theorem ringTangent₀_def (φ₀ ξ : ℝ) :
    ringTangent₀ φ₀ ξ = (-Real.sin (φ₀ + ξ)) • cylEx + Real.cos (φ₀ + ξ) • cylEy := rfl
@[simp, grind =] theorem ringTangent₀_apply_zero (φ₀ ξ : ℝ) :
    ringTangent₀ φ₀ ξ 0 = -Real.sin (φ₀ + ξ) := by simp [ringTangent₀]
@[simp, grind =] theorem ringTangent₀_apply_one (φ₀ ξ : ℝ) :
    ringTangent₀ φ₀ ξ 1 = Real.cos (φ₀ + ξ) := by simp [ringTangent₀]
@[simp, grind =] theorem ringTangent₀_apply_two (φ₀ ξ : ℝ) :
    ringTangent₀ φ₀ ξ 2 = 0 := by simp [ringTangent₀]

/-- Dimensionless circular vortex ring trajectory
`𝔯₀(τ, ξ) = (1 / R) • q + cos(φ₀ + ξ) e_x + sin(φ₀ + ξ) e_y + (β₁ τ) e_z`. -/
noncomputable def ringCurve₀ (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ τ ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / R) • q + Real.cos (φ₀ + ξ) • cylEx + Real.sin (φ₀ + ξ) • cylEy + (β₁ * τ) • cylEz
theorem ringCurve₀_def (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ τ ξ : ℝ) :
    ringCurve₀ q R β₁ φ₀ τ ξ =
      (1 / R) • q + Real.cos (φ₀ + ξ) • cylEx + Real.sin (φ₀ + ξ) • cylEy +
        (β₁ * τ) • cylEz := rfl
/-- Expression of `ringCurve₀` in terms of `cylEr φ₀ ξ` and `cylEz`. -/
theorem ringCurve₀_eq_add_cylEr (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ τ ξ : ℝ) :
    ringCurve₀ q R β₁ φ₀ τ ξ = (1 / R) • q + cylEr φ₀ ξ + (β₁ * τ) • cylEz := by
  simp only [ringCurve₀, cylEr, add_assoc]

@[grind =] theorem inner_cylEr_self (φ₀ ξ : ℝ) :
    inner ℝ (cylEr φ₀ ξ) (cylEr φ₀ ξ) = 1 := by
  rw [inner_fin3_eq]; simp only [cylEr_apply_zero, cylEr_apply_one, cylEr_apply_two]
  linear_combination Real.cos_sq_add_sin_sq (φ₀ + ξ)
@[grind =] theorem inner_ringTangent₀_self (φ₀ ξ : ℝ) :
    inner ℝ (ringTangent₀ φ₀ ξ) (ringTangent₀ φ₀ ξ) = 1 := by
  rw [inner_fin3_eq]
  simp only [ringTangent₀_apply_zero, ringTangent₀_apply_one, ringTangent₀_apply_two]
  linear_combination Real.sin_sq_add_cos_sq (φ₀ + ξ)
@[grind =] theorem inner_cylEz_self : inner ℝ cylEz cylEz = 1 := by
  rw [inner_fin3_eq]; simp
@[simp, grind =] theorem norm_cylEx : ‖cylEx‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_fin3_eq]; simp
@[simp, grind =] theorem norm_cylEy : ‖cylEy‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_fin3_eq]; simp
@[simp, grind =] theorem norm_cylEz : ‖cylEz‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_cylEz_self, Real.sqrt_one]
@[simp, grind =] theorem norm_cylEr (φ₀ ξ : ℝ) : ‖cylEr φ₀ ξ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_cylEr_self, Real.sqrt_one]
@[simp, grind =] theorem norm_ringTangent₀ (φ₀ ξ : ℝ) : ‖ringTangent₀ φ₀ ξ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_ringTangent₀_self, Real.sqrt_one]
@[simp, grind =] theorem inner_cylEr_ringTangent₀ (φ₀ ξ : ℝ) :
    inner ℝ (cylEr φ₀ ξ) (ringTangent₀ φ₀ ξ) = 0 := by
  rw [inner_fin3_eq]
  simp only [cylEr_apply_zero, cylEr_apply_one, cylEr_apply_two, ringTangent₀_apply_zero,
    ringTangent₀_apply_one, ringTangent₀_apply_two]; ring
@[simp, grind =] theorem inner_ringTangent₀_cylEr (φ₀ ξ : ℝ) :
    inner ℝ (ringTangent₀ φ₀ ξ) (cylEr φ₀ ξ) = 0 := by
  rw [real_inner_comm, inner_cylEr_ringTangent₀]
@[simp, grind =] theorem inner_cylEr_cylEz (φ₀ ξ : ℝ) : inner ℝ (cylEr φ₀ ξ) cylEz = 0 := by
  rw [inner_fin3_eq]; simp
@[simp, grind =] theorem inner_cylEz_cylEr (φ₀ ξ : ℝ) : inner ℝ cylEz (cylEr φ₀ ξ) = 0 := by
  rw [inner_fin3_eq]; simp
@[simp, grind =] theorem inner_ringTangent₀_cylEz (φ₀ ξ : ℝ) :
    inner ℝ (ringTangent₀ φ₀ ξ) cylEz = 0 := by rw [inner_fin3_eq]; simp
@[simp, grind =] theorem inner_cylEz_ringTangent₀ (φ₀ ξ : ℝ) :
    inner ℝ cylEz (ringTangent₀ φ₀ ξ) = 0 := by rw [inner_fin3_eq]; simp

/-- Orthonormality of the local cylindrical frame `![cylEr φ₀ ξ, ringTangent₀ φ₀ ξ, cylEz]`. -/
theorem orthonormal_cylFrame (φ₀ ξ : ℝ) :
    Orthonormal ℝ ![cylEr φ₀ ξ, ringTangent₀ φ₀ ξ, cylEz] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem euclidCross_cylEr_ringTangent₀ (φ₀ ξ : ℝ) :
    euclidCross (cylEr φ₀ ξ) (ringTangent₀ φ₀ ξ) = cylEz := by
  refine ext_fin3 (by simp) (by simp) ?_
  simp only [euclidCross_apply_two, cylEr_apply_zero, ringTangent₀_apply_one, cylEr_apply_one,
    ringTangent₀_apply_zero, cylEz_apply_two, mul_neg, sub_neg_eq_add, ← sq]
  exact Real.cos_sq_add_sin_sq (φ₀ + ξ)
@[simp, grind =] theorem euclidCross_ringTangent₀_cylEz (φ₀ ξ : ℝ) :
    euclidCross (ringTangent₀ φ₀ ξ) cylEz = cylEr φ₀ ξ := by refine ext_fin3 ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem euclidCross_cylEz_cylEr (φ₀ ξ : ℝ) :
    euclidCross cylEz (cylEr φ₀ ξ) = ringTangent₀ φ₀ ξ := by refine ext_fin3 ?_ ?_ ?_ <;> simp
@[simp, grind =] theorem euclidCross_ringTangent₀_cylEr (φ₀ ξ : ℝ) :
    euclidCross (ringTangent₀ φ₀ ξ) (cylEr φ₀ ξ) = -cylEz := by
  rw [euclidCross_anticomm, euclidCross_cylEr_ringTangent₀]
@[simp, grind =] theorem euclidCross_cylEz_ringTangent₀ (φ₀ ξ : ℝ) :
    euclidCross cylEz (ringTangent₀ φ₀ ξ) = -cylEr φ₀ ξ := by
  rw [euclidCross_anticomm, euclidCross_ringTangent₀_cylEz]
@[simp, grind =] theorem euclidCross_cylEr_cylEz (φ₀ ξ : ℝ) :
    euclidCross (cylEr φ₀ ξ) cylEz = -ringTangent₀ φ₀ ξ := by
  rw [euclidCross_anticomm, euclidCross_cylEz_cylEr]

/-- `ξ`-periodicity of `cylEr φ₀`. -/
theorem periodic_cylEr (φ₀ : ℝ) : Function.Periodic (cylEr φ₀) (2 * Real.pi) := fun ξ ↦ by
  have harg : φ₀ + (ξ + 2 * Real.pi) = (φ₀ + ξ) + 2 * Real.pi := by ring
  simp [cylEr, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `ξ`-periodicity of `ringTangent₀ φ₀`. -/
theorem periodic_ringTangent₀ (φ₀ : ℝ) :
    Function.Periodic (ringTangent₀ φ₀) (2 * Real.pi) := fun ξ ↦ by
  have harg : φ₀ + (ξ + 2 * Real.pi) = (φ₀ + ξ) + 2 * Real.pi := by ring
  simp [ringTangent₀, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Derivative `∂_ξ (cylEr φ₀) = ringTangent₀ φ₀`. -/
theorem hasDerivAt_cylEr (φ₀ ξ : ℝ) : HasDerivAt (cylEr φ₀) (ringTangent₀ φ₀ ξ) ξ := by
  have hlin := (hasDerivAt_id ξ).const_add φ₀
  exact ((hlin.cos.smul_const cylEx).fun_add (hlin.sin.smul_const cylEy)).congr_deriv
    (by simp [ringTangent₀])

/-- Derivative `∂_ξ (ringTangent₀ φ₀) = -cylEr φ₀`. -/
theorem hasDerivAt_ringTangent₀ (φ₀ ξ : ℝ) :
    HasDerivAt (ringTangent₀ φ₀) (-cylEr φ₀ ξ) ξ := by
  have hlin := (hasDerivAt_id ξ).const_add φ₀
  refine ((hlin.sin.fun_neg.smul_const cylEx).fun_add (hlin.cos.smul_const cylEy)).congr_deriv ?_
  refine ext_fin3 ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem deriv_cylEr (φ₀ ξ : ℝ) : deriv (cylEr φ₀) ξ = ringTangent₀ φ₀ ξ :=
  (hasDerivAt_cylEr φ₀ ξ).deriv
@[simp, grind =] theorem deriv_ringTangent₀ (φ₀ ξ : ℝ) :
    deriv (ringTangent₀ φ₀) ξ = -cylEr φ₀ ξ := (hasDerivAt_ringTangent₀ φ₀ ξ).deriv

/-- Differentiability of `cylEr φ₀`. -/
theorem differentiable_cylEr (φ₀ : ℝ) : Differentiable ℝ (cylEr φ₀) :=
  fun ξ ↦ (hasDerivAt_cylEr φ₀ ξ).differentiableAt
/-- Differentiability of `ringTangent₀ φ₀`. -/
theorem differentiable_ringTangent₀ (φ₀ : ℝ) : Differentiable ℝ (ringTangent₀ φ₀) :=
  fun ξ ↦ (hasDerivAt_ringTangent₀ φ₀ ξ).differentiableAt
/-- Continuity of `cylEr φ₀`. -/
theorem continuous_cylEr (φ₀ : ℝ) : Continuous (cylEr φ₀) := (differentiable_cylEr φ₀).continuous
/-- Continuity of `ringTangent₀ φ₀`. -/
theorem continuous_ringTangent₀ (φ₀ : ℝ) : Continuous (ringTangent₀ φ₀) :=
  (differentiable_ringTangent₀ φ₀).continuous
/-- Second `ξ`-derivative `∂_ξ² (ringTangent₀ φ₀) = -ringTangent₀ φ₀`. -/
theorem deriv_deriv_ringTangent₀ (φ₀ ξ : ℝ) :
    deriv (deriv (ringTangent₀ φ₀)) ξ = -ringTangent₀ φ₀ ξ := by
  have heq : deriv (ringTangent₀ φ₀) = fun u ↦ -cylEr φ₀ u := funext (deriv_ringTangent₀ φ₀)
  rw [heq]; exact ((hasDerivAt_cylEr φ₀ ξ).fun_neg).deriv
/-- Third `ξ`-derivative `∂_ξ³ (ringTangent₀ φ₀) = cylEr φ₀`. -/
theorem deriv_deriv_deriv_ringTangent₀ (φ₀ ξ : ℝ) :
    deriv (deriv (deriv (ringTangent₀ φ₀))) ξ = cylEr φ₀ ξ := by
  rw [funext (deriv_deriv_ringTangent₀ φ₀), ((hasDerivAt_ringTangent₀ φ₀ ξ).fun_neg).deriv, neg_neg]

/-- Core-flow forcing identity `2 ∂_ξ³ j₀ + 3 ∂_ξ j₀ = ∂_ξ j₀` (`= -e_ρ`) for `ringTangent₀`. -/
theorem two_deriv3_add_three_deriv_ringTangent₀ (φ₀ ξ : ℝ) :
    (2 : ℝ) • deriv (deriv (deriv (ringTangent₀ φ₀))) ξ + (3 : ℝ) • deriv (ringTangent₀ φ₀) ξ =
      deriv (ringTangent₀ φ₀) ξ := by
  rw [deriv_deriv_deriv_ringTangent₀, deriv_ringTangent₀]
  refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring

/-- Decomposition of any vector `v : EuclideanSpace ℝ (Fin 3)` in the local cylindrical orthonormal
frame `{cylEr φ₀ ξ, ringTangent₀ φ₀ ξ, cylEz}`. -/
theorem eq_cylFrame_decomp (φ₀ ξ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v = inner ℝ (cylEr φ₀ ξ) v • cylEr φ₀ ξ +
      inner ℝ (ringTangent₀ φ₀ ξ) v • ringTangent₀ φ₀ ξ + inner ℝ cylEz v • cylEz := by
  refine ext_fin3 ?_ ?_ (by simp [inner_fin3_eq])
  · simp only [inner_fin3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylEr_apply_zero,
      cylEr_apply_one, cylEr_apply_two, ringTangent₀_apply_zero, ringTangent₀_apply_one,
      ringTangent₀_apply_two, cylEz_apply_zero, cylEz_apply_one, cylEz_apply_two]
    linear_combination -v 0 * Real.cos_sq_add_sin_sq (φ₀ + ξ)
  · simp only [inner_fin3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylEr_apply_zero,
      cylEr_apply_one, cylEr_apply_two, ringTangent₀_apply_zero, ringTangent₀_apply_one,
      ringTangent₀_apply_two, cylEz_apply_zero, cylEz_apply_one, cylEz_apply_two]
    linear_combination -v 1 * Real.cos_sq_add_sin_sq (φ₀ + ξ)

/-- Transverse characterization (`\label{iden_1}` ↔ `\label{j-two}`): a vector `v` is orthogonal to
`ringTangent₀ φ₀ ξ` if and only if it lies in the span of `cylEr φ₀ ξ` and `cylEz` via its radial
and axial inner-product components. -/
theorem inner_ringTangent₀_eq_zero_iff (φ₀ ξ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (ringTangent₀ φ₀ ξ) v = 0 ↔
      v = inner ℝ (cylEr φ₀ ξ) v • cylEr φ₀ ξ + inner ℝ cylEz v • cylEz :=
  ⟨fun h ↦ by have hd := eq_cylFrame_decomp φ₀ ξ v; rwa [h, zero_smul, add_zero] at hd,
    fun hv ↦ by rw [hv]; simp [inner_add_right, inner_smul_right]⟩

/-- Transverse perturbation vector `j_p(τ, ξ) = Re(J) e_ρ + Im(J) e_z`. -/
noncomputable def pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := (J τ ξ).re • cylEr φ₀ ξ + (J τ ξ).im • cylEz
theorem pertVecOfComplex_def (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    pertVecOfComplex φ₀ J τ ξ = (J τ ξ).re • cylEr φ₀ ξ + (J τ ξ).im • cylEz := rfl

/-- Complex perturbation amplitude `𝔉(τ, ξ) = j_ρ(τ, ξ) + i j_z(τ, ξ)` (`line 274`). -/
noncomputable def complexPertAmp (φ₀ : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) : ℂ :=
  ⟨inner ℝ (cylEr φ₀ ξ) (jp τ ξ), inner ℝ cylEz (jp τ ξ)⟩
theorem complexPertAmp_def (φ₀ : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    complexPertAmp φ₀ jp τ ξ = ⟨inner ℝ (cylEr φ₀ ξ) (jp τ ξ), inner ℝ cylEz (jp τ ξ)⟩ := rfl
@[simp, grind =] theorem complexPertAmp_re (φ₀ : ℝ)
    (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    (complexPertAmp φ₀ jp τ ξ).re = inner ℝ (cylEr φ₀ ξ) (jp τ ξ) := rfl
@[simp, grind =] theorem complexPertAmp_im (φ₀ : ℝ)
    (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    (complexPertAmp φ₀ jp τ ξ).im = inner ℝ cylEz (jp τ ξ) := rfl
@[simp, grind =] theorem inner_ringTangent₀_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    inner ℝ (ringTangent₀ φ₀ ξ) (pertVecOfComplex φ₀ J τ ξ) = 0 := by
  simp [pertVecOfComplex, inner_add_right, inner_smul_right]
@[simp, grind =] theorem inner_cylEr_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    inner ℝ (cylEr φ₀ ξ) (pertVecOfComplex φ₀ J τ ξ) = (J τ ξ).re := by
  simp [pertVecOfComplex, inner_add_right, inner_smul_right]
@[simp, grind =] theorem inner_cylEz_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    inner ℝ cylEz (pertVecOfComplex φ₀ J τ ξ) = (J τ ξ).im := by
  simp [pertVecOfComplex, inner_add_right, inner_smul_right]
@[simp, grind =] theorem complexPertAmp_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    complexPertAmp φ₀ (pertVecOfComplex φ₀ J) τ ξ = J τ ξ := by refine Complex.ext ?_ ?_ <;> simp
@[simp] theorem pertVecOfComplex_complexPertAmp_iff (φ₀ : ℝ)
    (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    pertVecOfComplex φ₀ (complexPertAmp φ₀ jp) τ ξ = jp τ ξ ↔
      inner ℝ (ringTangent₀ φ₀ ξ) (jp τ ξ) = 0 := by
  rw [inner_ringTangent₀_eq_zero_iff, eq_comm]; rfl

/-- Roundtrip reconstruction `pertVecOfComplex φ₀ (complexPertAmp φ₀ jp) τ ξ = jp τ ξ` for any
transverse perturbation satisfying `⟪ringTangent₀ φ₀ ξ, jp τ ξ⟫ = 0`. -/
theorem pertVecOfComplex_complexPertAmp {φ₀ : ℝ}
    {jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {τ ξ : ℝ}
    (h : inner ℝ (ringTangent₀ φ₀ ξ) (jp τ ξ) = 0) :
    pertVecOfComplex φ₀ (complexPertAmp φ₀ jp) τ ξ = jp τ ξ :=
  (pertVecOfComplex_complexPertAmp_iff φ₀ jp τ ξ).2 h

/-- Zero-mean closure of the unperturbed circular ring tangent `ringTangent₀ φ₀`. -/
theorem hasZeroMeanTangent_ringTangent₀ (φ₀ : ℝ) : HasZeroMeanTangent (ringTangent₀ φ₀) := by
  have heq : ringTangent₀ φ₀ = deriv (cylEr φ₀) := (funext (deriv_cylEr φ₀)).symm
  rw [heq]
  exact hasZeroMeanTangent_deriv_of_periodic (differentiable_cylEr φ₀)
    (heq ▸ continuous_ringTangent₀ φ₀) (periodic_cylEr φ₀)

private lemma first_moment_ringTangent₀ (φ₀ : ℝ) :
    (1 / (2 * Real.pi)) • ∫ η in 0..(2 * Real.pi), η • ringTangent₀ φ₀ η = cylEr φ₀ 0 := by
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let P : ℝ → EuclideanSpace ℝ (Fin 3) := fun η ↦ η • cylEr φ₀ η + ringTangent₀ φ₀ η
  have hP : ∀ η ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt P (η • ringTangent₀ φ₀ η) η := fun η _ ↦
    (((hasDerivAt_id η).smul (hasDerivAt_cylEr φ₀ η)).fun_add
      (hasDerivAt_ringTangent₀ φ₀ η)).congr_deriv (by ext i; simp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((continuous_id.smul (continuous_ringTangent₀ φ₀)).intervalIntegrable 0 (2 * Real.pi))
  have hper1 : cylEr φ₀ (2 * Real.pi) = cylEr φ₀ 0 := by simpa using periodic_cylEr φ₀ 0
  have hper2 : ringTangent₀ φ₀ (2 * Real.pi) = ringTangent₀ φ₀ 0 := by
    simpa using periodic_ringTangent₀ φ₀ 0
  have hP_diff : P (2 * Real.pi) - P 0 = (2 * Real.pi) • cylEr φ₀ 0 := by simp [P, hper1, hper2]
  rw [hint, hP_diff, smul_smul, one_div_mul_cancel h2pi, one_smul]

/-- Evaluation of the literal `closedCurveFromTangent` on `ringTangent₀ φ₀`, exhibiting the
basepoint offset `-cylEr φ₀ 0`. -/
theorem closedCurveFromTangent_ringTangent₀ (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ ξ : ℝ) :
    closedCurveFromTangent q R (ringTangent₀ φ₀) ξ =
      (1 / R) • q + cylEr φ₀ ξ - cylEr φ₀ 0 := by
  rw [closedCurveFromTangent_eq_antideriv q R (continuous_ringTangent₀ φ₀)
    (periodic_ringTangent₀ φ₀) (hasZeroMeanTangent_ringTangent₀ φ₀) ξ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hasDerivAt_cylEr φ₀ η)
      ((continuous_ringTangent₀ φ₀).intervalIntegrable 0 ξ), add_sub_assoc]

/-- Errata disproof (`Talalov_oct24.tex`, `\label{proj_r}` / `\label{int_part}` vs `line 172`):
`ringTangent₀ φ₀` is continuous, `2π`-periodic, and has zero mean, yet the `ξ`-average of the
literal `closedCurveFromTangent` equals `(1 / R) • q - cylEr φ₀ 0 ≠ (1 / R) • q`. -/
theorem mean_closedCurveFromTangent_ringTangent₀_ne (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ : ℝ) :
    Continuous (ringTangent₀ φ₀) ∧ Function.Periodic (ringTangent₀ φ₀) (2 * Real.pi) ∧
      HasZeroMeanTangent (ringTangent₀ φ₀) ∧
      (1 / (2 * Real.pi)) • ∫ ξ in 0..(2 * Real.pi),
        closedCurveFromTangent q R (ringTangent₀ φ₀) ξ ≠ (1 / R) • q := by
  refine ⟨continuous_ringTangent₀ φ₀, periodic_ringTangent₀ φ₀, hasZeroMeanTangent_ringTangent₀ φ₀,
    fun h ↦ ?_⟩
  rw [mean_closedCurveFromTangent q R (continuous_ringTangent₀ φ₀)
    (hasZeroMeanTangent_ringTangent₀ φ₀), first_moment_ringTangent₀] at h
  have hn : ‖cylEr φ₀ 0‖ = 1 := norm_cylEr φ₀ 0
  rw [sub_eq_self.mp h, norm_zero] at hn; exact zero_ne_one hn

/-- Evaluation of the repaired `centeredCurveFromTangent` on `ringTangent₀ φ₀`. -/
theorem centeredCurveFromTangent_ringTangent₀ (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ ξ : ℝ) :
    centeredCurveFromTangent q R (ringTangent₀ φ₀) ξ = (1 / R) • q + cylEr φ₀ ξ := by
  rw [centeredCurveFromTangent_eq_closed_add_shift q R (continuous_ringTangent₀ φ₀)
    (hasZeroMeanTangent_ringTangent₀ φ₀) ξ, closedCurveFromTangent_ringTangent₀,
    first_moment_ringTangent₀, sub_add_cancel]

/-- Exact reconstruction of `ringCurve₀` from `centeredCurveFromTangent` at center
`q₀(τ) = q + (β₁ R τ) • cylEz` (`\label{q_def}`, `R ≠ 0`). -/
theorem ringCurve₀_eq_centeredCurveFromTangent (q : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : R ≠ 0) (β₁ φ₀ τ ξ : ℝ) :
    centeredCurveFromTangent (q + (β₁ * R * τ) • cylEz) R (ringTangent₀ φ₀) ξ =
      ringCurve₀ q R β₁ φ₀ τ ξ := by
  rw [centeredCurveFromTangent_ringTangent₀, ringCurve₀_eq_add_cylEr, smul_add, smul_smul]
  have hcoeff : 1 / R * (β₁ * R * τ) = β₁ * τ := by field_simp
  rw [hcoeff]; abel

/-- Rotating-translating circular vortex ring `𝔯(τ, ξ) = ringCurve₀ q R β₁ (φ₀ + ε ω τ) τ ξ`,
reducing at `ε = 0` or `ω = 0` to `ringCurve₀ q R β₁ φ₀ τ ξ`. -/
noncomputable def rotatingRingCurve (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ ε ω τ ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := ringCurve₀ q R β₁ (φ₀ + ε * ω * τ) τ ξ
theorem rotatingRingCurve_def (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ ε ω τ ξ : ℝ) :
    rotatingRingCurve q R β₁ φ₀ ε ω τ ξ = ringCurve₀ q R β₁ (φ₀ + ε * ω * τ) τ ξ := rfl
@[simp, grind =] theorem rotatingRingCurve_zero_eps (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ₀ ω τ ξ : ℝ) :
    rotatingRingCurve q R β₁ φ₀ 0 ω τ ξ = ringCurve₀ q R β₁ φ₀ τ ξ := by simp [rotatingRingCurve]
@[simp, grind =] theorem rotatingRingCurve_zero_omega (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ₀ ε τ ξ : ℝ) :
    rotatingRingCurve q R β₁ φ₀ ε 0 τ ξ = ringCurve₀ q R β₁ φ₀ τ ξ := by simp [rotatingRingCurve]

/-- Joint non-vacuity and exact solution theorem: for arbitrary parameters `q, R, β₁, φ₀, ε, ω`,
`rotatingRingCurve q R β₁ φ₀ ε ω` satisfies `SatisfiesPerturbedLIE β₁ ε ω`. -/
theorem satisfiesPerturbedLIE_rotatingRing (q : EuclideanSpace ℝ (Fin 3))
    (R β₁ φ₀ ε ω : ℝ) :
    SatisfiesPerturbedLIE β₁ ε ω (rotatingRingCurve q R β₁ φ₀ ε ω) := by
  let θ : ℝ → ℝ := fun τ ↦ φ₀ + ε * ω * τ
  have hdecomp : ∀ τ, rotatingRingCurve q R β₁ φ₀ ε ω τ =
      fun u ↦ ((1 / R) • q + (β₁ * τ) • cylEz) + cylEr (θ τ) u := fun τ ↦ by
    ext u i; simp [rotatingRingCurve, ringCurve₀_eq_add_cylEr, θ]; ring
  have hd_ξ : ∀ τ, deriv (rotatingRingCurve q R β₁ φ₀ ε ω τ) = ringTangent₀ (θ τ) := fun τ ↦ by
    funext ξ; rw [hdecomp τ]; exact ((hasDerivAt_cylEr (θ τ) ξ).const_add _).deriv
  have hd2_ξ : ∀ τ, deriv (deriv (rotatingRingCurve q R β₁ φ₀ ε ω τ)) =
      fun ξ ↦ -cylEr (θ τ) ξ := fun τ ↦ by
    rw [hd_ξ τ]; funext ξ; exact deriv_ringTangent₀ (θ τ) ξ
  have hd3_ξ : ∀ τ, deriv (deriv (deriv (rotatingRingCurve q R β₁ φ₀ ε ω τ))) =
      fun ξ ↦ -ringTangent₀ (θ τ) ξ := fun τ ↦ by
    rw [hd2_ξ τ]; funext ξ; exact ((hasDerivAt_cylEr (θ τ) ξ).fun_neg).deriv
  have hd_τ : ∀ τ ξ, HasDerivAt (fun u ↦ rotatingRingCurve q R β₁ φ₀ ε ω u ξ)
      ((ε * ω) • ringTangent₀ (θ τ) ξ + β₁ • cylEz) τ := fun τ ξ ↦ by
    have hlin := (((hasDerivAt_id τ).const_mul (ε * ω)).const_add φ₀).add_const ξ
    have hz := ((hasDerivAt_id τ).const_mul β₁).smul_const cylEz
    have hsum := ((((hlin.cos.smul_const cylEx).const_add ((1 / R) • q)).fun_add
      (hlin.sin.smul_const cylEy)).fun_add hz)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [rotatingRingCurve, ringCurve₀, add_assoc]
    · refine ext_fin3 ?_ ?_ ?_ <;> simp [ringTangent₀, θ, add_assoc] <;> ring
  refine ⟨fun τ ξ ↦ (hd_τ τ ξ).differentiableAt, fun τ ξ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_,
    fun τ ξ ↦ ?_, fun τ ξ ↦ ?_⟩
  · rw [hdecomp τ]; exact (differentiable_cylEr (θ τ) ξ).const_add _
  · rw [hd_ξ τ]; exact differentiable_ringTangent₀ (θ τ)
  · rw [hd2_ξ τ]; exact (differentiable_cylEr (θ τ)).neg
  · rw [hd_ξ τ]; exact norm_ringTangent₀ (θ τ) ξ
  · rw [(hd_τ τ ξ).deriv, hd3_ξ τ, hd2_ξ τ, hd_ξ τ]
    simp only [euclidCross_neg_right, euclidCross_ringTangent₀_cylEr, neg_neg, norm_neg,
      norm_cylEr, one_pow, mul_one, smul_neg]
    refine ext_fin3 ?_ ?_ ?_ <;> simp <;> ring

/-- Non-vacuity theorem: the circular vortex ring `ringCurve₀ q R β₁ φ₀` solves the unperturbed
dimensionless core-flow equation `SatisfiesPerturbedLIE β₁ 0 ω`. -/
theorem satisfiesPerturbedLIE_ringCurve₀ (q : EuclideanSpace ℝ (Fin 3)) (R β₁ φ₀ ω : ℝ) :
    SatisfiesPerturbedLIE β₁ 0 ω (ringCurve₀ q R β₁ φ₀) := by
  have heq : rotatingRingCurve q R β₁ φ₀ 0 ω = ringCurve₀ q R β₁ φ₀ := by
    ext τ ξ i; simp [rotatingRingCurve]
  exact heq ▸ satisfiesPerturbedLIE_rotatingRing q R β₁ φ₀ 0 ω

/-- Non-vacuity theorem for `SatisfiesDimensionalLIE`: for `0 < R` and `Γ ≠ 0`, the physical
circular vortex ring `R • ringCurve₀ q R β₁ φ₀ (dimlessTau Γ R t) (dimlessXi R S)` solves the
dimensional Local Induction Equation. -/
theorem satisfiesDimensionalLIE_ringCurve₀ (q : EuclideanSpace ℝ (Fin 3))
    {Γ R : ℝ} (hR : 0 < R) (hΓ : Γ ≠ 0) (β₁ φ₀ : ℝ) :
    SatisfiesDimensionalLIE Γ β₁
      (fun t S ↦ R • ringCurve₀ q R β₁ φ₀ (dimlessTau Γ R t) (dimlessXi R S)) := by
  have hp := satisfiesPerturbedLIE_ringCurve₀ q R β₁ φ₀ 0
  have h3 := (satisfiesPerturbedLIE_zero_eps_iff β₁ 0 (ringCurve₀ q R β₁ φ₀)).1 hp |>.2
  exact (satisfiesDimensionalLIE_rescale_iff_perturbed hR hΓ h3).2 hp

end CylindricalFrame

end Papers.arxiv_2309_01085
