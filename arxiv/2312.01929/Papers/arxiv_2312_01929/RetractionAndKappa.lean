module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.ConstrainedFlow
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Homogeneous Retractions, Diagnostic $\kappa$-Tests, and Infinite-Dimensional Flows

This module builds on `Papers.arxiv-2312.01929.ConstrainedFlow` to formalize homogeneous degree-2
Riemannian retractions, retracted projected gradient flows, diagnostic $\kappa$-test convergence
and three-source error decomposition, and an infinite-dimensional Hilbert-space witness on
`ℓ²(ℕ)` (`arXiv:2312.01929v2`, Sections 1, 3.2, and 4) under standard Lean axioms:

1. Homogeneous degree-2 retraction operators (`IsHomogeneousDeg2`, `quadRetract`), exact
   constraint enforcement (`quadRetract_mem`), centering, positive ray invariance, first-order
   Riemannian retraction tangent rigidity, zero-drift retracted gradient flows
   (`retractedGradFlow`), and first-order objective descent (`hasDerivAt_retractedGradStep`,
   `exists_retractedGradStep_lt`).
2. Diagnostic $\kappa$-test finite-difference quotients (`kappaRatio`, `kappaRiesz`), convergence
   to unity as $\epsilon \to 0^+$, first-order $O(\epsilon)$ truncation bounds, exact quadratic
   identities, second-order centered $\kappa$-ratios achieving $O(\epsilon^2)$ truncation error,
   and the combined three-error decomposition (`perturbedKappaRatio`,
   `abs_one_sub_perturbedKappaRatio_le`) into $O(\epsilon^{-1})$ round-off error,
   $\epsilon$-independent gradient discretization error, and $O(\epsilon)$ truncation error.
3. Non-degenerate infinite-dimensional witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, demonstrating
   genuine second-order constraint departure without retraction, exact manifold preservation under
   retraction, and $\kappa$-test convergence.

## Main declarations

* `IsHomogeneousDeg2`, `quadRetract`, `quadRetract_mem`, `quadRetract_eq_self`,
  `quadRetract_smul_pos`, `hasDerivAt_quadRetract_add_smul`, `retractedGradStep`,
  `retractedGradFlow`, `retractedGradFlow_mem`, `hasDerivAt_retractedGradStep`,
  `exists_retractedGradStep_lt`: homogeneous degree-2 retractions and retracted gradient flows.
* `kappaRatio`, `kappaRiesz`, `tendsto_kappaRatio_one`, `tendsto_kappaRiesz_one`,
  `abs_one_sub_kappaRatio_le`, `one_sub_kappaRatio_of_quadratic`, `kappaRatioCentered`,
  `abs_one_sub_kappaRatioCentered_le`, `perturbedKappaRatio`,
  `abs_one_sub_perturbedKappaRatio_le`: $\kappa$-test convergence, truncation order, and
  three-error regime decomposition.
* `ellTwo`, `ellTwoShiftedSphere`, `ellTwoHomogEnergy`, `ellTwoObjective`,
  `ellTwo_projGradStep_drift_ne_zero`, `ellTwo_retractedGradFlow_exact`,
  `ellTwo_kappaRiesz_tendsto_one`, `ellTwo_not_finiteDimensional`: infinite-dimensional witness.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  - `\label{sec:proj}` (`\label{eq:retract}`, Algorithm `\label{algo1}`)
  - `\label{sec:numerP12}` (`\label{eq:kappa12}`, Figure `\label{fig:kscheme}` three-error
    interplay: round-off $O(\epsilon^{-1})$, gradient error plateau, truncation $O(\epsilon^p)$)
  - `\label{sec:numerP3}`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01929

open Filter Set Metric ContinuousLinearMap
open scoped Topology RealInnerProductSpace

private lemma abs_sub_le_pow_of_hasDerivWithinAt {f f' : ℝ → ℝ} {ε M : ℝ} {k : ℕ}
    (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Icc 0 ε, HasDerivWithinAt f (f' t) (Icc 0 ε) t)
    (hf0 : f 0 = 0)
    (hM : ∀ t ∈ Icc 0 ε, |f' t| ≤ M * t ^ k) :
    |f ε| ≤ (M / (k + 1 : ℝ)) * ε ^ (k + 1) := by
  by_cases hε0 : ε = 0
  · subst hε0; simp [hf0]
  let B : ℝ → ℝ := fun t ↦ (M / (k + 1 : ℝ)) * t ^ (k + 1)
  have hB : ∀ t : ℝ, HasDerivAt B (M * t ^ k) t := fun t ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert (hpow.const_mul (M / (k + 1 : ℝ))) using 1
    simp only [Nat.cast_add, Nat.cast_one]; field_simp [hk]
  have hcont_f : ContinuousOn f (Icc 0 ε) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hB0 : B 0 = 0 := by simp [B]
  have hupper : ∀ t ∈ Icc 0 ε, f t ≤ B t :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := f) (f' := f') (a := 0) (b := ε) hcont_f
      (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (by linarith [hf0, hB0]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB t).hasDerivWithinAt)
      (fun t ht ↦ (abs_le.mp (hM t (Ico_subset_Icc_self ht))).2)
  have hlower : ∀ t ∈ Icc 0 ε, (fun s ↦ -f s) t ≤ B t :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (a := 0) (b := ε) hcont_f.neg
      (fun t ht ↦ ((hf t (Ico_subset_Icc_self ht)).neg).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (by linarith [hf0, hB0]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB t).hasDerivWithinAt)
      (fun t ht ↦ by linarith [(abs_le.mp (hM t (Ico_subset_Icc_self ht))).1])
  have hεmem : ε ∈ Icc 0 ε := ⟨hε, le_rfl⟩
  exact abs_le.mpr ⟨by linarith [hlower ε hεmem], hupper ε hεmem⟩

/-! ### Section 1: Homogeneous Degree-2 Retraction Operators -/

section Retraction

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A functional `E : Y → ℝ` is homogeneous of degree 2 if `E (β • φ) = β ^ 2 * E φ` for all
`β : ℝ` and `φ : Y`. -/
def IsHomogeneousDeg2 (E : Y → ℝ) : Prop := ∀ (β : ℝ) (φ : Y), E (β • φ) = β ^ 2 * E φ

@[simp, grind =]
theorem isHomogeneousDeg2_iff (E : Y → ℝ) :
    IsHomogeneousDeg2 E ↔ ∀ (β : ℝ) (φ : Y), E (β • φ) = β ^ 2 * E φ := by rfl

/-- Normalization retraction operator `R_M(φ) = √(E₀ / E(φ)) • φ` onto `{φ | E(φ) = E₀}`. -/
noncomputable def quadRetract (E : Y → ℝ) (E₀ : ℝ) (φ : Y) : Y := Real.sqrt (E₀ / E φ) • φ

theorem quadRetract_def (E : Y → ℝ) (E₀ : ℝ) (φ : Y) :
    quadRetract E E₀ φ = Real.sqrt (E₀ / E φ) • φ := by rfl

/-- Exact manifold enforcement: when `E` is homogeneous of degree 2, `0 ≤ E₀`, and `0 < E φ`,
`quadRetract E E₀ φ` satisfies `E (quadRetract E E₀ φ) = E₀`. -/
theorem quadRetract_mem {E : Y → ℝ} {E₀ : ℝ} {φ : Y} (hE : IsHomogeneousDeg2 E)
    (hE₀ : 0 ≤ E₀) (hφ : 0 < E φ) : E (quadRetract E E₀ φ) = E₀ := by
  rw [quadRetract_def, hE, Real.sq_sqrt (div_nonneg hE₀ hφ.le)]
  exact div_mul_cancel₀ E₀ hφ.ne'

/-- Centering property: if `0 < E₀` and `E φ = E₀`, then `quadRetract E E₀ φ = φ`. -/
theorem quadRetract_eq_self {E : Y → ℝ} {E₀ : ℝ} {φ : Y} (hE₀ : 0 < E₀) (hφ : E φ = E₀) :
    quadRetract E E₀ φ = φ := by
  rw [quadRetract_def, hφ, div_self hE₀.ne', Real.sqrt_one, one_smul]

/-- Positive ray invariance of `quadRetract`: for any `c > 0`,
`quadRetract E E₀ (c • φ) = quadRetract E E₀ φ`. -/
theorem quadRetract_smul_pos {E : Y → ℝ} {E₀ c : ℝ} {φ : Y}
    (hE : IsHomogeneousDeg2 E) (hc : 0 < c) :
    quadRetract E E₀ (c • φ) = quadRetract E E₀ φ := by
  rw [quadRetract_def, quadRetract_def, hE c φ, smul_smul]
  have hdiv : E₀ / (c ^ 2 * E φ) = (c⁻¹) ^ 2 * (E₀ / E φ) := by field_simp [hc.ne']
  rw [hdiv, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  have hsmul : (c⁻¹ * Real.sqrt (E₀ / E φ)) * c = Real.sqrt (E₀ / E φ) := by
    rw [mul_assoc, mul_comm (Real.sqrt _) c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hsmul]

/-- First-order Riemannian retraction tangent rigidity: at any point `φ` with `E φ = E₀ > 0`,
for any tangent direction `v` at which the directional derivative of `E` vanishes, the curve
`τ ↦ quadRetract E E₀ (φ + τ • v)` has derivative `v` at `τ = 0`. -/
theorem hasDerivAt_quadRetract_add_smul {E : Y → ℝ} {E₀ dE : ℝ} {φ v : Y}
    (hE₀ : 0 < E₀) (hφ : E φ = E₀) (hderiv : HasLineDerivAt ℝ E dE φ v) (hdE : dE = 0) :
    HasDerivAt (fun τ : ℝ ↦ quadRetract E E₀ (φ + τ • v)) v 0 := by
  let g : ℝ → ℝ := fun τ ↦ E₀ / E (φ + τ • v)
  have hg₀ : g 0 = 1 := by simp [g, hφ, hE₀.ne']
  have hE_line : HasDerivAt (fun τ : ℝ ↦ E (φ + τ • v)) 0 0 := by
    change HasDerivAt (fun τ : ℝ ↦ E (φ + τ • v)) dE 0 at hderiv
    rwa [hdE] at hderiv
  have hg : HasDerivAt g 0 0 := by
    have hEne : E (φ + (0 : ℝ) • v) ≠ 0 := by simp [hφ, hE₀.ne']
    have hinv_raw := (hasDerivAt_inv hEne).comp (0 : ℝ) hE_line
    have hinv : HasDerivAt (fun τ : ℝ ↦ (E (φ + τ • v))⁻¹) 0 0 := by
      simpa [Function.comp_def] using hinv_raw
    have hmul : HasDerivAt (fun τ : ℝ ↦ E₀ * (E (φ + τ • v))⁻¹) 0 0 := by
      simpa using hinv.const_mul E₀
    simpa [g, div_eq_mul_inv] using hmul
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (g τ)) 0 0 := by
    simpa using hg.sqrt (by rw [hg₀]; exact one_ne_zero)
  have hcurve : HasDerivAt (fun τ : ℝ ↦ φ + τ • v) v 0 := by
    have hsmul : HasDerivAt (fun τ : ℝ ↦ τ • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    convert (hasDerivAt_const (0 : ℝ) φ).add hsmul using 1; simp
  have hprod : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (g τ) • (φ + τ • v))
      (Real.sqrt (g 0) • v + (0 : ℝ) • (φ + (0 : ℝ) • v)) 0 := hsqrt.smul hcurve
  simpa [quadRetract_def, g, hg₀, Real.sqrt_one] using hprod

/-- Single retracted projected gradient step applying `quadRetract` to `projGradStep`. -/
noncomputable def retractedGradStep (E : Y → ℝ) (E₀ : ℝ) (gradJ normalC : Y → Y)
    (τ : ℝ) (φ : Y) : Y := quadRetract E E₀ (projGradStep gradJ normalC τ φ)

theorem retractedGradStep_def (E : Y → ℝ) (E₀ : ℝ) (gradJ normalC : Y → Y) (τ : ℝ) (φ : Y) :
    retractedGradStep E E₀ gradJ normalC τ φ =
      quadRetract E E₀ (projGradStep gradJ normalC τ φ) := by rfl

/-- Retracted Riemannian gradient flow sequence generated by iterating `retractedGradStep`. -/
noncomputable def retractedGradFlow (E : Y → ℝ) (E₀ : ℝ) (gradJ normalC : Y → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) : ℕ → Y
  | 0 => φ₀
  | n + 1 => retractedGradStep E E₀ gradJ normalC (τ n)
      (retractedGradFlow E E₀ gradJ normalC τ φ₀ n)

@[simp]
theorem retractedGradFlow_zero (E : Y → ℝ) (E₀ : ℝ) (gradJ normalC : Y → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) : retractedGradFlow E E₀ gradJ normalC τ φ₀ 0 = φ₀ := by rfl

@[simp]
theorem retractedGradFlow_succ (E : Y → ℝ) (E₀ : ℝ) (gradJ normalC : Y → Y)
    (τ : ℕ → ℝ) (φ₀ : Y) (n : ℕ) :
    retractedGradFlow E E₀ gradJ normalC τ φ₀ (n + 1) =
      retractedGradStep E E₀ gradJ normalC (τ n)
        (retractedGradFlow E E₀ gradJ normalC τ φ₀ n) := by rfl

/-- Exact constraint preservation along `retractedGradFlow`: if `E` is homogeneous of degree 2,
`E φ₀ = E₀ ≥ 0`, and every pre-retracted step stays in `{ψ | 0 < E ψ}`, then every iterate
satisfies `E (retractedGradFlow ... n) = E₀` with zero drift. -/
theorem retractedGradFlow_mem {E : Y → ℝ} {E₀ : ℝ} {gradJ normalC : Y → Y}
    {τ : ℕ → ℝ} {φ₀ : Y} (hE : IsHomogeneousDeg2 E) (hE₀ : 0 ≤ E₀) (h0 : E φ₀ = E₀)
    (hpos : ∀ n : ℕ, 0 < E (projGradStep gradJ normalC (τ n)
      (retractedGradFlow E E₀ gradJ normalC τ φ₀ n))) :
    ∀ n : ℕ, E (retractedGradFlow E E₀ gradJ normalC τ φ₀ n) = E₀ := by
  intro n
  cases n with
  | zero => exact h0
  | succ n =>
      rw [retractedGradFlow_succ, retractedGradStep_def]
      exact quadRetract_mem hE hE₀ (hpos n)

section CompleteRetractionDescent

variable [CompleteSpace Y]

/-- Directional derivative of the retracted objective
`τ ↦ J (retractedGradStep E E₀ gradJ normalC τ φ)` at `τ = 0` equals
`-‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2` when `J` is Fréchet differentiable at `φ` and
`normalC φ` represents `E' φ`. -/
theorem hasDerivAt_retractedGradStep {J E : Y → ℝ} {J' E' : Y →L[ℝ] ℝ}
    {E₀ : ℝ} {gradJ normalC : Y → Y} {φ : Y}
    (hE₀ : 0 < E₀) (hφ : E φ = E₀)
    (hJ : HasFDerivAt J J' φ) (hE : HasGateauxDerivAt E E' φ)
    (hgrad : gradJ φ = rieszRepresenter J') (hN : normalC φ = rieszRepresenter E') :
    HasDerivAt (fun τ : ℝ ↦ J (retractedGradStep E E₀ gradJ normalC τ φ))
      (-‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2) 0 := by
  let d : Y := tangentProj1 (normalC φ) (gradJ φ)
  have hdE : E' (-d) = 0 := by
    rw [map_neg, ← inner_rieszRepresenter_left E' d, ← hN, real_inner_comm,
      inner_tangentProj1_normal, neg_zero]
  have hret := hasDerivAt_quadRetract_add_smul hE₀ hφ (hE (-d)) hdE
  have heq : (fun τ : ℝ ↦ quadRetract E E₀ (φ + τ • (-d))) =
      fun τ : ℝ ↦ retractedGradStep E E₀ gradJ normalC τ φ := by
    ext τ; simp [retractedGradStep_def, projGradStep_def, d, sub_eq_add_neg, smul_neg]
  rw [heq] at hret
  have h0 : retractedGradStep E E₀ gradJ normalC 0 φ = φ := by
    rw [retractedGradStep_def, projGradStep_zero, quadRetract_eq_self hE₀ hφ]
  have hJ0 : HasFDerivAt J J' (retractedGradStep E E₀ gradJ normalC 0 φ) := h0.symm ▸ hJ
  have hcomp := hJ0.comp_hasDerivAt (0 : ℝ) hret
  have hinner : J' (-d) = -‖d‖ ^ 2 := by
    rw [map_neg, ← inner_rieszRepresenter_left J' d, ← hgrad]
    have hd_sq : inner ℝ (gradJ φ) d = ‖d‖ ^ 2 := by
      calc
        inner ℝ (gradJ φ) d = inner ℝ (gradJ φ) (tangentProj1 (normalC φ) d) := by simp [d]
        _ = inner ℝ d d := (inner_tangentProj1_left (normalC φ) (gradJ φ) d).symm
        _ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
    rw [hd_sq]
  simpa [Function.comp_def, hinner] using hcomp

/-- Strict objective decrease along small positive retracted Riemannian gradient steps whenever
`tangentProj1 (normalC φ) (gradJ φ) ≠ 0`. -/
theorem exists_retractedGradStep_lt {J E : Y → ℝ} {J' E' : Y →L[ℝ] ℝ}
    {E₀ : ℝ} {gradJ normalC : Y → Y} {φ : Y}
    (hE₀ : 0 < E₀) (hφ : E φ = E₀)
    (hJ : HasFDerivAt J J' φ) (hE : HasGateauxDerivAt E E' φ)
    (hgrad : gradJ φ = rieszRepresenter J') (hN : normalC φ = rieszRepresenter E')
    (hne : tangentProj1 (normalC φ) (gradJ φ) ≠ 0) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ → J (retractedGradStep E E₀ gradJ normalC τ φ) < J φ := by
  have hd := hasDerivAt_retractedGradStep hE₀ hφ hJ hE hgrad hN
  have h0 : retractedGradStep E E₀ gradJ normalC 0 φ = φ := by
    rw [retractedGradStep_def, projGradStep_zero, quadRetract_eq_self hE₀ hφ]
  have hneg : -‖tangentProj1 (normalC φ) (gradJ φ)‖ ^ 2 < 0 :=
    neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      τ⁻¹ * (J (retractedGradStep E E₀ gradJ normalC τ φ) - J φ) < 0 := by
    simpa [h0] using hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun τ hτ0 hτδ ↦ ?_⟩
  have hlt := hprop (by simpa [Real.dist_eq, abs_of_pos hτ0] using hτδ) hτ0
  have hsub : J (retractedGradStep E E₀ gradJ normalC τ φ) - J φ < 0 := by
    nlinarith [inv_pos.mpr hτ0, mul_inv_cancel₀ hτ0.ne']
  linarith

end CompleteRetractionDescent

end Retraction

/-! ### Section 2: Diagnostic $\kappa$-Test Convergence, Truncation, and Three-Error Bound -/

section KappaTest

section KappaGeneral

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Diagnostic finite-difference ratio `κ(ε) = (ε⁻¹ * (F(φ + ε • φ') - F(φ))) / dF`. -/
noncomputable def kappaRatio (F : Y → ℝ) (φ φ' : Y) (dF ε : ℝ) : ℝ :=
  (ε⁻¹ * (F (φ + ε • φ') - F φ)) / dF

theorem kappaRatio_def (F : Y → ℝ) (φ φ' : Y) (dF ε : ℝ) :
    kappaRatio F φ φ' dF ε = (ε⁻¹ * (F (φ + ε • φ') - F φ)) / dF := by rfl

/-- Convergence of `kappaRatio` to `1` as `ε → 0⁺` whenever `F` has nonzero directional derivative
`dF` along `φ'`. -/
theorem tendsto_kappaRatio_one {F : Y → ℝ} {φ φ' : Y} {dF : ℝ}
    (hF : HasLineDerivAt ℝ F dF φ φ') (hdF : dF ≠ 0) :
    Tendsto (kappaRatio F φ φ' dF) (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (F (φ + ε • φ') - F φ)) (𝓝[>] 0) (𝓝 dF) := by
    simpa [smul_eq_mul] using hF.tendsto_slope_zero_right
  have hdiv := hslope.div_const dF
  rwa [div_self hdF] at hdiv

/-- First-order $O(\epsilon)$ truncation bound for `kappaRatio`: if `t ↦ F (φ + t • φ')` is
differentiable on `[0, ε]` (`0 < ε`) with derivative `g t`, `dF ≠ 0`, and `|g t - dF| ≤ M * t`
on `[0, ε]`, then `|1 - kappaRatio F φ φ' dF ε| ≤ (M / (2 * |dF|)) * ε`. -/
theorem abs_one_sub_kappaRatio_le {F : Y → ℝ} {φ φ' : Y} {dF ε M : ℝ}
    {g : ℝ → ℝ} (hε : 0 < ε) (hdF : dF ≠ 0)
    (hF : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s : ℝ ↦ F (φ + s • φ')) (g t) (Icc 0 ε) t)
    (hM : ∀ t ∈ Icc 0 ε, |g t - dF| ≤ M * t) :
    |1 - kappaRatio F φ φ' dF ε| ≤ (M / (2 * |dF|)) * ε := by
  let h : ℝ → ℝ := fun t ↦ F (φ + t • φ') - F φ - t * dF
  have hh : ∀ t ∈ Icc 0 ε, HasDerivWithinAt h (g t - dF) (Icc 0 ε) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ s * dF) dF (Icc 0 ε) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 ε)).mul_const dF
    exact ((hF t ht).sub_const (F φ)).sub hlin
  have hbound := abs_sub_le_pow_of_hasDerivWithinAt (k := 1) hε.le hh (by simp [h])
    (fun t ht ↦ by simpa [pow_one] using hM t ht)
  have hhε : h ε = F (φ + ε • φ') - F φ - ε * dF := rfl
  rw [hhε] at hbound
  have hident : 1 - kappaRatio F φ φ' dF ε =
      -(ε⁻¹ * (F (φ + ε • φ') - F φ - ε * dF)) / dF := by
    rw [kappaRatio_def]; field_simp [hε.ne', hdF]; ring
  rw [hident, abs_div, abs_neg, abs_mul, abs_inv, abs_of_pos hε]
  calc
    (ε⁻¹ * |F (φ + ε • φ') - F φ - ε * dF|) / |dF|
        ≤ (ε⁻¹ * ((M / ((1 : ℕ) + 1 : ℝ)) * ε ^ (1 + 1))) / |dF| := by gcongr
    _ = (M / (2 * |dF|)) * ε := by field_simp [hε.ne', abs_pos.mpr hdF]; ring

/-- Exact linear-in-`ε` error formula for quadratic functionals
`F (φ + ε • φ') = F φ + ε * dF + ε^2 * q₂`. -/
theorem one_sub_kappaRatio_of_quadratic {F : Y → ℝ} {φ φ' : Y} {dF q₂ ε : ℝ}
    (hε : ε ≠ 0) (hdF : dF ≠ 0)
    (hquad : F (φ + ε • φ') = F φ + ε * dF + ε ^ 2 * q₂) :
    1 - kappaRatio F φ φ' dF ε = -(q₂ / dF) * ε := by
  rw [kappaRatio_def, hquad]; field_simp [hε, hdF]; ring

/-- Higher-order centered finite-difference `κ`-ratio
`(2 * ε)⁻¹ * (F(φ + ε • φ') - F(φ - ε • φ')) / dF` achieving $O(\epsilon^2)$ truncation order. -/
noncomputable def kappaRatioCentered (F : Y → ℝ) (φ φ' : Y) (dF ε : ℝ) : ℝ :=
  ((2 * ε)⁻¹ * (F (φ + ε • φ') - F (φ - ε • φ'))) / dF

theorem kappaRatioCentered_def (F : Y → ℝ) (φ φ' : Y) (dF ε : ℝ) :
    kappaRatioCentered F φ φ' dF ε =
      ((2 * ε)⁻¹ * (F (φ + ε • φ') - F (φ - ε • φ'))) / dF := by rfl

/-- Second-order $O(\epsilon^2)$ truncation bound for `kappaRatioCentered`: if
`s ↦ F (φ + s • φ')` has derivative `g` on `[0, ε]`, `s ↦ F (φ - s • φ')` has derivative
`-g(-s)` on `[0, ε]`, `dF ≠ 0`, and `|(g t + g (-t)) / 2 - dF| ≤ (M / 2) * t ^ 2`, then
`|1 - kappaRatioCentered F φ φ' dF ε| ≤ (M / (6 * |dF|)) * ε ^ 2`. -/
theorem abs_one_sub_kappaRatioCentered_le {F : Y → ℝ} {φ φ' : Y} {dF ε M : ℝ}
    {g : ℝ → ℝ} (hε : 0 < ε) (hdF : dF ≠ 0)
    (hFpos : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s : ℝ ↦ F (φ + s • φ')) (g t) (Icc 0 ε) t)
    (hFneg : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s : ℝ ↦ F (φ - s • φ')) (-g (-t)) (Icc 0 ε) t)
    (hM : ∀ t ∈ Icc 0 ε, |(g t + g (-t)) / 2 - dF| ≤ (M / 2) * t ^ 2) :
    |1 - kappaRatioCentered F φ φ' dF ε| ≤ (M / (6 * |dF|)) * ε ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ F (φ + t • φ') - F (φ - t • φ') - 2 * t * dF
  let f' : ℝ → ℝ := fun t ↦ g t + g (-t) - 2 * dF
  have hf : ∀ t ∈ Icc 0 ε, HasDerivWithinAt f (f' t) (Icc 0 ε) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ 2 * s * dF) (2 * dF) (Icc 0 ε) t := by
      simpa using ((hasDerivWithinAt_id t (Icc 0 ε)).const_mul 2).mul_const dF
    convert ((hFpos t ht).sub (hFneg t ht)).sub hlin using 1; simp [f', sub_neg_eq_add]
  have hfM : ∀ t ∈ Icc 0 ε, |f' t| ≤ M * t ^ 2 := fun t ht ↦ by
    have hmul : |(g t + g (-t)) - 2 * dF| = 2 * |(g t + g (-t)) / 2 - dF| := by
      have : (g t + g (-t)) - 2 * dF = 2 * ((g t + g (-t)) / 2 - dF) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num)]
    calc
      |f' t| = 2 * |(g t + g (-t)) / 2 - dF| := hmul
      _ ≤ 2 * ((M / 2) * t ^ 2) := mul_le_mul_of_nonneg_left (hM t ht) (by norm_num)
      _ = M * t ^ 2 := by ring
  have hbound := abs_sub_le_pow_of_hasDerivWithinAt (k := 2) hε.le hf (by simp [f]) hfM
  have hident : 1 - kappaRatioCentered F φ φ' dF ε = -((2 * ε)⁻¹ * f ε) / dF := by
    rw [kappaRatioCentered_def]; simp only [f]; field_simp [hε.ne', hdF]; ring
  rw [hident, abs_div, abs_neg, abs_mul, abs_inv, abs_of_pos (by positivity)]
  calc
    ((2 * ε)⁻¹ * |f ε|) / |dF| ≤
        ((2 * ε)⁻¹ * ((M / ((2 : ℕ) + 1 : ℝ)) * ε ^ (2 + 1))) / |dF| := by gcongr
    _ = (M / (6 * |dF|)) * ε ^ 2 := by field_simp [hε.ne', abs_pos.mpr hdF]; ring

/-- Perturbed diagnostic `κ`-ratio formed from numerically evaluated functional `F_num` (subject
to round-off errors) and numerically approximated Riesz pairing `dF_num` (subject to spatial and
temporal PDE discretization gradient errors). -/
noncomputable def perturbedKappaRatio (F_num : Y → ℝ) (φ φ' : Y) (dF_num ε : ℝ) : ℝ :=
  (ε⁻¹ * (F_num (φ + ε • φ') - F_num φ)) / dF_num

theorem perturbedKappaRatio_def (F_num : Y → ℝ) (φ φ' : Y) (dF_num ε : ℝ) :
    perturbedKappaRatio F_num φ φ' dF_num ε =
      (ε⁻¹ * (F_num (φ + ε • φ') - F_num φ)) / dF_num := by rfl

/-- Three-error decomposition for the diagnostic `κ`-test: if `F_num` approximates `F` within
round-off tolerance `δ_round` at `φ` and `φ + ε • φ'`, `dF_num ≠ 0` approximates the exact
directional derivative `dF` within discretization error `|dF_num - dF| ≤ δ_grad`, and `F` has
`M`-Lipschitz directional derivative on `[0, ε]`, then `|1 - perturbedKappaRatio ...|` is bounded
by the sum of:
1. subtractive-cancellation round-off error `(2 * δ_round / |dF_num|) * ε⁻¹`,
2. `ε`-independent gradient discretization error `δ_grad / |dF_num|`, and
3. finite-difference truncation error `(M / (2 * |dF_num|)) * ε`. -/
theorem abs_one_sub_perturbedKappaRatio_le {F F_num : Y → ℝ} {φ φ' : Y}
    {dF dF_num ε M δ_round δ_grad : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hdF_num : dF_num ≠ 0)
    (hround0 : |F_num φ - F φ| ≤ δ_round)
    (hroundε : |F_num (φ + ε • φ') - F (φ + ε • φ')| ≤ δ_round)
    (hgrad : |dF_num - dF| ≤ δ_grad)
    (hF : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s : ℝ ↦ F (φ + s • φ')) (g t) (Icc 0 ε) t)
    (hM : ∀ t ∈ Icc 0 ε, |g t - dF| ≤ M * t) :
    |1 - perturbedKappaRatio F_num φ φ' dF_num ε| ≤
      (2 * δ_round / |dF_num|) * ε⁻¹ + δ_grad / |dF_num| + (M / (2 * |dF_num|)) * ε := by
  let h : ℝ → ℝ := fun t ↦ F (φ + t • φ') - F φ - t * dF
  have hh : ∀ t ∈ Icc 0 ε, HasDerivWithinAt h (g t - dF) (Icc 0 ε) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ s * dF) dF (Icc 0 ε) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 ε)).mul_const dF
    exact ((hF t ht).sub_const (F φ)).sub hlin
  have htrunc := abs_sub_le_pow_of_hasDerivWithinAt (k := 1) hε.le hh (by simp [h])
    (fun t ht ↦ by simpa [pow_one] using hM t ht)
  have hhε : h ε = F (φ + ε • φ') - F φ - ε * dF := rfl
  rw [hhε] at htrunc
  let r_round : ℝ := (F_num (φ + ε • φ') - F (φ + ε • φ')) - (F_num φ - F φ)
  have h_round_le : |r_round| ≤ 2 * δ_round := by
    calc
      |r_round| ≤ |F_num (φ + ε • φ') - F (φ + ε • φ')| + |F_num φ - F φ| := abs_sub _ _
      _ ≤ δ_round + δ_round := add_le_add hroundε hround0
      _ = 2 * δ_round := by ring
  have hident : 1 - perturbedKappaRatio F_num φ φ' dF_num ε =
      ((dF_num - dF) - ε⁻¹ * r_round - ε⁻¹ * (F (φ + ε • φ') - F φ - ε * dF)) / dF_num := by
    rw [perturbedKappaRatio_def]
    dsimp only [r_round]
    field_simp [hε.ne', hdF_num]
    ring
  rw [hident, abs_div]
  have hnum_le : |(dF_num - dF) - ε⁻¹ * r_round - ε⁻¹ * (F (φ + ε • φ') - F φ - ε * dF)| ≤
      2 * δ_round * ε⁻¹ + δ_grad + (M / 2) * ε := by
    have htri1 := abs_sub ((dF_num - dF) - ε⁻¹ * r_round)
      (ε⁻¹ * (F (φ + ε • φ') - F φ - ε * dF))
    have htri2 := abs_sub (dF_num - dF) (ε⁻¹ * r_round)
    rw [abs_mul, abs_inv, abs_of_pos hε] at htri1 htri2
    have h1 : ε⁻¹ * |r_round| ≤ 2 * δ_round * ε⁻¹ := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h_round_le (inv_nonneg.mpr hε.le)
    have h2 : ε⁻¹ * |F (φ + ε • φ') - F φ - ε * dF| ≤ (M / 2) * ε := by
      calc
        ε⁻¹ * |F (φ + ε • φ') - F φ - ε * dF|
            ≤ ε⁻¹ * ((M / ((1 : ℕ) + 1 : ℝ)) * ε ^ (1 + 1)) :=
          mul_le_mul_of_nonneg_left htrunc (inv_nonneg.mpr hε.le)
        _ = (M / 2) * ε := by field_simp [hε.ne']; ring
    linarith
  calc
    |(dF_num - dF) - ε⁻¹ * r_round - ε⁻¹ * (F (φ + ε • φ') - F φ - ε * dF)| / |dF_num|
        ≤ (2 * δ_round * ε⁻¹ + δ_grad + (M / 2) * ε) / |dF_num| :=
      div_le_div_of_nonneg_right hnum_le (abs_nonneg dF_num)
    _ = (2 * δ_round / |dF_num|) * ε⁻¹ + δ_grad / |dF_num| + (M / (2 * |dF_num|)) * ε := by
      field_simp [abs_pos.mpr hdF_num]

end KappaGeneral

section KappaInnerProduct

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Riesz-inner-product specialization of `kappaRatio`. -/
noncomputable def kappaRiesz (F : Y → ℝ) (gradF φ φ' : Y) (ε : ℝ) : ℝ :=
  kappaRatio F φ φ' (inner ℝ gradF φ') ε

theorem kappaRiesz_def (F : Y → ℝ) (gradF φ φ' : Y) (ε : ℝ) :
    kappaRiesz F gradF φ φ' ε = kappaRatio F φ φ' (inner ℝ gradF φ') ε := by rfl

/-- Convergence of `kappaRiesz` to `1` as `ε → 0⁺` whenever `gradF` represents the nonzero
directional derivative `⟪gradF, φ'⟫ ≠ 0`. -/
theorem tendsto_kappaRiesz_one {F : Y → ℝ} {gradF φ φ' : Y}
    (hF : HasLineDerivAt ℝ F (inner ℝ gradF φ') φ φ') (hdF : inner ℝ gradF φ' ≠ 0) :
    Tendsto (kappaRiesz F gradF φ φ') (𝓝[>] 0) (𝓝 1) := by
  exact tendsto_kappaRatio_one hF hdF

end KappaInnerProduct

end KappaTest

/-! ### Section 3: Non-Degenerate Infinite-Dimensional Witness on `ℓ²(ℕ)` -/

section InfiniteDimensionalWitness

/-- Canonical infinite-dimensional real Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
abbrev ellTwo : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- `ellTwo` is not finite-dimensional over `ℝ`. -/
theorem ellTwo_not_finiteDimensional : ¬ FiniteDimensional ℝ ellTwo := by
  intro hfd
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hcoord := congrArg (fun f : ellTwo ↦ f n) hsum
    rw [lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sum, Finset.sum_apply] at hcoord
    have hterm : ∀ i ∈ s, (g i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) n =
        if i = n then g n else 0 := by
      intro i _
      rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
      by_cases hi : i = n
      · subst hi; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hi)]; simp [hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord
    simpa [hn] using hcoord
  have hlt := hli.lt_aleph0_of_finiteDimensional
  simp at hlt

/-- Smooth quadratic objective `J(φ) = (1 / 2) * ‖φ - e₀‖²` on `ℓ²(ℕ)`. -/
noncomputable def ellTwoObjective (φ : ellTwo) : ℝ :=
  (1 / 2 : ℝ) * ‖φ - lp.single 2 0 (1 : ℝ)‖ ^ 2

/-- Fréchet gradient map `φ ↦ φ - e₀` of `ellTwoObjective`. -/
noncomputable def ellTwoGradJ (φ : ellTwo) : ellTwo := φ - lp.single 2 0 (1 : ℝ)

/-- Non-homogeneous shifted quadratic constraint `C(φ) = (1 / 2) * (‖φ - e₀‖² - 1)` on `ℓ²(ℕ)`. -/
noncomputable def ellTwoShiftedSphere (φ : ellTwo) : ℝ :=
  (1 / 2 : ℝ) * (‖φ - lp.single 2 0 (1 : ℝ)‖ ^ 2 - 1)

/-- Homogeneous degree-2 quadratic energy `E(φ) = ‖φ‖²` on `ℓ²(ℕ)`. -/
noncomputable def ellTwoHomogEnergy (φ : ellTwo) : ℝ := ‖φ‖ ^ 2

/-- `ellTwoHomogEnergy` is homogeneous of degree 2 on `ℓ²(ℕ)`. -/
theorem isHomogeneousDeg2_ellTwoHomogEnergy : IsHomogeneousDeg2 ellTwoHomogEnergy := by
  intro β φ; simp [ellTwoHomogEnergy, norm_smul, mul_pow, sq_abs]

/-- `ellTwoObjective` has Fréchet derivative `innerSL ℝ (ellTwoGradJ φ)` at every `φ : ℓ²(ℕ)`. -/
theorem hasFDerivAt_ellTwoObjective (φ : ellTwo) :
    HasFDerivAt ellTwoObjective (innerSL ℝ (ellTwoGradJ φ)) φ := by
  have hsub : HasFDerivAt (fun ψ : ellTwo ↦ ψ - lp.single 2 0 (1 : ℝ))
      (ContinuousLinearMap.id ℝ ellTwo) φ := (hasFDerivAt_id φ).sub_const _
  have hnorm : HasFDerivAt (fun ψ : ellTwo ↦ ‖ψ - lp.single 2 0 (1 : ℝ)‖ ^ 2)
      (2 • (innerSL ℝ (ellTwoGradJ φ))) φ := by simpa [ellTwoGradJ] using hsub.norm_sq
  have hhalf := hnorm.const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (2 • innerSL ℝ (ellTwoGradJ φ)) = innerSL ℝ (ellTwoGradJ φ) := by
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq] at hhalf
  exact hhalf

/-- `ellTwoShiftedSphere` has Fréchet derivative `innerSL ℝ (φ - e₀)` at every `φ : ℓ²(ℕ)`. -/
theorem hasFDerivAt_ellTwoShiftedSphere (φ : ellTwo) :
    HasFDerivAt ellTwoShiftedSphere (innerSL ℝ (φ - lp.single 2 0 (1 : ℝ))) φ := by
  have hsub : HasFDerivAt (fun ψ : ellTwo ↦ ψ - lp.single 2 0 (1 : ℝ))
      (ContinuousLinearMap.id ℝ ellTwo) φ := (hasFDerivAt_id φ).sub_const _
  have hnorm : HasFDerivAt (fun ψ : ellTwo ↦ ‖ψ - lp.single 2 0 (1 : ℝ)‖ ^ 2)
      (2 • (innerSL ℝ (φ - lp.single 2 0 (1 : ℝ)))) φ := hsub.norm_sq
  have hhalf := (hnorm.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (2 • innerSL ℝ (φ - lp.single 2 0 (1 : ℝ))) =
      innerSL ℝ (φ - lp.single 2 0 (1 : ℝ)) := by
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq] at hhalf
  exact hhalf

private lemma inner_single_one_eq_zero {i j : ℕ} (hij : i ≠ j) :
    inner ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) = 0 := by
  rw [lp.inner_single_left]
  change inner ℝ (1 : ℝ) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) i) = 0
  rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) hij, inner_zero_right]

/-- Non-trivial $O(\tau^2)$ drift and explicit second-order constraint departure on `ℓ²(ℕ)`:
taking `J₂(φ) = (1 / 2) * ‖φ - e₁‖²` and `C(φ) = (1 / 2) * (‖φ - e₀‖² - 1)` at
`φ₀ = e₀ + e₂` (so `C φ₀ = 0`), a projected gradient step with `τ = 1` satisfies the $O(\tau^2)$
drift bound yet leaves `{φ | C φ = 0}` strictly (`C (projGradStep ... 1 φ₀) ≠ 0`). -/
theorem ellTwo_projGradStep_drift_ne_zero :
    let e₀ : ellTwo := lp.single 2 0 (1 : ℝ)
    let e₁ : ellTwo := lp.single 2 1 (1 : ℝ)
    let e₂ : ellTwo := lp.single 2 2 (1 : ℝ)
    let φ₀ : ellTwo := e₀ + e₂
    let gradJ : ellTwo → ellTwo := fun φ ↦ φ - e₁
    let normalC : ellTwo → ellTwo := fun φ ↦ φ - e₀
    ellTwoShiftedSphere φ₀ = 0 ∧
      |ellTwoShiftedSphere (projGradStep gradJ normalC 1 φ₀) - ellTwoShiftedSphere φ₀| ≤
        ((1 : ℝ) / 2) * ‖gradJ φ₀‖ ^ 2 * (1 : ℝ) ^ 2 ∧
      ellTwoShiftedSphere (projGradStep gradJ normalC 1 φ₀) ≠ 0 := by
  dsimp only
  set e₀ : ellTwo := lp.single 2 0 (1 : ℝ)
  set e₁ : ellTwo := lp.single 2 1 (1 : ℝ)
  set e₂ : ellTwo := lp.single 2 2 (1 : ℝ)
  set φ₀ : ellTwo := e₀ + e₂
  let gradJ : ellTwo → ellTwo := fun φ ↦ φ - e₁
  let normalC : ellTwo → ellTwo := fun φ ↦ φ - e₀
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hC0 : ellTwoShiftedSphere φ₀ = 0 := by simp [ellTwoShiftedSphere, φ₀, e₀, he₂_norm]
  have h_e₁_e₂ : inner ℝ e₁ e₂ = 0 := inner_single_one_eq_zero (by decide : (1 : ℕ) ≠ 2)
  have h_e₀_e₂ : inner ℝ e₀ e₂ = 0 := inner_single_one_eq_zero (by decide : (0 : ℕ) ≠ 2)
  have h_e₀_e₁ : inner ℝ e₀ e₁ = 0 := inner_single_one_eq_zero (by decide : (0 : ℕ) ≠ 1)
  have hnormal_val : normalC φ₀ = e₂ := by simp [normalC, φ₀]
  have hgrad_val : gradJ φ₀ = e₀ + e₂ - e₁ := by simp [gradJ, φ₀]
  have hinner_gn : inner ℝ (gradJ φ₀) (normalC φ₀) = 1 := by
    rw [hgrad_val, hnormal_val, inner_sub_left, inner_add_left, h_e₀_e₂,
      real_inner_self_eq_norm_sq, he₂_norm, h_e₁_e₂]
    norm_num
  have hinner_nn : inner ℝ (normalC φ₀) (normalC φ₀) = 1 := by
    rw [hnormal_val, real_inner_self_eq_norm_sq, he₂_norm]; norm_num
  have hproj : tangentProj1 (normalC φ₀) (gradJ φ₀) = e₀ - e₁ := by
    rw [tangentProj1_def, lagrangeMultiplier1_def, hinner_gn, hinner_nn, div_one, one_smul,
      hgrad_val, hnormal_val]
    abel
  have hstep : projGradStep gradJ normalC 1 φ₀ - e₀ = e₂ - e₀ + e₁ := by
    rw [projGradStep_def, one_smul, hproj]; dsimp [φ₀]; abel
  have hdrift : |ellTwoShiftedSphere (projGradStep gradJ normalC 1 φ₀) - ellTwoShiftedSphere φ₀| ≤
      ((1 : ℝ) / 2) * ‖gradJ φ₀‖ ^ 2 * (1 : ℝ) ^ 2 := by
    have hLip : LipschitzWith 1 (fun ψ : ellTwo ↦ innerSL ℝ (ψ - e₀)) := by
      refine LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_
      have hsub : innerSL ℝ (ψ₁ - e₀) - innerSL ℝ (ψ₂ - e₀) = innerSL ℝ (ψ₁ - ψ₂) := by
        ext v; simp
      rw [dist_eq_norm, dist_eq_norm, hsub]
      refine opNorm_le_bound _ (mul_nonneg NNReal.zero_le_coe (norm_nonneg _)) fun v ↦ ?_
      rw [NNReal.coe_one, one_mul, innerSL_apply_apply, Real.norm_eq_abs]
      exact norm_inner_le_norm (𝕜 := ℝ) (ψ₁ - ψ₂) v
    have hN : normalC φ₀ = rieszRepresenter (innerSL ℝ (φ₀ - e₀)) :=
      (rieszRepresenter_eq_iff.mpr fun _ ↦ rfl).symm
    exact abs_projGradStep_constraint_sub_le_of_lipschitz (C := ellTwoShiftedSphere)
      (C' := fun ψ ↦ innerSL ℝ (ψ - e₀)) (gradJ := gradJ) (normalC := normalC)
      (φ := φ₀) (τ := 1) (L := 1) (by norm_num) hasFDerivAt_ellTwoShiftedSphere hN hLip
  have hnorm_sq : ‖e₂ - e₀ + e₁‖ ^ 2 = 3 := by
    have h_e₂_e₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h_e₁_e₂
    have h_e₂_e₀ : inner ℝ e₂ e₀ = 0 := by rw [real_inner_comm]; exact h_e₀_e₂
    have hinner1 : inner ℝ (e₂ - e₀) e₁ = 0 := by
      rw [inner_sub_left, h_e₂_e₁, h_e₀_e₁, sub_zero]
    have h1 := norm_add_sq_real (e₂ - e₀) e₁
    have h2 := norm_sub_sq_real e₂ e₀
    rw [he₂_norm, he₀_norm, h_e₂_e₀] at h2
    rw [hinner1, he₁_norm] at h1
    linarith
  have hne : ellTwoShiftedSphere (projGradStep gradJ normalC 1 φ₀) ≠ 0 := by
    rw [ellTwoShiftedSphere]
    change (1 / 2 : ℝ) * (‖projGradStep gradJ normalC 1 φ₀ - e₀‖ ^ 2 - 1) ≠ 0
    rw [hstep, hnorm_sq]; norm_num
  exact ⟨hC0, hdrift, hne⟩

/-- Exact constraint preservation via `quadRetract` along `retractedGradFlow` on `ℓ²(ℕ)` for the
homogeneous energy manifold `{φ | ellTwoHomogEnergy φ = 1}`. -/
theorem ellTwo_retractedGradFlow_exact :
    let φ₀ : ellTwo := lp.single 2 1 (1 : ℝ)
    let normalE : ellTwo → ellTwo := fun φ ↦ (2 : ℝ) • φ
    let τ : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
    ∀ n : ℕ, ellTwoHomogEnergy
      (retractedGradFlow ellTwoHomogEnergy 1 ellTwoGradJ normalE τ φ₀ n) = 1 := by
  dsimp only
  set e₀ : ellTwo := lp.single 2 0 (1 : ℝ)
  set φ₀ : ellTwo := lp.single 2 1 (1 : ℝ)
  let normalE : ellTwo → ellTwo := fun φ ↦ (2 : ℝ) • φ
  let τ : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hφ₀_norm : ‖φ₀‖ = 1 := by simp [φ₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have step_pos_of_norm : ∀ ψ : ellTwo, ‖ψ‖ = 1 →
      0 < ellTwoHomogEnergy (projGradStep ellTwoGradJ normalE (1 / 4 : ℝ) ψ) := by
    intro ψ hψ
    set s := projGradStep ellTwoGradJ normalE (1 / 4 : ℝ) ψ
    have hnorm_d : ‖tangentProj1 (normalE ψ) (ellTwoGradJ ψ)‖ ≤ 2 := by
      calc
        ‖tangentProj1 (normalE ψ) (ellTwoGradJ ψ)‖ ≤ ‖ellTwoGradJ ψ‖ :=
          norm_tangentProj1_le _ _
        _ = ‖ψ - e₀‖ := rfl
        _ ≤ ‖ψ‖ + ‖e₀‖ := norm_sub_le ψ e₀
        _ = 2 := by rw [hψ, he₀_norm]; norm_num
    have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have htri := norm_sub_norm_le ψ ((1 / 4 : ℝ) • tangentProj1 (normalE ψ) (ellTwoGradJ ψ))
      have hs_eq : s = ψ - (1 / 4 : ℝ) • tangentProj1 (normalE ψ) (ellTwoGradJ ψ) :=
        projGradStep_def _ _ _ _
      have hsmul : ‖(1 / 4 : ℝ) • tangentProj1 (normalE ψ) (ellTwoGradJ ψ)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      rw [hs_eq]
      exact (by linarith : 1 / 2 ≤ ‖ψ‖ - ‖(1 / 4 : ℝ) •
        tangentProj1 (normalE ψ) (ellTwoGradJ ψ)‖).trans htri
    exact sq_pos_of_pos (by linarith)
  have hpos : ∀ n : ℕ, 0 < ellTwoHomogEnergy (projGradStep ellTwoGradJ normalE (τ n)
      (retractedGradFlow ellTwoHomogEnergy 1 ellTwoGradJ normalE τ φ₀ n)) := by
    intro n
    have hnorm_prev :
        ‖retractedGradFlow ellTwoHomogEnergy 1 ellTwoGradJ normalE τ φ₀ n‖ = 1 := by
      induction n with
      | zero => exact hφ₀_norm
      | succ k ih =>
          have hmem := quadRetract_mem isHomogeneousDeg2_ellTwoHomogEnergy zero_le_one
            (step_pos_of_norm _ ih)
          have hnext : ellTwoHomogEnergy
              (retractedGradFlow ellTwoHomogEnergy 1 ellTwoGradJ normalE τ φ₀ (k + 1)) = 1 := by
            simpa [retractedGradFlow_succ, retractedGradStep_def, τ] using hmem
          rw [ellTwoHomogEnergy] at hnext
          nlinarith [norm_nonneg
            (retractedGradFlow ellTwoHomogEnergy 1 ellTwoGradJ normalE τ φ₀ (k + 1))]
    exact step_pos_of_norm _ hnorm_prev
  exact retractedGradFlow_mem isHomogeneousDeg2_ellTwoHomogEnergy zero_le_one
    (by simp [ellTwoHomogEnergy, hφ₀_norm]) hpos

/-- Non-degenerate `κ`-test convergence to `1` on `ℓ²(ℕ)` with nonzero directional derivative. -/
theorem ellTwo_kappaRiesz_tendsto_one :
    let φ : ellTwo := lp.single 2 0 (2 : ℝ)
    let φ' : ellTwo := lp.single 2 0 (1 : ℝ)
    inner ℝ (ellTwoGradJ φ) φ' ≠ 0 ∧
      Tendsto (kappaRiesz ellTwoObjective (ellTwoGradJ φ) φ φ') (𝓝[>] 0) (𝓝 1) := by
  dsimp only
  set φ : ellTwo := lp.single 2 0 (2 : ℝ)
  set φ' : ellTwo := lp.single 2 0 (1 : ℝ)
  have hgrad : ellTwoGradJ φ = φ' := by
    rw [ellTwoGradJ, ← lp.single_sub, show (2 : ℝ) - 1 = 1 by norm_num]
  have hdne : inner ℝ (ellTwoGradJ φ) φ' ≠ 0 := by
    rw [hgrad, real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    norm_num
  exact ⟨hdne, tendsto_kappaRiesz_one ((hasFDerivAt_ellTwoObjective φ).hasGateauxDerivAt φ') hdne⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2312_01929
