module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2306_06586.GradientFlow
public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Invariant Energy Convexification (IEC) for Gradient Flows

This module formalizes Section 2 of Yukun Yue, *"Two novel numerical methods for gradient flows:
generalizations of the Invariant Energy Quadratization method"* (`arXiv:2306.06586v1`), developing
the continuous and semi-discrete Invariant Energy Convexification (IEC) framework, its modified
energy dissipation laws, cumulative chemical-potential estimates and sharpness counterexamples, and
concrete quadratic, Softplus, exponential, and polynomial instances.

## Main declarations

- `IsIECConvexifierOn`, `IsIECConvexifier`, `iecModifiedEnergy`, `iecModifiedEnergy_sq`,
  `iecModifiedEnergy_eq_unitFreeEnergy_add`, `IsIECFlowSolution`,
  `isIECFlowSolution_iff_isUnitGradientFlowSolution`,
  `hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution`,
  `deriv_iecModifiedEnergy_nonpos_of_isIECFlowSolution`,
  `hasDerivAt_iecModifiedEnergy_l2FlowOp_of_isIECFlowSolution`,
  `hasDerivAt_iecModifiedEnergy_hMinusOneFlowOp_of_isIECFlowSolution`: Section 2.1 convexifier
  hypotheses, IEC modified energy, continuous IEC PDE system, equivalence with
  `IsUnitGradientFlowSolution`, and continuous modified-energy dissipation rate (valid for any `C¹`
  function `c` without convexity).
- `IsIECStep`, `isIECStep_iff_schurEliminated`, `iecModifiedEnergy_sub_le_of_isIECStep_on`,
  `iecModifiedEnergy_le_of_isIECStep_on`, `iecModifiedEnergy_sub_le_of_isIECStep`,
  `iecModifiedEnergy_le_of_isIECStep`, `iecModifiedEnergy_le_of_concave`: Section 2.2 first-order
  semi-discrete IEC scheme, Schur-complement eliminated linear operator equation for `φ_new`,
  modified-energy dissipation laws (subset-restricted and global `L`-smoothness), and the concave
  `L = 0` stability variant.
- `IsIECTrajectory`, `iec_cumulative_dissipation_le_sub`,
  `iec_cumulative_dissipation_hMinusOneFlowOp_le_sub`,
  `iec_cumulative_dissipation_l2FlowOp_le_sub`, `iec_cumulative_dissipation_le_init_of_nonneg`,
  `iec_cumulative_dissipation_hMinusOneFlowOp_le_init_of_nonneg`,
  `iec_cumulative_dissipation_l2FlowOp_le_init_of_nonneg`: `N`-step IEC trajectories and cumulative
  dissipation bounds (both unconditional `-E^N + E^0` telescoping bounds and `≤ E^0` bounds under
  `∀ s, 0 ≤ c s`, specialized to `hMinusOneFlowOp` and `l2FlowOp`).
- `signedSoftplus`, `isLSmooth1D_signedSoftplus`, `isIECConvexifier_signedSoftplus`,
  `iec_cor24_unshifted_index_counterexample`, `iec_cor24_signed_convexifier_counterexample`:
  sharpness witnesses for cumulative chemical-potential bounds (unshifted `n = 0` index violation on
  `sinCosMode2D`, and a smooth strictly convex `(1 / 4)`-smooth convexifier `signedSoftplus` with
  full range `ℝ` whose 1-step trajectory drives `E¹ < 0` so `-E¹ + E⁰ > E⁰`).
- `isIECStep_sq_one_two_iff_isIEQStepWithWeight`, `hasDerivAt_deriv_softplus`,
  `deriv_deriv_softplus`, `deriv_deriv_softplus_pos`, `deriv_deriv_softplus_le_quarter`,
  `contDiff_softplus`, `isLSmooth1D_softplus`, `isIECConvexifier_softplus`, `softplusAux`,
  `softplusWeight`, `softplus_softplusAux`, `deriv_softplus_mul_softplusWeight`,
  `hasDerivAt_softplusAux`, `softplus_iec_cumulative_dissipation_le_init`, `isLSmoothOn1D_exp_Icc`,
  `isLSmoothOn1D_pow_Icc`: Section 2.3 recovery of IEQ at `c(r) = r²`, `α = 1`, `L = 2`; Softplus
  second-derivative calculus, `(1 / 4)`-smoothness, and auxiliary transformations; and local
  `L`-smoothness of `Real.exp` and `r ↦ r ^ k` (`k ≥ 3`) on compact intervals.

## Source correspondence

- `arXiv:2306.06586v1`, Section 2.1, eqs. (2.1), (2.2a)–(2.2c), (2.3) (`main.tex:215–253`):
  `IsIECConvexifierOn`, `IsIECConvexifier`, `iecModifiedEnergy`,
  `iecModifiedEnergy_eq_unitFreeEnergy_add`, `IsIECFlowSolution`,
  `isIECFlowSolution_iff_isUnitGradientFlowSolution`,
  `hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution`,
  `deriv_iecModifiedEnergy_nonpos_of_isIECFlowSolution`.
- `arXiv:2306.06586v1`, Section 2.2, eqs. (2.4a)–(2.4c), (2.5), (2.6) (`main.tex:254–342`):
  `IsIECStep`, `isIECStep_iff_schurEliminated`, `iecModifiedEnergy_sub_le_of_isIECStep_on`,
  `iecModifiedEnergy_le_of_isIECStep_on`, `iecModifiedEnergy_sub_le_of_isIECStep`,
  `iecModifiedEnergy_le_of_isIECStep`, `iecModifiedEnergy_le_of_concave`, `IsIECTrajectory`,
  `iec_cumulative_dissipation_le_sub`, `iec_cumulative_dissipation_le_init_of_nonneg`,
  `iec_cor24_unshifted_index_counterexample`, `iec_cor24_signed_convexifier_counterexample`.
- `arXiv:2306.06586v1`, Section 2.3, eqs. (2.7)–(2.8) (`main.tex:343–394`):
  `isIECStep_sq_one_two_iff_isIEQStepWithWeight`, `deriv_deriv_softplus`,
  `deriv_deriv_softplus_pos`, `deriv_deriv_softplus_le_quarter`, `isLSmooth1D_softplus`,
  `isIECConvexifier_softplus`, `softplusAux`, `softplusWeight`, `softplus_softplusAux`,
  `deriv_softplus_mul_softplusWeight`, `hasDerivAt_softplusAux`,
  `softplus_iec_cumulative_dissipation_le_init`, `isLSmoothOn1D_exp_Icc`, `isLSmoothOn1D_pow_Icc`.

## Formalization Notes

- Statement discrepancy in `arXiv:2306.06586v1`, Section 2.2 (`main.tex:327–341`): summing
  `(𝒢 μ^{k+1}, μ^{k+1}) Δt ≥ E^{k+1} - E^k` over `k = 0, …, N - 1` yields
  `-∑_{k=0}^{N-1} (𝒢 μ^{k+1}, μ^{k+1}) Δt ≤ -E^N + E^0` (`iec_cumulative_dissipation_le_sub`)
  rather than an unshifted sum starting at `μ^0` (`iec_cor24_unshifted_index_counterexample`), and
  `-E^N + E^0 ≤ E^0` requires `0 ≤ E^N` (for instance `∀ s, 0 ≤ c s`, proved in
  `iec_cumulative_dissipation_le_init_of_nonneg`); for `signedSoftplus r = r + Real.softplus r`, a
  single IEC step can drive `E^1 < 0` and `(∫ μ₁²) Δt > E^0`
  (`iec_cor24_signed_convexifier_counterexample`).
- Typographical sign in `arXiv:2306.06586v1`, Section 2.3 (`main.tex:349`): `c''(r)` for
  `c(r) = ln(1 + e^r)` is `+e^r / (1 + e^r)^2 ∈ (0, 1 / 4]` rather than `-e^r / (1 + e^r)^2`
  (`deriv_deriv_softplus`, `deriv_deriv_softplus_pos`, `deriv_deriv_softplus_le_quarter`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06586

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  PeriodicBoxGreen Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Continuous IEC Reformulation and Modified Energy Dissipation -/

section ContinuousIEC
variable {d : ℕ}

/-- Section 2.1 convexifier hypotheses on `K ⊆ ℝ` for `c : ℝ → ℝ`: `0 < L`, `K` is connected, `c`
is convex and strictly increasing on `K`, `(0, ∞) ⊆ c '' K`, and `IsLSmoothOn1D L K c`. -/
@[expose]
def IsIECConvexifierOn (L : ℝ) (K : Set ℝ) (c : ℝ → ℝ) : Prop :=
  0 < L ∧ IsConnected K ∧ ConvexOn ℝ K c ∧ StrictMonoOn c K ∧
    Ioi (0 : ℝ) ⊆ c '' K ∧ IsLSmoothOn1D L K c
theorem isIECConvexifierOn_def (L : ℝ) (K : Set ℝ) (c : ℝ → ℝ) :
    IsIECConvexifierOn L K c = (0 < L ∧ IsConnected K ∧ ConvexOn ℝ K c ∧ StrictMonoOn c K ∧
      Ioi (0 : ℝ) ⊆ c '' K ∧ IsLSmoothOn1D L K c) := rfl
@[simp, grind =] theorem isIECConvexifierOn_iff {L : ℝ} {K : Set ℝ} {c : ℝ → ℝ} :
    IsIECConvexifierOn L K c ↔ 0 < L ∧ IsConnected K ∧ ConvexOn ℝ K c ∧ StrictMonoOn c K ∧
      Ioi (0 : ℝ) ⊆ c '' K ∧ IsLSmoothOn1D L K c := Iff.rfl

/-- Global (`K = Set.univ`) IEC convexifier predicate `IsIECConvexifierOn L Set.univ c`. -/
@[expose]
def IsIECConvexifier (L : ℝ) (c : ℝ → ℝ) : Prop := IsIECConvexifierOn L univ c
theorem isIECConvexifier_def (L : ℝ) (c : ℝ → ℝ) :
    IsIECConvexifier L c = IsIECConvexifierOn L univ c := rfl
@[simp, grind =] theorem isIECConvexifier_iff {L : ℝ} {c : ℝ → ℝ} :
    IsIECConvexifier L c ↔
      0 < L ∧ ConvexOn ℝ univ c ∧ StrictMono c ∧ Ioi (0 : ℝ) ⊆ range c ∧ IsLSmooth1D L c := by
  rw [isIECConvexifier_def, isIECConvexifierOn_iff]; simp [isConnected_univ, strictMonoOn_univ]

/-- Every `IsIECConvexifierOn L K c` admits a unique preimage in `K` for each `y > 0`. -/
theorem IsIECConvexifierOn.existsUnique_mem_of_pos {L : ℝ} {K : Set ℝ} {c : ℝ → ℝ}
    (hc : IsIECConvexifierOn L K c) {y : ℝ} (hy : 0 < y) : ∃! r : ℝ, r ∈ K ∧ c r = y := by
  obtain ⟨r, hrK, hcr⟩ := hc.2.2.2.2.1 hy
  exact ⟨r, ⟨hrK, hcr⟩, fun r' ⟨hr'K, hcr'⟩ ↦ hc.2.2.2.1.injOn hr'K hrK (hcr'.trans hcr.symm)⟩

/-- IEC modified energy `(1 / 2) * ∫ ‖spatialGrad φ x‖² + ∫ c (r x)` on `euclideanBox a b`. -/
@[expose]
def iecModifiedEnergy (a b : EuclideanSpace ℝ (Fin d)) (c : ℝ → ℝ)
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + ∫ x in euclideanBox a b, c (r x)
theorem iecModifiedEnergy_def (a b : EuclideanSpace ℝ (Fin d)) (c : ℝ → ℝ)
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) : iecModifiedEnergy a b c φ r =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) +
        ∫ x in euclideanBox a b, c (r x) := rfl

/-- At `c(r) = r²`, `iecModifiedEnergy` coincides identically with `ieqModifiedEnergy`. -/
@[simp, grind =] theorem iecModifiedEnergy_sq (a b : EuclideanSpace ℝ (Fin d))
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) :
    iecModifiedEnergy a b (fun s : ℝ ↦ s ^ 2) φ r = ieqModifiedEnergy a b φ r := by
  rw [iecModifiedEnergy_def, ieqModifiedEnergy_def]

/-- Exact consistency of `iecModifiedEnergy` with `unitFreeEnergy` when `c (r x) = F (φ x) + A₁` on
`euclideanBox a b`. -/
theorem iecModifiedEnergy_eq_unitFreeEnergy_add (a b : EuclideanSpace ℝ (Fin d)) {c F : ℝ → ℝ}
    (hF : Continuous F) {A₁ : ℝ} {φ r : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcr : ∀ x ∈ euclideanBox a b, c (r x) = F (φ x) + A₁) :
    iecModifiedEnergy a b c φ r = unitFreeEnergy a b F φ + A₁ * volume.real (euclideanBox a b) := by
  have hintF : IntegrableOn (fun x ↦ F (φ x)) (euclideanBox a b) volume :=
    (hF.comp hφ.continuous).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hintA : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ A₁) (euclideanBox a b) volume :=
    integrableOn_const (isCompact_euclideanBox a b).measure_lt_top.ne
  have hint_cr : ∫ x in euclideanBox a b, c (r x) = ∫ x in euclideanBox a b, (F (φ x) + A₁) :=
    setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x hx ↦ hcr x hx
  rw [iecModifiedEnergy_def, unitFreeEnergy_def, hint_cr, integral_add hintF hintA,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real _), add_assoc]

/-- Nonnegativity of `iecModifiedEnergy` whenever `c` is everywhere nonnegative on `ℝ`. -/
theorem iecModifiedEnergy_nonneg_of_nonneg (a b : EuclideanSpace ℝ (Fin d)) {c : ℝ → ℝ}
    (hc : ∀ s, 0 ≤ c s) (φ r : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ iecModifiedEnergy a b c φ r := by
  rw [iecModifiedEnergy_def]
  exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun x ↦ hc (r x))

/-- Continuous IEC reformulated gradient-flow system at time `t`:
`∂_t φ = G μ`, `μ = -Δ φ + c'(r) * dr_dφ`, and `∂_t r = dr_dφ * ∂_t φ`. -/
@[expose]
def IsIECFlowSolution (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
    μ t x = -Δ (φ t) x + deriv c (r t x) * dr_dφ t x ∧
    deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t
theorem isIECFlowSolution_def (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsIECFlowSolution G c φ μ r dr_dφ t = ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
      μ t x = -Δ (φ t) x + deriv c (r t x) * dr_dφ t x ∧
      deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t := rfl
@[simp, grind =] theorem isIECFlowSolution_iff
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsIECFlowSolution G c φ μ r dr_dφ t ↔ ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
      μ t x = -Δ (φ t) x + deriv c (r t x) * dr_dφ t x ∧
      deriv (fun s ↦ r s x) t = dr_dφ t x * deriv (fun s ↦ φ s x) t := Iff.rfl

/-- Every continuous IEC solution satisfying `deriv c (r t x) * dr_dφ t x = f (φ t x)` solves
`IsUnitGradientFlowSolution G f φ μ t`. -/
theorem IsIECFlowSolution.isUnitGradientFlowSolution
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c f : ℝ → ℝ} {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hsol : IsIECFlowSolution G c φ μ r dr_dφ t)
    (hchain : ∀ x, deriv c (r t x) * dr_dφ t x = f (φ t x)) :
    IsUnitGradientFlowSolution G f φ μ t := fun x ↦ ⟨(hsol x).1, by rw [(hsol x).2.1, hchain x]⟩

/-- **Equivalence between the continuous IEC system and `IsUnitGradientFlowSolution`** when
`c (r s x) = F (φ s x) + A₁`, `deriv c (r t x) ≠ 0`, `deriv c (r t x) * dr_dφ t x = f (φ t x)`,
`HasDerivAt F (f (φ t x)) (φ t x)`, `c` is differentiable at `r t x`, and `φ · x`, `r · x` are
differentiable at `t`. -/
theorem isIECFlowSolution_iff_isUnitGradientFlowSolution
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c F f : ℝ → ℝ} {A₁ : ℝ} {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hcr : ∀ s x, c (r s x) = F (φ s x) + A₁) (hc_diff : ∀ x, DifferentiableAt ℝ c (r t x))
    (hc_ne : ∀ x, deriv c (r t x) ≠ 0) (hF : ∀ x, HasDerivAt F (f (φ t x)) (φ t x))
    (hφ_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hr_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ r s x) t)
    (hchain : ∀ x, deriv c (r t x) * dr_dφ t x = f (φ t x)) :
    IsIECFlowSolution G c φ μ r dr_dφ t ↔ IsUnitGradientFlowSolution G f φ μ t := by
  refine ⟨fun hiec ↦ hiec.isUnitGradientFlowSolution hchain, fun hgf x ↦ ?_⟩
  obtain ⟨hφ_t, hμ_t⟩ := hgf x; refine ⟨hφ_t, by rw [hμ_t, ← hchain x], ?_⟩
  have hlhs : HasDerivAt (fun s ↦ c (r s x)) (deriv c (r t x) * deriv (fun s ↦ r s x) t) t := by
    simpa only [Function.comp_def] using (hc_diff x).hasDerivAt.comp t (hr_diff x).hasDerivAt
  have hrhs : HasDerivAt (fun s ↦ F (φ s x) + A₁) (f (φ t x) * deriv (fun s ↦ φ s x) t) t := by
    simpa only [Function.comp_def] using ((hF x).comp t (hφ_diff x).hasDerivAt).add_const A₁
  rw [show (fun s ↦ c (r s x)) = fun s ↦ F (φ s x) + A₁ from funext fun s ↦ hcr s x] at hlhs
  exact mul_left_cancel₀ (hc_ne x) <| by
    linear_combination hlhs.unique hrhs - deriv (fun s ↦ φ s x) t * hchain x

private lemma continuous_deriv_time_of_contDiff_one
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (t₀ : ℝ) :
    Continuous (fun x ↦ deriv (fun s ↦ u s x) t₀) := by
  have hEq : (fun x ↦ deriv (fun s ↦ u s x) t₀) = fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
        (fderiv ℝ (Function.uncurry u) (t₀, x)) := funext fun x ↦ by
    have hd : DifferentiableAt ℝ (Function.uncurry u) (t₀, x) :=
      hu.differentiable one_ne_zero (t₀, x)
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
    exact (show HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t₀, x) (1, 0)) t₀ by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        (hd.hasFDerivAt.comp t₀ hinl).hasDerivAt).deriv
  rw [hEq]; exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
    ((hu.fderiv_right (m := 0) le_rfl).continuous.comp (continuous_const.prodMk continuous_id))

/-- **Continuous IEC modified-energy dissipation rate**: for *any* `C¹` scalar function `c`
(requiring neither convexity nor `L`-smoothness of `c`), along a `C²` space-time box-periodic `φ`
and `C¹` space-time `r` solving `IsIECFlowSolution G c φ μ r dr_dφ t₀`,
`t ↦ iecModifiedEnergy a b c (φ t) (r t)` has derivative
`∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x` at `t₀`. -/
theorem hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) {t₀ : ℝ}
    (hsol : IsIECFlowSolution G c φ μ r dr_dφ t₀) :
    HasDerivAt (fun t ↦ iecModifiedEnergy a b c (φ t) (r t))
      (∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x) t₀ := by
  have hd_sum := (hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox hab hφ hφ_per
    t₀).fun_add (hasDerivAt_integral_comp_euclideanBox hab hc hr t₀)
  have hdtφ := continuous_deriv_time_of_contDiff_one (hφ.of_le (by norm_num)) t₀
  have hdtr := continuous_deriv_time_of_contDiff_one hr t₀
  have hφt₀ : ContDiff ℝ 2 (φ t₀) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hrt₀ : ContDiff ℝ 1 (r t₀) := hr.comp (contDiff_const.prodMk contDiff_id)
  have hint1 : IntegrableOn (fun x ↦ deriv (fun s ↦ φ s x) t₀ * (-Δ (φ t₀) x))
      (euclideanBox a b) volume :=
    (hdtφ.mul (hφt₀.laplacian (m := 0) (by norm_num)).continuous.neg
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn (fun x ↦ deriv c (r t₀ x) * deriv (fun s ↦ r s x) t₀)
      (euclideanBox a b) volume :=
    (((hc.continuous_deriv le_rfl).comp hrt₀.continuous).mul hdtr
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  refine (show HasDerivAt (fun t ↦ iecModifiedEnergy a b c (φ t) (r t)) _ t₀ from hd_sum
    ).congr_deriv ?_
  rw [← integral_add hint1 hint2]
  refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
  obtain ⟨hφ_x, hμ_x, hr_x⟩ := hsol x; rw [hr_x, hφ_x, hμ_x]; ring

/-- **Continuous IEC modified-energy dissipation inequality**: when `IsDissipativeBoxOp a b G`
holds and `μ t₀` is `C²` box-periodic, `deriv (fun t ↦ iecModifiedEnergy a b c (φ t) (r t)) t₀ ≤ 0`
for any `C¹` function `c`. -/
theorem deriv_iecModifiedEnergy_nonpos_of_isIECFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsIECFlowSolution G c φ μ r dr_dφ t₀) :
    deriv (fun t ↦ iecModifiedEnergy a b c (φ t) (r t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution hab hc hφ hφ_per hr hsol).deriv]
  exact hG.integral_mul_self_nonpos hμ hμ_per

/-- Specialization of the continuous IEC dissipation rate to `G = l2FlowOp` (`𝒢 = -I`). -/
theorem hasDerivAt_iecModifiedEnergy_l2FlowOp_of_isIECFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) {t₀ : ℝ}
    (hsol : IsIECFlowSolution l2FlowOp c φ μ r dr_dφ t₀) :
    HasDerivAt (fun t ↦ iecModifiedEnergy a b c (φ t) (r t))
      (-∫ x in euclideanBox a b, (μ t₀ x) ^ 2) t₀ := by
  rw [← integral_l2FlowOp_mul_self a b (μ t₀)]
  exact hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution hab hc hφ hφ_per hr hsol

/-- Specialization of the continuous IEC dissipation rate to `G = hMinusOneFlowOp` (`𝒢 = Δ`). -/
theorem hasDerivAt_iecModifiedEnergy_hMinusOneFlowOp_of_isIECFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    {φ μ r dr_dφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : ContDiff ℝ 1 (Function.uncurry r)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsIECFlowSolution hMinusOneFlowOp c φ μ r dr_dφ t₀) :
    HasDerivAt (fun t ↦ iecModifiedEnergy a b c (φ t) (r t))
      (-∫ x in euclideanBox a b, ‖spatialGrad (μ t₀) x‖ ^ 2) t₀ := by
  rw [← integral_hMinusOneFlowOp_mul_self hμ hμ_per]
  exact hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution hab hc hφ hφ_per hr hsol

end ContinuousIEC

/-! ### 2. Semi-Discrete IEC Scheme, Energy Stability, and Cumulative Estimates -/

section SemiDiscreteIEC
variable {d : ℕ}

/-- First-order semi-discrete Invariant Energy Convexification (IEC) step:
`(φ_new - φ_old) / Δt = G μ_new`,
`μ_new = -Δ φ_new + (deriv c r_old + α * L * (r_new - r_old)) * P_old`, and
`r_new - r_old = P_old * (φ_new - φ_old)`. -/
@[expose]
def IsIECStep (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : ℝ → ℝ)
    (P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
    μ_new x = -Δ φ_new x + (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x ∧
    r_new x - r_old x = P_old x * (φ_new x - φ_old x)
theorem isIECStep_def (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : ℝ → ℝ)
    (P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new =
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) := rfl
@[simp, grind =] theorem isIECStep_iff {Δt α L : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)} {c : ℝ → ℝ}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) := Iff.rfl

/-- **Schur-complement elimination of `(μ_new, r_new)` in `IsIECStep`**: when `Δt ≠ 0` and `G` is
`ℝ`-linear, `IsIECStep` is equivalent to the decoupled linear equation for `φ_new` together with the
explicit reconstructions of `r_new` and `μ_new`. -/
theorem isIECStep_iff_schurEliminated {Δt α L : ℝ} (hΔt : Δt ≠ 0)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG_add : ∀ u v x, G (fun y ↦ u y + v y) x = G u x + G v x)
    (hG_smul : ∀ (β : ℝ) u x, G (fun y ↦ β * u y) x = β * G u x) {c : ℝ → ℝ}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new ↔
      (∀ x, (φ_new x + Δt * G (fun y ↦ Δ φ_new y) x) -
          α * L * Δt * G (fun y ↦ P_old y * φ_new y * P_old y) x =
        φ_old x + Δt * G (fun y ↦ (deriv c (r_old y) - α * L * P_old y * φ_old y) * P_old y) x) ∧
      (∀ x, r_new x = r_old x + P_old x * (φ_new x - φ_old x)) ∧
      (∀ x, μ_new x = -Δ φ_new x +
        (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x) := by
  have hG_neg : ∀ u x, G (fun y ↦ -u y) x = -G u x := fun u x ↦ by
    simpa only [neg_one_mul] using hG_smul (-1) u x
  have hμ_decomp : (∀ x, r_new x - r_old x = P_old x * (φ_new x - φ_old x)) →
      (∀ x, μ_new x = -Δ φ_new x + (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x) →
      ∀ x, G μ_new x = -G (fun y ↦ Δ φ_new y) x +
        (α * L * G (fun y ↦ P_old y * φ_new y * P_old y) x +
          G (fun y ↦ (deriv c (r_old y) - α * L * P_old y * φ_old y) * P_old y) x) := by
    intro hr hμ x
    have hfun : μ_new = fun y ↦ (-Δ φ_new y) +
        ((α * L * (P_old y * φ_new y * P_old y)) +
          (deriv c (r_old y) - α * L * P_old y * φ_old y) * P_old y) := funext fun y ↦ by
      rw [hμ y, hr y]; ring
    rw [hfun, hG_add, hG_neg, hG_add, hG_smul]
  refine ⟨fun hstep ↦ ?_, fun ⟨hschur, hr, hμ⟩ x ↦ ?_⟩
  · have hr_sub : ∀ x, r_new x - r_old x = P_old x * (φ_new x - φ_old x) := fun x ↦ (hstep x).2.2
    have hμ : ∀ x, μ_new x = -Δ φ_new x +
        (deriv c (r_old x) + α * L * (r_new x - r_old x)) * P_old x := fun x ↦ (hstep x).2.1
    refine ⟨fun x ↦ ?_, fun x ↦ by linarith [hr_sub x], hμ⟩
    have h1 : φ_new x - φ_old x = Δt * G μ_new x := by rw [← (hstep x).1, mul_div_cancel₀ _ hΔt]
    rw [hμ_decomp hr_sub hμ x] at h1; linarith
  · have hr_sub : ∀ y, r_new y - r_old y = P_old y * (φ_new y - φ_old y) := fun y ↦ by
      linarith [hr y]
    refine ⟨(div_eq_iff hΔt).mpr ?_, hμ x, hr_sub x⟩
    rw [hμ_decomp hr_sub hμ x]; linarith [hschur x]

private lemma iec_step_pairing_eq
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ} (hΔt : Δt ≠ 0)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)} {c : ℝ → ℝ}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_deriv : ContinuousOn (deriv c) (r_old '' euclideanBox a b))
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hstep : IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new) :
    Δt * (∫ x in euclideanBox a b, G μ_new x * μ_new x) =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x‖ ^ 2) -
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_old x‖ ^ 2) +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) +
        ∫ x in euclideanBox a b,
          (deriv c (r_old x) * (r_new x - r_old x) + α * L * (r_new x - r_old x) ^ 2) := by
  have hpw : ∀ x, Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * (-Δ φ_new x) +
      (deriv c (r_old x) * (r_new x - r_old x) + α * L * (r_new x - r_old x) ^ 2) := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := hstep x
    have hdiff : φ_new x - φ_old x = Δt * G μ_new x := by rw [← h1, mul_div_cancel₀ _ hΔt]
    rw [show Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * μ_new x by rw [hdiff]; ring, h2]
    linear_combination (deriv c (r_old x) + α * L * (r_new x - r_old x)) * h3.symm
  have hint_lap : IntegrableOn (fun x ↦ (φ_new x - φ_old x) * (-Δ φ_new x))
      (euclideanBox a b) volume :=
    ((hφ_new.continuous.sub hφ_old.continuous).mul
      (hφ_new.laplacian (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hc_ro := hc_deriv.comp hr_old (mapsTo_image r_old (euclideanBox a b))
  have hint_quad : IntegrableOn
      (fun x ↦ deriv c (r_old x) * (r_new x - r_old x) + α * L * (r_new x - r_old x) ^ 2)
      (euclideanBox a b) volume :=
    ((hc_ro.mul (hr_new.sub hr_old)).add
      (continuousOn_const.mul ((hr_new.sub hr_old).pow 2))).integrableOn_compact
      (isCompact_euclideanBox a b)
  rw [← integral_const_mul Δt]; simp_rw [hpw]
  rw [integral_add hint_lap hint_quad,
    integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
      hab hφ_new hφ_old hφ_new_per hφ_old_per]

private lemma continuousOn_deriv_of_isLSmoothOn1D {L : ℝ} {K : Set ℝ} {c : ℝ → ℝ}
    (hc : IsLSmoothOn1D L K c) : ContinuousOn (deriv c) K := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith [hc.1]), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |deriv c y - deriv c x| ≤ L * |y - x| := hc.2.2 y hy x hx
    _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith [hc.1])
    _ = ε := mul_div_cancel₀ ε (by linarith [hc.1])

/-- **Subset-restricted discrete IEC dissipation rate bound**: if `c` satisfies
`IsLSmoothOn1D L K c` on a convex set `K ⊆ ℝ` containing the box values of `r_old` and `r_new`,
`0 < Δt`, and `1 / 2 ≤ α`, then
`iecModifiedEnergy a b c φ_new r_new - iecModifiedEnergy a b c φ_old r_old +
  (1 / 2) * ∫ ‖spatialGrad φ_new x - spatialGrad φ_old x‖² ≤ Δt * ∫ G μ_new x * μ_new x`. -/
theorem iecModifiedEnergy_sub_le_of_isIECStep_on
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {K : Set ℝ} (hK : Convex ℝ K) {c : ℝ → ℝ} (hc : IsLSmoothOn1D L K c)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hr_mem : ∀ x ∈ euclideanBox a b, r_old x ∈ K ∧ r_new x ∈ K)
    (hstep : IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new) :
    iecModifiedEnergy a b c φ_new r_new - iecModifiedEnergy a b c φ_old r_old +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) ≤
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have hc_deriv_K : ContinuousOn (deriv c) (r_old '' euclideanBox a b) :=
    (continuousOn_deriv_of_isLSmoothOn1D hc).mono <| by rintro _ ⟨x, hx, rfl⟩; exact (hr_mem x hx).1
  have hpair := iec_step_pairing_eq hab hΔt.ne' hc_deriv_K
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new hstep
  have hint_cn : IntegrableOn (fun x ↦ c (r_new x)) (euclideanBox a b) volume :=
    (hc.2.1.continuous.comp_continuousOn hr_new).integrableOn_compact (isCompact_euclideanBox a b)
  have hint_co : IntegrableOn (fun x ↦ c (r_old x)) (euclideanBox a b) volume :=
    (hc.2.1.continuous.comp_continuousOn hr_old).integrableOn_compact (isCompact_euclideanBox a b)
  have hc_ro := hc_deriv_K.comp hr_old (mapsTo_image r_old (euclideanBox a b))
  have hint_quad : IntegrableOn
      (fun x ↦ deriv c (r_old x) * (r_new x - r_old x) + α * L * (r_new x - r_old x) ^ 2)
      (euclideanBox a b) volume :=
    ((hc_ro.mul (hr_new.sub hr_old)).add
      (continuousOn_const.mul ((hr_new.sub hr_old).pow 2))).integrableOn_compact
      (isCompact_euclideanBox a b)
  have hint_le : (∫ x in euclideanBox a b, c (r_new x)) -
      (∫ x in euclideanBox a b, c (r_old x)) ≤ ∫ x in euclideanBox a b,
        (deriv c (r_old x) * (r_new x - r_old x) + α * L * (r_new x - r_old x) ^ 2) := by
    rw [← integral_sub hint_cn hint_co]
    exact setIntegral_mono_on (hint_cn.sub hint_co) hint_quad
      (isClosed_euclideanBox a b).measurableSet fun x hx ↦
        hc.sub_le_deriv_add_mul_sq hK hα (hr_mem x hx).1 (hr_mem x hx).2
  rw [hpair, iecModifiedEnergy_def, iecModifiedEnergy_def]; linarith

/-- **Subset-restricted discrete IEC modified-energy stability**: under `IsLSmoothOn1D L K c` on a
convex set `K ⊆ ℝ` containing the box values of `r_old` and `r_new`, `0 < Δt`, `1 / 2 ≤ α`, and
`IsDissipativeBoxOp a b G`,
`iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old`.
-/
theorem iecModifiedEnergy_le_of_isIECStep_on
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {K : Set ℝ} (hK : Convex ℝ K) {c : ℝ → ℝ}
    (hc : IsLSmoothOn1D L K c)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hr_mem : ∀ x ∈ euclideanBox a b, r_old x ∈ K ∧ r_new x ∈ K)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new) :
    iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old := by
  have hsub := iecModifiedEnergy_sub_le_of_isIECStep_on hab hΔt hα hK hc
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new hr_mem hstep
  have hdiss := mul_nonpos_of_nonneg_of_nonpos hΔt.le
    (hG.integral_mul_self_nonpos hμ_new hμ_new_per)
  linarith [show 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 from
    integral_nonneg fun _ ↦ sq_nonneg _]

/-- **Semi-discrete IEC modified-energy dissipation rate bound**: for `0 < Δt`, `1 / 2 ≤ α`, and
globally `L`-smooth `c` (`IsLSmooth1D L c`),
`iecModifiedEnergy a b c φ_new r_new - iecModifiedEnergy a b c φ_old r_old ≤
  Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x`. -/
theorem iecModifiedEnergy_sub_le_of_isIECStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hstep : IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new) :
    iecModifiedEnergy a b c φ_new r_new - iecModifiedEnergy a b c φ_old r_old ≤
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have hsub := iecModifiedEnergy_sub_le_of_isIECStep_on hab hΔt hα convex_univ
    (hc.isLSmoothOn1D univ) hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new
    (fun _ _ ↦ ⟨trivial, trivial⟩) hstep
  linarith [show 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 from
    integral_nonneg fun _ ↦ sq_nonneg _]

/-- **Unconditional semi-discrete IEC energy stability**: for `0 < Δt`, `1 / 2 ≤ α`,
`IsLSmooth1D L c`, and `IsDissipativeBoxOp a b G`,
`iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old`. -/
theorem iecModifiedEnergy_le_of_isIECStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIECStep Δt α L G c P_old φ_old r_old φ_new μ_new r_new) :
    iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old :=
  iecModifiedEnergy_le_of_isIECStep_on hab hΔt hα hG convex_univ (hc.isLSmoothOn1D univ)
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new (fun _ _ ↦ ⟨trivial, trivial⟩)
    hμ_new hμ_new_per hstep

private lemma concave_apply_le_add_deriv_mul {c : ℝ → ℝ} (hc_diff : Differentiable ℝ c)
    (hc_conc : ConcaveOn ℝ univ c) (x y : ℝ) : c y ≤ c x + deriv c x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hc_conc.slope_le_deriv trivial trivial hxy (hc_diff x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hsl; linarith
  · simp
  · have hsl := hc_conc.deriv_le_slope trivial trivial hyx (hc_diff x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at hsl; linarith

/-- **Concave `L = 0` IEC stability variant**: if `c` is `C¹` and concave on `ℝ`
(`ConcaveOn ℝ Set.univ c`), then `IsIECStep` with `L = 0` satisfies
`iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old`. -/
theorem iecModifiedEnergy_le_of_concave
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α : ℝ} (hΔt : 0 < Δt)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (hc_conc : ConcaveOn ℝ univ c)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIECStep Δt α 0 G c P_old φ_old r_old φ_new μ_new r_new) :
    iecModifiedEnergy a b c φ_new r_new ≤ iecModifiedEnergy a b c φ_old r_old := by
  have hc_deriv_cont : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hpair := iec_step_pairing_eq hab hΔt.ne' hc_deriv_cont.continuousOn
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new hstep
  have hint_cn : IntegrableOn (fun x ↦ c (r_new x)) (euclideanBox a b) volume :=
    (hc.continuous.comp_continuousOn hr_new).integrableOn_compact (isCompact_euclideanBox a b)
  have hint_co : IntegrableOn (fun x ↦ c (r_old x)) (euclideanBox a b) volume :=
    (hc.continuous.comp_continuousOn hr_old).integrableOn_compact (isCompact_euclideanBox a b)
  have hint_lin : IntegrableOn
      (fun x ↦ deriv c (r_old x) * (r_new x - r_old x) + α * 0 * (r_new x - r_old x) ^ 2)
      (euclideanBox a b) volume :=
    (((hc_deriv_cont.comp_continuousOn hr_old).mul (hr_new.sub hr_old)).add
      (continuousOn_const.mul ((hr_new.sub hr_old).pow 2))).integrableOn_compact
      (isCompact_euclideanBox a b)
  have hint_le : (∫ x in euclideanBox a b, c (r_new x)) -
      (∫ x in euclideanBox a b, c (r_old x)) ≤ ∫ x in euclideanBox a b,
        (deriv c (r_old x) * (r_new x - r_old x) + α * 0 * (r_new x - r_old x) ^ 2) := by
    rw [← integral_sub hint_cn hint_co]
    exact setIntegral_mono_on (hint_cn.sub hint_co) hint_lin
      (isClosed_euclideanBox a b).measurableSet fun x _ ↦ by
        linarith [concave_apply_le_add_deriv_mul (hc.differentiable one_ne_zero) hc_conc
          (r_old x) (r_new x)]
  have hdiss := mul_nonpos_of_nonneg_of_nonpos hΔt.le
    (hG.integral_mul_self_nonpos hμ_new hμ_new_per)
  rw [hpair] at hdiss; rw [iecModifiedEnergy_def, iecModifiedEnergy_def]
  linarith [show 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 from
    integral_nonneg fun _ ↦ sq_nonneg _]

/-- An `N`-step semi-discrete IEC trajectory `(φ n, μ n, r n)` on `euclideanBox a b`. -/
@[expose]
def IsIECTrajectory (a b : EuclideanSpace ℝ (Fin d)) (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) : Prop :=
  (∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n) ∧
    ContinuousOn (r n) (euclideanBox a b)) ∧
  ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)) ∧
    IsIECStep Δt α L G c (P n) (φ n) (r n) (φ (n + 1)) (μ (n + 1)) (r (n + 1))
theorem isIECTrajectory_def (a b : EuclideanSpace ℝ (Fin d)) (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) :
    IsIECTrajectory a b Δt α L G c P φ μ r N =
      ((∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n) ∧
          ContinuousOn (r n) (euclideanBox a b)) ∧
        ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)) ∧
          IsIECStep Δt α L G c (P n) (φ n) (r n) (φ (n + 1)) (μ (n + 1)) (r (n + 1))) := rfl
@[simp, grind =] theorem isIECTrajectory_iff {a b : EuclideanSpace ℝ (Fin d)} {Δt α L : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} :
    IsIECTrajectory a b Δt α L G c P φ μ r N ↔
      (∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n) ∧
        ContinuousOn (r n) (euclideanBox a b)) ∧
      ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)) ∧
        IsIECStep Δt α L G c (P n) (φ n) (r n) (φ (n + 1)) (μ (n + 1)) (r (n + 1)) := Iff.rfl

/-- **Unconditional telescoping cumulative dissipation bound** along an `N`-step IEC trajectory:
`0 ≤ -∑_{n < N} (∫ G (μ (n + 1)) * μ (n + 1)) * Δt ≤ -E^N + E^0`. -/
theorem iec_cumulative_dissipation_le_sub
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L G c P φ μ r N) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        -iecModifiedEnergy a b c (φ N) (r N) + iecModifiedEnergy a b c (φ 0) (r 0) := by
  constructor
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun n hn ↦ ?_
    obtain ⟨hμ_cd, hμ_per, _⟩ := htraj.2 n (Finset.mem_range.mp hn)
    exact neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (hG.integral_mul_self_nonpos hμ_cd hμ_per) hΔt.le)
  · have hstep_le : ∀ n ∈ Finset.range N,
        -((∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt) ≤
          iecModifiedEnergy a b c (φ n) (r n) -
            iecModifiedEnergy a b c (φ (n + 1)) (r (n + 1)) := by
      intro n hn; rw [Finset.mem_range] at hn
      obtain ⟨hφn, hφn_per, hrn⟩ := htraj.1 n hn.le
      obtain ⟨hφn1, hφn1_per, hrn1⟩ := htraj.1 (n + 1) hn
      linarith [iecModifiedEnergy_sub_le_of_isIECStep hab hΔt hα hc
        hφn hφn1 hφn_per hφn1_per hrn hrn1 (htraj.2 n hn).2.2]
    rw [← Finset.sum_neg_distrib]
    have hsum := Finset.sum_le_sum hstep_le
    rw [Finset.sum_range_sub' (fun k ↦ iecModifiedEnergy a b c (φ k) (r k)) N] at hsum; linarith

/-- Specialization of `iec_cumulative_dissipation_le_sub` to `G = hMinusOneFlowOp` (`𝒢 = Δ`). -/
theorem iec_cumulative_dissipation_hMinusOneFlowOp_le_sub
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L hMinusOneFlowOp c P φ μ r N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ≤
        -iecModifiedEnergy a b c (φ N) (r N) + iecModifiedEnergy a b c (φ 0) (r 0) := by
  obtain ⟨hnn, hle⟩ := iec_cumulative_dissipation_le_sub hab hΔt hα
    (isDissipativeBoxOp_hMinusOneFlowOp a b) hc htraj
  have heq : -∑ n ∈ Finset.range N,
      (∫ x in euclideanBox a b, hMinusOneFlowOp (μ (n + 1)) x * μ (n + 1) x) * Δt =
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hμ_cd, hμ_per, _⟩ := htraj.2 n (Finset.mem_range.mp hn)
    rw [integral_hMinusOneFlowOp_mul_self hμ_cd hμ_per]; ring
  rw [heq] at hnn hle; exact ⟨hnn, hle⟩

/-- Specialization of `iec_cumulative_dissipation_le_sub` to `G = l2FlowOp` (`𝒢 = -I`). -/
theorem iec_cumulative_dissipation_l2FlowOp_le_sub
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L l2FlowOp c P φ μ r N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ≤
        -iecModifiedEnergy a b c (φ N) (r N) + iecModifiedEnergy a b c (φ 0) (r 0) := by
  obtain ⟨hnn, hle⟩ := iec_cumulative_dissipation_le_sub hab hΔt hα
    (isDissipativeBoxOp_l2FlowOp a b) hc htraj
  have heq : -∑ n ∈ Finset.range N,
      (∫ x in euclideanBox a b, l2FlowOp (μ (n + 1)) x * μ (n + 1) x) * Δt =
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_l2FlowOp_mul_self]; ring
  rw [heq] at hnn hle; exact ⟨hnn, hle⟩

/-- **Cumulative chemical-potential dissipation bounded by `E⁰` under `∀ s, 0 ≤ c s`**:
`0 ≤ -∑_{n < N} (∫ G (μ (n + 1)) * μ (n + 1)) * Δt ≤ -E^N + E^0 ≤ E^0`. -/
theorem iec_cumulative_dissipation_le_init_of_nonneg
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : IsLSmooth1D L c) (hc_nn : ∀ s, 0 ≤ c s)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L G c P φ μ r N) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        -iecModifiedEnergy a b c (φ N) (r N) + iecModifiedEnergy a b c (φ 0) (r 0) ∧
      -iecModifiedEnergy a b c (φ N) (r N) + iecModifiedEnergy a b c (φ 0) (r 0) ≤
        iecModifiedEnergy a b c (φ 0) (r 0) := by
  obtain ⟨hnn, hle⟩ := iec_cumulative_dissipation_le_sub hab hΔt hα hG hc htraj
  exact ⟨hnn, hle, by linarith [iecModifiedEnergy_nonneg_of_nonneg a b hc_nn (φ N) (r N)]⟩

/-- `H⁻¹` (`G = hMinusOneFlowOp`) cumulative gradient bound `≤ E⁰` under `∀ s, 0 ≤ c s`. -/
theorem iec_cumulative_dissipation_hMinusOneFlowOp_le_init_of_nonneg
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c) (hc_nn : ∀ s, 0 ≤ c s)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L hMinusOneFlowOp c P φ μ r N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) * Δt ≤
        iecModifiedEnergy a b c (φ 0) (r 0) := by
  obtain ⟨hnn, hle⟩ := iec_cumulative_dissipation_hMinusOneFlowOp_le_sub hab hΔt hα hc htraj
  exact ⟨hnn, hle.trans (by linarith [iecModifiedEnergy_nonneg_of_nonneg a b hc_nn (φ N) (r N)])⟩

/-- `L²` (`G = l2FlowOp`) cumulative norm bound `≤ E⁰` under `∀ s, 0 ≤ c s`. -/
theorem iec_cumulative_dissipation_l2FlowOp_le_init_of_nonneg
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c) (hc_nn : ∀ s, 0 ≤ c s)
    {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α L l2FlowOp c P φ μ r N) :
    0 ≤ ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ∧
      ∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) * Δt ≤
        iecModifiedEnergy a b c (φ 0) (r 0) := by
  obtain ⟨hnn, hle⟩ := iec_cumulative_dissipation_l2FlowOp_le_sub hab hΔt hα hc htraj
  exact ⟨hnn, hle.trans (by linarith [iecModifiedEnergy_nonneg_of_nonneg a b hc_nn (φ N) (r N)])⟩

end SemiDiscreteIEC

/-! ### 3. Quadratic IEQ Recovery, Softplus IEC Calculus, and Local `L`-Smoothness -/

section ExamplesAndSoftplus
variable {d : ℕ}

/-- **Exact recovery of `IsIEQStepWithWeight` from `IsIECStep`**: choosing `c(r) = r²`, `α = 1`,
and `L = 2` makes `IsIECStep` identical to `IsIEQStepWithWeight`. -/
theorem isIECStep_sq_one_two_iff_isIEQStepWithWeight {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIECStep Δt 1 2 G (fun r : ℝ ↦ r ^ 2) P_old φ_old r_old φ_new μ_new r_new ↔
      IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new := by
  have hd : ∀ s : ℝ, deriv (fun r : ℝ ↦ r ^ 2) s = 2 * s := fun s ↦ by
    simpa only [Nat.cast_ofNat, pow_one, Nat.reduceSub] using (hasDerivAt_pow 2 s).deriv
  rw [isIECStep_iff, isIEQStepWithWeight_iff]
  refine forall_congr' fun x ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [hd (r_old x)]; constructor <;> intro h <;> linarith

/-- Exact `HasDerivAt` for `deriv Real.softplus`:
`HasDerivAt (deriv Real.softplus) (exp r / (1 + exp r) ^ 2) r`. -/
theorem hasDerivAt_deriv_softplus (r : ℝ) :
    HasDerivAt (deriv Real.softplus) (Real.exp r / (1 + Real.exp r) ^ 2) r := by
  have h := Real.hasDerivAt_deriv_rescaledSoftplus (τ := 1) one_ne_zero r
  rwa [show Real.rescaledSoftplus 1 = Real.softplus from funext Real.rescaledSoftplus_one,
    one_mul, one_mul] at h

/-- Closed-form second derivative `deriv (deriv Real.softplus) r = exp r / (1 + exp r) ^ 2`. -/
@[simp, grind =] theorem deriv_deriv_softplus (r : ℝ) :
    deriv (deriv Real.softplus) r = Real.exp r / (1 + Real.exp r) ^ 2 :=
  (hasDerivAt_deriv_softplus r).deriv

/-- Strict positivity of the second derivative of `Real.softplus` everywhere on `ℝ`. -/
theorem deriv_deriv_softplus_pos (r : ℝ) : 0 < deriv (deriv Real.softplus) r := by
  rw [deriv_deriv_softplus]; positivity

/-- Sharp uniform upper bound `deriv (deriv Real.softplus) r ≤ 1 / 4` for all `r : ℝ`. -/
theorem deriv_deriv_softplus_le_quarter (r : ℝ) : deriv (deriv Real.softplus) r ≤ 1 / 4 := by
  rw [deriv_deriv_softplus, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (1 - Real.exp r)]

/-- `Real.softplus` is `C^n` smooth on `ℝ` for every smoothness order `n`. -/
theorem contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n Real.softplus :=
  (show Real.rescaledSoftplus 1 = Real.softplus from funext Real.rescaledSoftplus_one) ▸
    Real.contDiff_rescaledSoftplus 1

/-- `Real.softplus` is globally `(1 / 4)`-smooth on `ℝ` (`IsLSmooth1D (1 / 4) Real.softplus`). -/
theorem isLSmooth1D_softplus : IsLSmooth1D (1 / 4) Real.softplus := by
  refine ⟨by norm_num, Real.differentiable_softplus, fun x y ↦ ?_⟩
  have h := Real.abs_deriv_rescaledSoftplus_sub_le (τ := 1) zero_lt_one x y
  rwa [show Real.rescaledSoftplus 1 = Real.softplus from funext Real.rescaledSoftplus_one] at h

/-- `Real.softplus` satisfies all global IEC convexifier assumptions with `L = 1 / 4`. -/
theorem isIECConvexifier_softplus : IsIECConvexifier (1 / 4) Real.softplus := by
  rw [isIECConvexifier_iff]
  exact ⟨by norm_num, Real.convexOn_softplus, Real.strictMono_softplus,
    Real.range_softplus.symm.subset, isLSmooth1D_softplus⟩

/-- Softplus IEC auxiliary variable `softplusAux F A₁ φ = log (exp (F φ + A₁) - 1)`. -/
@[expose]
def softplusAux (F : ℝ → ℝ) (A₁ φ : ℝ) : ℝ := Real.log (Real.exp (F φ + A₁) - 1)
theorem softplusAux_def (F : ℝ → ℝ) (A₁ : ℝ) :
    softplusAux F A₁ = fun φ ↦ Real.log (Real.exp (F φ + A₁) - 1) := rfl
@[simp, grind =] theorem softplusAux_apply (F : ℝ → ℝ) (A₁ φ : ℝ) :
    softplusAux F A₁ φ = Real.log (Real.exp (F φ + A₁) - 1) := rfl

/-- Softplus IEC chain-rule weight
`softplusWeight F f A₁ φ = (exp (F φ + A₁) / (exp (F φ + A₁) - 1)) * f φ`. -/
@[expose]
def softplusWeight (F f : ℝ → ℝ) (A₁ φ : ℝ) : ℝ :=
  (Real.exp (F φ + A₁) / (Real.exp (F φ + A₁) - 1)) * f φ
theorem softplusWeight_def (F f : ℝ → ℝ) (A₁ : ℝ) :
    softplusWeight F f A₁ = fun φ ↦ (Real.exp (F φ + A₁) / (Real.exp (F φ + A₁) - 1)) * f φ := rfl
@[simp, grind =] theorem softplusWeight_apply (F f : ℝ → ℝ) (A₁ φ : ℝ) :
    softplusWeight F f A₁ φ = (Real.exp (F φ + A₁) / (Real.exp (F φ + A₁) - 1)) * f φ := rfl

/-- Exact energy-density inversion `Real.softplus (softplusAux F A₁ φ) = F φ + A₁` whenever
`0 < F φ + A₁`. -/
theorem softplus_softplusAux {F : ℝ → ℝ} {A₁ φ : ℝ} (hpos : 0 < F φ + A₁) :
    Real.softplus (softplusAux F A₁ φ) = F φ + A₁ := by
  have hgt : 1 < Real.exp (F φ + A₁) := Real.one_lt_exp_iff.mpr hpos
  rw [softplusAux_apply, Real.softplus_def, Real.exp_log (by linarith), add_sub_cancel,
    Real.log_exp]

/-- Exact chain-rule factorization
`deriv Real.softplus (softplusAux F A₁ φ) * softplusWeight F f A₁ φ = f φ` when `0 < F φ + A₁`. -/
theorem deriv_softplus_mul_softplusWeight {F f : ℝ → ℝ} {A₁ φ : ℝ} (hpos : 0 < F φ + A₁) :
    deriv Real.softplus (softplusAux F A₁ φ) * softplusWeight F f A₁ φ = f φ := by
  have hgt : 1 < Real.exp (F φ + A₁) := Real.one_lt_exp_iff.mpr hpos
  rw [Real.deriv_softplus, softplusAux_apply, softplusWeight_apply, Real.exp_log (by linarith),
    add_sub_cancel]
  field_simp [(by linarith : Real.exp (F φ + A₁) - 1 ≠ 0), (Real.exp_pos _).ne']

/-- Exact derivative `HasDerivAt (softplusAux F A₁) (softplusWeight F f A₁ φ) φ` when
`HasDerivAt F (f φ) φ` and `0 < F φ + A₁`. -/
theorem hasDerivAt_softplusAux {F f : ℝ → ℝ} {A₁ φ : ℝ} (hF : HasDerivAt F (f φ) φ)
    (hpos : 0 < F φ + A₁) : HasDerivAt (softplusAux F A₁) (softplusWeight F f A₁ φ) φ := by
  have hgt : 1 < Real.exp (F φ + A₁) := Real.one_lt_exp_iff.mpr hpos
  have hexp : HasDerivAt (fun s ↦ Real.exp (F s + A₁) - 1) (Real.exp (F φ + A₁) * f φ) φ := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_exp (F φ + A₁)).comp φ (hF.add_const A₁)).sub_const 1
  simpa only [softplusAux_def, softplusWeight_apply, div_mul_eq_mul_div] using
    hexp.log (by linarith)

/-- **Unconditional `≤ E⁰` cumulative dissipation bound for Softplus IEC**: every `N`-step Softplus
IEC trajectory (`L = 1 / 4`, `0 < Δt`, `1 / 2 ≤ α`) satisfies
`0 ≤ -∑_{n < N} (∫ G (μ (n + 1)) * μ (n + 1)) * Δt ≤ E⁰`. -/
theorem softplus_iec_cumulative_dissipation_le_init
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {P φ μ r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}
    (htraj : IsIECTrajectory a b Δt α (1 / 4) G Real.softplus P φ μ r N) :
    0 ≤ -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ∧
      -∑ n ∈ Finset.range N, (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) * Δt ≤
        iecModifiedEnergy a b Real.softplus (φ 0) (r 0) := by
  obtain ⟨hnn, h1, h2⟩ := iec_cumulative_dissipation_le_init_of_nonneg hab hΔt hα hG
    isLSmooth1D_softplus Real.softplus_nonneg htraj
  exact ⟨hnn, h1.trans h2⟩

/-- **Local `L`-smoothness of `Real.exp` on `[a, b]`**: `Real.exp` satisfies
`IsLSmoothOn1D (Real.exp b) (Set.Icc a b) Real.exp` for all `a, b : ℝ`. -/
theorem isLSmoothOn1D_exp_Icc (a b : ℝ) : IsLSmoothOn1D (Real.exp b) (Icc a b) Real.exp := by
  refine ⟨(Real.exp_pos b).le, Real.differentiable_exp, fun x hx y hy ↦ ?_⟩; rw [Real.deriv_exp]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Icc a b)
    (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz ↦ by rw [Real.norm_of_nonneg (Real.exp_pos z).le]; exact Real.exp_le_exp.mpr hz.2)
    (convex_Icc a b) hy hx

/-- **Local `L`-smoothness of `r ↦ r ^ k` (`k ≥ 3`) on `[-B, B]`**: for `3 ≤ k` and `0 ≤ B`,
`fun r : ℝ ↦ r ^ k` satisfies `IsLSmoothOn1D (k * (k - 1) * B ^ (k - 2)) (Set.Icc (-B) B)`. -/
theorem isLSmoothOn1D_pow_Icc {k : ℕ} (hk : 3 ≤ k) {B : ℝ} (hB : 0 ≤ B) :
    IsLSmoothOn1D ((k : ℝ) * (k - 1 : ℝ) * B ^ (k - 2)) (Icc (-B) B) (fun r : ℝ ↦ r ^ k) := by
  have hk1 : 1 ≤ k := by omega
  have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hd2 : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1))
      ((k : ℝ) * ((k - 1 : ℝ) * r ^ (k - 2))) r := fun r ↦ by
    have hp := (hasDerivAt_pow (k - 1) r).const_mul (k : ℝ)
    rwa [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk1, Nat.cast_one],
      show k - 1 - 1 = k - 2 by omega] at hp
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (pow_nonneg hB _),
    differentiable_pow k, fun x hx y hy ↦ ?_⟩
  rw [show deriv (fun r : ℝ ↦ r ^ k) = fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1) from
    funext fun s ↦ (hasDerivAt_pow k s).deriv]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1))
    (f' := fun s : ℝ ↦ (k : ℝ) * ((k - 1 : ℝ) * s ^ (k - 2))) (s := Icc (-B) B)
    (fun z _ ↦ (hd2 z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) (k - 2))
        (mul_nonneg (Nat.cast_nonneg k) (by linarith)))
    (convex_Icc (-B) B) hy hx

end ExamplesAndSoftplus

/-! ### 4. Sharpness Counterexamples for Cumulative Chemical-Potential Bounds -/

section Counterexamples

private lemma setIntegral_pos_of_pos_at_interior {d : ℕ} {a b p : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hp_int : p ∈ interior (euclideanBox a b)) (hgp : 0 < g p) :
    0 < ∫ x in euclideanBox a b, g x := by
  have hg_int : IntegrableOn g (euclideanBox a b) volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgp)) (isOpen_interior.mem_nhds hp_int)
  exact (measure_ball_pos volume p hr).trans_le <|
    measure_mono fun y hy ↦ ⟨(hball hy).1.ne', interior_subset (hball hy).2⟩

private lemma partialDeriv_zero_sinCosMode2D' (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 sinCosMode2D x = Real.cos (x 0) * Real.cos (x 1) := by
  let L0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let L1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hd0 := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (x 0)) L0.hasFDerivAt
  have hd1 := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (x 1)) L1.hasFDerivAt
  rw [show sinCosMode2D = fun y ↦ (Real.sin ∘ L0) y * (Real.cos ∘ L1) y from rfl,
    partialDeriv_fun_mul 0 hd0.differentiableAt hd1.differentiableAt,
    partialDeriv_apply, hd0.fderiv, partialDeriv_apply, hd1.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have h00 : L0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1; rw [PiLp.single_apply]; simp
  have h10 : L1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [PiLp.single_apply]; simp [hne]
  rw [h00, h10]; dsimp only [Function.comp_def, L0, L1]; simp

/-- **Counterexample 1a (unshifted `n = 0` summand exceeds `E⁰`)**: on `[0, 2π]²` with
`c = Real.softplus` (`0 < c`), `F = doubleWellPotential`, `f = doubleWellDeriv`, `A₁ = 1`, smooth
`2π`-periodic initial phase field `φ₀ = sinCosMode2D`, and initial chemical potential
`μ₀ = unitChemicalPotential doubleWellDeriv φ₀`, there exists `Δt > 0` such that even the single
`n = 0` dissipation term exceeds `E⁰` simultaneously for both `l2FlowOp` (`𝒢 = -I`) and
`hMinusOneFlowOp` (`𝒢 = Δ`). -/
theorem iec_cor24_unshifted_index_counterexample :
    let φ₀ := sinCosMode2D
    let r₀ := fun x ↦ softplusAux doubleWellPotential 1 (φ₀ x)
    let μ₀ := unitChemicalPotential doubleWellDeriv φ₀
    let E₀ := iecModifiedEnergy 0 (twoPiVec 2) Real.softplus φ₀ r₀
    ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧ IsBoxPeriodic 0 (twoPiVec 2) φ₀ ∧
    ContDiff ℝ (⊤ : ℕ∞) μ₀ ∧ IsBoxPeriodic 0 (twoPiVec 2) μ₀ ∧
    (∀ x, Real.softplus (r₀ x) = doubleWellPotential (φ₀ x) + 1) ∧
    ∃ Δt > 0,
      -(∫ x in euclideanBox 0 (twoPiVec 2), l2FlowOp μ₀ x * μ₀ x) * Δt > E₀ ∧
      -(∫ x in euclideanBox 0 (twoPiVec 2), hMinusOneFlowOp μ₀ x * μ₀ x) * Δt > E₀ := by
  dsimp only
  let r₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ softplusAux doubleWellPotential 1 (sinCosMode2D x)
  let μ₀ := unitChemicalPotential doubleWellDeriv sinCosMode2D
  let E₀ := iecModifiedEnergy 0 (twoPiVec 2) Real.softplus sinCosMode2D r₀
  have hμ₀_eq : ∀ x, μ₀ x = sinCosMode2D x + (sinCosMode2D x) ^ 3 := fun x ↦ by
    change unitChemicalPotential doubleWellDeriv sinCosMode2D x = _
    rw [unitChemicalPotential_apply, laplacian_sinCosMode2D, doubleWellDeriv_apply]; ring
  have hμ₀_cd : ContDiff ℝ (⊤ : ℕ∞) μ₀ := by
    rw [funext hμ₀_eq]; exact contDiff_sinCosMode2D.add (contDiff_sinCosMode2D.pow 3)
  have hμ₀_per : IsBoxPeriodic 0 (twoPiVec 2) μ₀ :=
    (isBoxPeriodic_sinCosMode2D.laplacian.neg).add (isBoxPeriodic_sinCosMode2D.comp doubleWellDeriv)
  have hr₀_eq : ∀ x, Real.softplus (r₀ x) = doubleWellPotential (sinCosMode2D x) + 1 := fun x ↦
    softplus_softplusAux (by linarith [doubleWellPotential_nonneg (sinCosMode2D x)])
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, Real.pi]
  have hp₁_int : p₁ ∈ interior (euclideanBox 0 (twoPiVec 2)) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq]; intro i; fin_cases i
    · exact ⟨by dsimp [p₁]; positivity, by dsimp [p₁]; linarith [Real.pi_pos]⟩
    · exact ⟨by dsimp [p₁]; exact Real.pi_pos, by dsimp [p₁]; linarith [Real.pi_pos]⟩
  have hμp₁ : μ₀ p₁ = -2 := by
    have hφp₁ : sinCosMode2D p₁ = -1 := by
      rw [sinCosMode2D_apply]; change Real.sin (Real.pi / 2) * Real.cos Real.pi = -1; simp
    rw [hμ₀_eq, hφp₁]; norm_num
  have hl2_pos : 0 < ∫ x in euclideanBox 0 (twoPiVec 2), (μ₀ x) ^ 2 :=
    setIntegral_pos_of_pos_at_interior (hμ₀_cd.continuous.pow 2) (fun _ ↦ sq_nonneg _) hp₁_int
      (by rw [hμp₁]; norm_num)
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, Real.pi]
  have hp₂_int : p₂ ∈ interior (euclideanBox 0 (twoPiVec 2)) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq]; intro i; fin_cases i <;>
      exact ⟨by dsimp [p₂]; exact Real.pi_pos, by dsimp [p₂]; linarith [Real.pi_pos]⟩
  have hgrad_μ₀_cont : Continuous (spatialGrad μ₀) := by
    rw [show spatialGrad μ₀ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap) ∘
          fderiv ℝ μ₀ from funext (spatialGrad_eq_gradient μ₀)]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.continuous).comp
        ((hμ₀_cd.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuous
  have hgrad_p₂ : spatialGrad μ₀ p₂ 0 = 1 := by
    have hφp₂ : sinCosMode2D p₂ = 0 := by
      rw [sinCosMode2D_apply]; change Real.sin Real.pi * Real.cos Real.pi = 0; simp
    have hd_cubic := (hasDerivAt_id (sinCosMode2D p₂)).add (hasDerivAt_pow 3 (sinCosMode2D p₂))
    have hcomp : HasFDerivAt μ₀
        ((1 + 3 * (sinCosMode2D p₂) ^ 2) • fderiv ℝ sinCosMode2D p₂) p₂ := by
      rw [show μ₀ = (fun s : ℝ ↦ s + s ^ 3) ∘ sinCosMode2D from funext hμ₀_eq]
      exact HasDerivAt.comp_hasFDerivAt p₂ hd_cubic
        ((contDiff_sinCosMode2D.of_le (m := 1) (by simp)).differentiable one_ne_zero p₂).hasFDerivAt
    rw [spatialGrad_apply, partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul,
      ← partialDeriv_apply, partialDeriv_zero_sinCosMode2D', hφp₂]
    change (1 + 3 * (0 : ℝ) ^ 2) * (Real.cos Real.pi * Real.cos Real.pi) = 1; simp
  have hh1_pos : 0 < ∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad μ₀ x‖ ^ 2 :=
    setIntegral_pos_of_pos_at_interior (hgrad_μ₀_cont.norm.pow 2) (fun _ ↦ sq_nonneg _) hp₂_int <|
      sq_pos_of_pos <| norm_pos_iff.mpr fun hzero ↦ by
        have h0 : spatialGrad μ₀ p₂ 0 = 0 := by rw [hzero]; rfl
        linarith
  set I_l2 : ℝ := ∫ x in euclideanBox 0 (twoPiVec 2), (μ₀ x) ^ 2
  set I_h1 : ℝ := ∫ x in euclideanBox 0 (twoPiVec 2), ‖spatialGrad μ₀ x‖ ^ 2
  let m : ℝ := min I_l2 I_h1
  have hm_pos : 0 < m := lt_min hl2_pos hh1_pos
  have hE₀_nn : 0 ≤ E₀ := iecModifiedEnergy_nonneg_of_nonneg 0 (twoPiVec 2)
    Real.softplus_nonneg sinCosMode2D r₀
  have hΔt_pos : 0 < (E₀ + 1) / m := div_pos (by linarith) hm_pos
  refine ⟨contDiff_sinCosMode2D, isBoxPeriodic_sinCosMode2D, hμ₀_cd, hμ₀_per, hr₀_eq,
    (E₀ + 1) / m, hΔt_pos, ?_, ?_⟩
  · rw [integral_l2FlowOp_mul_self, neg_neg]
    have hmul := mul_le_mul_of_nonneg_right (min_le_left I_l2 I_h1) hΔt_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul; linarith
  · rw [integral_hMinusOneFlowOp_mul_self (hμ₀_cd.of_le (by simp)) hμ₀_per, neg_neg]
    have hmul := mul_le_mul_of_nonneg_right (min_le_right I_l2 I_h1) hΔt_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul; linarith

/-- Smooth strictly convex `(1 / 4)`-smooth signed convexifier
`signedSoftplus r = r + Real.softplus r` whose range is all of `ℝ`. -/
@[expose]
def signedSoftplus (r : ℝ) : ℝ := r + Real.softplus r
theorem signedSoftplus_def (r : ℝ) : signedSoftplus r = r + Real.softplus r := rfl
@[simp, grind =] theorem signedSoftplus_apply (r : ℝ) :
    signedSoftplus r = r + Real.softplus r := rfl

/-- Exact `HasDerivAt` for `signedSoftplus`: `deriv signedSoftplus r = 1 + exp r / (1 + exp r)`. -/
theorem hasDerivAt_signedSoftplus (r : ℝ) :
    HasDerivAt signedSoftplus (1 + Real.exp r / (1 + Real.exp r)) r :=
  (hasDerivAt_id r).add (Real.hasDerivAt_softplus r)
@[simp, grind =] theorem deriv_signedSoftplus (r : ℝ) :
    deriv signedSoftplus r = 1 + Real.exp r / (1 + Real.exp r) :=
  (hasDerivAt_signedSoftplus r).deriv

/-- Strict lower bound `1 < deriv signedSoftplus r` everywhere on `ℝ`. -/
theorem one_lt_deriv_signedSoftplus (r : ℝ) : 1 < deriv signedSoftplus r := by
  rw [deriv_signedSoftplus]
  linarith [div_pos (Real.exp_pos r) (by positivity : 0 < 1 + Real.exp r)]

/-- `signedSoftplus` is `C^n` smooth on `ℝ` for every smoothness order `n`. -/
theorem contDiff_signedSoftplus {n : WithTop ℕ∞} : ContDiff ℝ n signedSoftplus := by
  rw [show signedSoftplus = fun r ↦ r + Real.softplus r from funext signedSoftplus_def]
  exact contDiff_id.add contDiff_softplus

/-- `signedSoftplus` is strictly increasing on `ℝ`. -/
theorem strictMono_signedSoftplus : StrictMono signedSoftplus :=
  strictMono_id.add Real.strictMono_softplus

/-- `signedSoftplus` is strictly convex on `ℝ`. -/
theorem strictConvexOn_signedSoftplus : StrictConvexOn ℝ univ signedSoftplus := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    (contDiff_signedSoftplus (n := 1)).continuous fun a b hab ↦ ?_
  rw [deriv_signedSoftplus, deriv_signedSoftplus]
  have hdiv : Real.exp a / (1 + Real.exp a) < Real.exp b / (1 + Real.exp b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.exp_lt_exp.mpr hab]
  linarith

/-- The range of `signedSoftplus` is all of `ℝ` (`Set.range signedSoftplus = Set.univ`). -/
@[simp] theorem range_signedSoftplus : range signedSoftplus = univ := by
  ext y; simp only [mem_univ, iff_true, mem_range]
  let a := y - Real.softplus y - 1
  have ha : signedSoftplus a ≤ y := by
    rw [signedSoftplus_apply]
    linarith [Real.strictMono_softplus (show a < y by linarith [Real.softplus_pos y])]
  have hb : y ≤ signedSoftplus y := by rw [signedSoftplus_apply]; linarith [Real.softplus_pos y]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith [Real.softplus_pos y] : a ≤ y)
    (contDiff_signedSoftplus (n := 1)).continuous.continuousOn ⟨ha, hb⟩
  exact ⟨r, hr⟩

/-- `signedSoftplus` is globally `(1 / 4)`-smooth on `ℝ` (`IsLSmooth1D (1 / 4) signedSoftplus`). -/
theorem isLSmooth1D_signedSoftplus : IsLSmooth1D (1 / 4) signedSoftplus := by
  refine ⟨by norm_num, fun r ↦ (hasDerivAt_signedSoftplus r).differentiableAt, fun x y ↦ ?_⟩
  rw [deriv_signedSoftplus, deriv_signedSoftplus,
    show (1 + Real.exp x / (1 + Real.exp x)) - (1 + Real.exp y / (1 + Real.exp y)) =
      deriv Real.softplus x - deriv Real.softplus y by simp [Real.deriv_softplus]]
  exact isLSmooth1D_softplus.abs_deriv_sub_le x y

/-- `signedSoftplus` satisfies **every** Section 2.1 standing assumption (`IsIECConvexifier`). -/
theorem isIECConvexifier_signedSoftplus : IsIECConvexifier (1 / 4) signedSoftplus := by
  rw [isIECConvexifier_iff]
  refine ⟨by norm_num, strictConvexOn_signedSoftplus.convexOn, strictMono_signedSoftplus, ?_,
    isLSmooth1D_signedSoftplus⟩
  rw [range_signedSoftplus]; exact subset_univ _

private lemma iecModifiedEnergy_const {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (c : ℝ → ℝ)
    (φ₀ r₀ : ℝ) : iecModifiedEnergy a b c (fun _ ↦ φ₀) (fun _ ↦ r₀) =
      volume.real (euclideanBox a b) * c r₀ := by
  have hgrad : spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ φ₀) = 0 := by
    ext x i; rw [spatialGrad_apply, partialDeriv_const, Pi.zero_apply, PiLp.zero_apply]
  rw [iecModifiedEnergy_def, hgrad]; simp [smul_eq_mul]

/-- **Counterexample 1b (signed convexifier violates the `≤ E⁰` bound)**: `signedSoftplus`
satisfies `IsIECConvexifier (1 / 4) signedSoftplus`, yet on `[0, 2π]²` with
`F = doubleWellPotential`, `f = doubleWellDeriv`, positive shift `A₁ > 0`, `G = l2FlowOp`,
`α = 1 / 2`, and `L = 1 / 4`, there exist exact constant `C^∞` `2π`-periodic initial data
`(φ₀, r₀, P₀)` satisfying `signedSoftplus (r₀ x) = F (φ₀ x) + A₁ > 0` and
`deriv signedSoftplus (r₀ x) * P₀ x = f (φ₀ x)`, together with a 1-step `IsIECTrajectory`
(`N = 1`, `Δt > 0`) such that `E¹ < 0`, `-E¹ + E⁰ > E⁰`, and `(∫ (μ₁ x)²) * Δt > E⁰`. -/
theorem iec_cor24_signed_convexifier_counterexample :
    IsIECConvexifier (1 / 4) signedSoftplus ∧
    ∃ (A₁ Δt : ℝ) (P φ μ r : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < A₁ ∧ 0 < Δt ∧ (∀ x, 0 < doubleWellPotential (φ 0 x) + A₁) ∧
      (∀ x, signedSoftplus (r 0 x) = doubleWellPotential (φ 0 x) + A₁) ∧
      (∀ x, deriv signedSoftplus (r 0 x) * P 0 x = doubleWellDeriv (φ 0 x)) ∧
      IsIECTrajectory 0 (twoPiVec 2) Δt (1 / 2) (1 / 4) l2FlowOp signedSoftplus P φ μ r 1 ∧
      iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ 1) (r 1) < 0 ∧
      -iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ 1) (r 1) +
        iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ 0) (r 0) >
          iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ 0) (r 0) ∧
      (∫ x in euclideanBox 0 (twoPiVec 2), (μ 1 x) ^ 2) * Δt >
        iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ 0) (r 0) := by
  refine ⟨isIECConvexifier_signedSoftplus, ?_⟩
  have hlog2_lt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa only [Real.log_exp] using Real.log_lt_log two_pos h2
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _)
      (by nlinarith [Real.exp_pos (1 / 2 : ℝ)] : Real.exp (1 / 2) < 2)
  let A₁ : ℝ := Real.log 2 - 9 / 64
  let Δt : ℝ := 128
  let P_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -1 / 4
  let φ_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n _ ↦ if n = 0 then (1 / 2 : ℝ) else (49 / 2 : ℝ)
  let μ_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -3 / 16
  let r_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ if n = 0 then (0 : ℝ) else (-6 : ℝ)
  have hE0 : iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ_seq 0) (r_seq 0) =
      volume.real (euclideanBox 0 (twoPiVec 2)) * Real.log 2 := by
    change iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (fun _ ↦ 1 / 2) (fun _ ↦ 0) = _
    rw [iecModifiedEnergy_const, signedSoftplus_apply, zero_add, Real.softplus_zero]
  have hE1_neg : iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (φ_seq 1) (r_seq 1) < 0 := by
    change iecModifiedEnergy 0 (twoPiVec 2) signedSoftplus (fun _ ↦ 49 / 2) (fun _ ↦ -6) < 0
    rw [iecModifiedEnergy_const]
    have hsp : signedSoftplus (-6) < 0 := by
      rw [signedSoftplus_apply]
      have hle : Real.softplus (-6) ≤ Real.softplus 0 :=
        Real.strictMono_softplus.monotone (by norm_num)
      rw [Real.softplus_zero] at hle; linarith
    exact mul_neg_of_pos_of_neg (volume_real_euclideanBox_zero_twoPiVec_pos 2) hsp
  refine ⟨A₁, Δt, P_seq, φ_seq, μ_seq, r_seq, by dsimp [A₁]; linarith, by dsimp [Δt]; norm_num,
    fun _ ↦ by simp only [φ_seq, ↓reduceIte, doubleWellPotential_apply, A₁]; linarith,
    fun _ ↦ by simp only [r_seq, φ_seq, ↓reduceIte, signedSoftplus_apply, Real.softplus_zero,
      doubleWellPotential_apply, A₁]; ring,
    fun _ ↦ by simp only [r_seq, P_seq, φ_seq, ↓reduceIte, deriv_signedSoftplus, Real.exp_zero,
      doubleWellDeriv_apply]; norm_num,
    ?_, hE1_neg, by linarith, ?_⟩
  · rw [isIECTrajectory_iff]
    refine ⟨fun _ _ ↦ ⟨contDiff_const, IsBoxPeriodic.const _ _ _, continuousOn_const⟩,
      fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := by omega
    refine ⟨contDiff_const, IsBoxPeriodic.const _ _ _, fun _ ↦ ?_⟩
    simp only [φ_seq, r_seq, μ_seq, P_seq, Δt, ↓reduceIte, one_ne_zero, l2FlowOp_apply,
      laplacian_const, Pi.zero_apply, neg_zero, zero_add, deriv_signedSoftplus, Real.exp_zero]
    norm_num
  · have hdiss1 : (∫ x in euclideanBox 0 (twoPiVec 2), (μ_seq 1 x) ^ 2) * Δt =
        volume.real (euclideanBox 0 (twoPiVec 2)) * (9 / 2 : ℝ) := by
      simp only [μ_seq, Δt, setIntegral_const, smul_eq_mul]; ring
    rw [hE0, hdiss1]
    exact mul_lt_mul_of_pos_left (by linarith) (volume_real_euclideanBox_zero_twoPiVec_pos 2)

end Counterexamples

end Papers.arxiv_2306_06586
