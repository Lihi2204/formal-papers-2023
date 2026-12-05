module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.SafeSetConstraints
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# General Concave Safe Set Constraints via Second-Order Taylor Approximation

This module formalizes under standard Lean axioms the worst-case $\mathrm{CVaR}$ upper bound,
sufficient risk-aware control barrier condition, semidefinite-programming evaluation, and
risk-neutral $\varepsilon \to 1^-$ limit for general twice-differentiable concave barrier functions
with lower-bounded Hessian from Masako Kishida, *"A Risk-Aware Control: Integrating Worst-Case CVaR
with Control Barrier Function"* (`arXiv:2308.14265v1`).

## Main declarations

- **Worst-case disturbance $\mathrm{CVaR}$, shifted state, and centered deviation**: `wBar`,
  `wBar_apply_eq_cantelli`, `wBar_nonneg`, `tendsto_wBar_nhdsWithin_one`, `xPlusBar`,
  `vecWcCVaR_controlAffineStep_eq_xPlusBar`, `tendsto_xPlusBar_nhdsWithin_one`, `zDev`,
  `controlAffineStep_sub_xPlusBar_eq_zDev`, `controlAffineStep_eq_xPlusBar_add_zDev`.
- **Second-order Lagrange Taylor expansion, concave tangent bound, and quadratic growth**:
  `exists_mem_segment_taylor_second_order`, `exists_mem_segment_sub_taylor_second_order`,
  `neg_apply_le_taylor_quad`, `apply_le_add_inner_gradient_of_concaveOn`,
  `sub_inner_gradient_le_neg_apply_of_concaveOn`, `hessian_nonpos_of_concaveOn`,
  `hasQuadGrowth_neg_of_concave_hessian_lower`,
  `hasQuadGrowth_neg_controlAffineStep_of_concave_hessian_lower`.
- **General safe set worst-case $\mathrm{CVaR}$ bound, $\mathrm{CBF}$ sufficiency, and SDP**:
  `generalQuadDev`, `neg_inner_add_norm_zDev_sq_eq`, `neg_inner_add_norm_zDev_sq_eq_quadLoss`,
  `hasQuadGrowth_generalQuadDev`, `convexOn_generalQuadDev`,
  `convexOn_neg_inner_add_norm_zDev_sq`, `erealWcCVaR_neg_general_le`, `wcCVaR_neg_general_le`,
  `isRiskCBFAdmissible_of_general_bound`, `wcCVaR_neg_inner_add_norm_zDev_sq_eq_sInf_sdp`.
- **Risk-neutral $\varepsilon \to 1^-$ limit and intended-domain barrier witnesses**:
  `integral_le_cvar`, `wcCVaR_const_mul_norm_sq_le`,
  `tendsto_wcCVaR_generalQuadDev_nhdsWithin_one`, `tendsto_generalBound_nhdsWithin_one`,
  `contDiff_ellipsoidBarrier`, `gradient_ellipsoidBarrier`, `fderiv_two_ellipsoidBarrier_apply`,
  `concaveOn_ellipsoidBarrier`, `hessian_lower_ellipsoidBarrier`,
  `wcCVaR_neg_ellipsoidBarrier_smul_one_eq`.

## Source correspondence

Corresponding passages in `2023arxiv.tex`:
- Section IV-D (`\label{sec:gen}`, standing Hessian assumption `\eqref{eq:hessian}`,
  lines 486–499): `hessian_nonpos_of_concaveOn`, `hasQuadGrowth_neg_of_concave_hessian_lower`,
  `hasQuadGrowth_neg_controlAffineStep_of_concave_hessian_lower`.
- Section IV-D, notation `\eqref{eq:notation}` (lines 500–505): `wBar`, `xPlusBar`,
  `vecWcCVaR_controlAffineStep_eq_xPlusBar`, `zDev`, `controlAffineStep_sub_xPlusBar_eq_zDev`.
- Section IV-D, Lemma IV.11 (`\label{lem:approx}`, `\eqref{eq:bound}`, lines 508–527):
  `exists_mem_segment_taylor_second_order`, `neg_apply_le_taylor_quad`,
  `erealWcCVaR_neg_general_le`, `wcCVaR_neg_general_le`.
- Section IV-D, Remark IV.12 (lines 529–531): `tendsto_wBar_nhdsWithin_one`,
  `tendsto_xPlusBar_nhdsWithin_one`, `tendsto_wcCVaR_generalQuadDev_nhdsWithin_one`,
  `tendsto_generalBound_nhdsWithin_one`.
- Section IV-D, Corollary IV.13 (`\label{cor:general}`, `\eqref{eq:general}`, lines 533–538):
  `isRiskCBFAdmissible_of_general_bound`, `isRiskCBFAdmissible_of_generalQuadDev_bound`.
- Section IV-D, Remark IV.14 (lines 540–553): `generalQuadDev`, `neg_inner_add_norm_zDev_sq_eq`,
  `neg_inner_add_norm_zDev_sq_eq_quadLoss`, `convexOn_neg_inner_add_norm_zDev_sq`,
  `wcCVaR_neg_inner_add_norm_zDev_sq_eq_sInf_sdp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory PaperLib ProbabilityTheory Set
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2308_14265

/-! ### Componentwise disturbance CVaR, shifted next state, and centered deviation -/

section Notation

/-- Element-wise worst-case $\mathrm{CVaR}$ vector `w̄ = vecWcCVaR 0 S_w ε id` of a zero-mean
disturbance with covariance `S_w` at risk level `ε`. -/
noncomputable def wBar {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  vecWcCVaR 0 S_w ε id

/-- Definitional identity for `wBar`. -/
theorem wBar_def {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    wBar S_w ε = vecWcCVaR 0 S_w ε id := rfl

/-- Coordinatewise evaluation of `wBar`. -/
@[simp, grind =]
lemma wBar_apply {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (i : Fin n) :
    (wBar S_w ε).ofLp i = wcCVaR 0 S_w ε (fun w ↦ w.ofLp i) := rfl

/-- Closed-form Cantelli evaluation of each coordinate of `wBar` when `S_w` is positive semidefinite
and `ε ∈ (0, 1)`. -/
theorem wBar_apply_eq_cantelli {n : ℕ} {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (i : Fin n) :
    (wBar S_w ε).ofLp i = ChanceConstrained.cantelliReliabilityIndex ε * √(S_w i i) := by
  rw [wBar_def]; exact vecWcCVaR_zero_id_apply hS hε i

/-- Every coordinate of `wBar S_w ε` is nonnegative when `S_w` is positive semidefinite and
`ε ∈ (0, 1)`. -/
theorem wBar_nonneg {n : ℕ} {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : VecLe 0 (wBar S_w ε) := by
  rw [wBar_def]; exact vecWcCVaR_zero_id_nonneg hS hε

private lemma wcCVaR_of_not_posSemidef {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : ¬ S_w.PosSemidef) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) : wcCVaR μ S_w ε L = 0 := by
  have hemp : ChanceConstrained.meanCovAmbiguitySet μ S_w = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp
      (mt ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mp hS)
  simp [wcCVaR_apply, erealWcCVaR_apply, hemp]

/-- As `ε → 1⁻`, the element-wise worst-case disturbance $\mathrm{CVaR}$ vector `wBar S_w ε`
converges to `0`. -/
theorem tendsto_wBar_nhdsWithin_one {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun ε ↦ wBar S_w ε) (𝓝[<] 1) (𝓝 0) := by
  by_cases hS : S_w.PosSemidef
  · have hid : (fun w : EuclideanSpace ℝ (Fin n) ↦
        (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin w) = id := by ext w i; simp
    simpa only [wBar_def, hid] using
      tendsto_vecWcCVaR_linear_nhdsWithin_one hS (1 : Matrix (Fin n) (Fin n) ℝ)
  · have hzero : (fun ε ↦ wBar S_w ε) = fun _ ↦ 0 := by
      ext ε i
      rw [wBar_apply, wcCVaR_of_not_posSemidef hS, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hzero]; exact tendsto_const_nhds

/-- Worst-case $\mathrm{CVaR}$-shifted next state `x̄⁺ = f(x) + g(x) u + w̄`. -/
noncomputable def xPlusBar {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + (g x).toEuclideanLin u + wBar S_w ε

/-- Function-level definitional identity for `xPlusBar`. -/
theorem xPlusBar_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) :
    xPlusBar f g S_w ε = fun x u ↦ f x + (g x).toEuclideanLin u + wBar S_w ε := rfl

/-- Pointwise evaluation of `xPlusBar`. -/
@[simp, grind =]
lemma xPlusBar_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    xPlusBar f g S_w ε x u = f x + (g x).toEuclideanLin u + wBar S_w ε := rfl

/-- `xPlusBar` coincides with `controlAffineStep` evaluated at the disturbance vector `wBar`. -/
theorem xPlusBar_eq_controlAffineStep_wBar {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    xPlusBar f g S_w ε x u = controlAffineStep f g x u (wBar S_w ε) := rfl

/-- **Element-wise worst-case $\mathrm{CVaR}$ of the next state**: when `S_w` is positive
semidefinite and `ε ∈ (0, 1)`, `vecWcCVaR 0 S_w ε (controlAffineStep f g x u)` equals
`xPlusBar f g S_w ε x u`. -/
theorem vecWcCVaR_controlAffineStep_eq_xPlusBar {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    vecWcCVaR 0 S_w ε (fun w ↦ controlAffineStep f g x u w) = xPlusBar f g S_w ε x u := by
  ext i
  let c : ℝ := (f x + (g x).toEuclideanLin u).ofLp i
  have hcoord : HasQuadGrowth (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) =
        fun w ↦ ⟪EuclideanSpace.single i (1 : ℝ), w⟫ := by
      ext w; simp [EuclideanSpace.inner_single_left]
    rw [heq]; exact hasQuadGrowth_inner _
  have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ (controlAffineStep f g x u w).ofLp i) =
      fun w ↦ w.ofLp i + c := by
    ext w; rw [controlAffineStep_apply, PiLp.add_apply]; exact add_comm c (w.ofLp i)
  rw [vecWcCVaR_apply, hfn, wcCVaR_add_const hS hε hcoord c, xPlusBar_apply, PiLp.add_apply,
    wBar_apply]
  exact add_comm _ c

/-- As `ε → 1⁻`, `xPlusBar f g S_w ε x u` converges to the nominal disturbance-free next state
`f x + (g x).toEuclideanLin u`. -/
theorem tendsto_xPlusBar_nhdsWithin_one {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε ↦ xPlusBar f g S_w ε x u) (𝓝[<] 1) (𝓝 (f x + (g x).toEuclideanLin u)) := by
  simpa only [xPlusBar_apply, add_zero] using
    tendsto_const_nhds.add (tendsto_wBar_nhdsWithin_one S_w)

/-- Centered disturbance deviation `z = w - w̄` relative to `wBar S_w ε`. -/
noncomputable def zDev {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w - wBar S_w ε

/-- Function-level definitional identity for `zDev`. -/
theorem zDev_def {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    zDev S_w ε = fun w ↦ w - wBar S_w ε := rfl

/-- Pointwise evaluation of `zDev`. -/
@[simp, grind =]
lemma zDev_apply {n : ℕ} (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    zDev S_w ε w = w - wBar S_w ε := rfl

/-- Next-state centering identity `x⁺ - x̄⁺ = w - w̄`. -/
theorem controlAffineStep_sub_xPlusBar_eq_zDev {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    controlAffineStep f g x u w - xPlusBar f g S_w ε x u = zDev S_w ε w := by
  rw [controlAffineStep_apply, xPlusBar_apply, zDev_apply]; abel

/-- Decomposition `x⁺ = x̄⁺ + z` expressing the next state as `xPlusBar` plus `zDev`. -/
theorem controlAffineStep_eq_xPlusBar_add_zDev {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    controlAffineStep f g x u w = xPlusBar f g S_w ε x u + zDev S_w ε w := by
  rw [← controlAffineStep_sub_xPlusBar_eq_zDev f g S_w ε x u w, add_sub_cancel]

end Notation

/-! ### Second-order Lagrange Taylor identity, concave tangent bound, and quadratic growth -/

section TaylorAndGrowth

/-- **Second-order Lagrange Taylor identity on Euclidean space**: for any `C²` scalar function `h`
and vectors `x₀, z`, there exists a point `c` on `segment ℝ x₀ (x₀ + z)` such that
`h (x₀ + z) - h x₀ = ⟪gradient h x₀, z⟫ + (1 / 2) * fderiv ℝ (fderiv ℝ h) c z z`. -/
theorem exists_mem_segment_taylor_second_order {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) (x₀ z : EuclideanSpace ℝ (Fin n)) :
    ∃ c ∈ segment ℝ x₀ (x₀ + z),
      h (x₀ + z) - h x₀ = ⟪gradient h x₀, z⟫ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) c z z := by
  have hh₁ : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hh₂ : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let R : ℝ → ℝ := fun t ↦ h (x₀ + z) - h (x₀ + t • z) - (1 - t) * fderiv ℝ h (x₀ + t • z) z
  let R' : ℝ → ℝ := fun t ↦ -(1 - t) * fderiv ℝ (fderiv ℝ h) (x₀ + t • z) z z
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x₀
    have hd₀ : HasDerivAt (fun s : ℝ ↦ h (x₀ + s • z)) (fderiv ℝ h (x₀ + t • z) z) t :=
      (hh₁ (x₀ + t • z)).hasFDerivAt.comp_hasDerivAt t hline
    have hd₁ : HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (x₀ + s • z) z)
        (fderiv ℝ (fderiv ℝ h) (x₀ + t • z) z z) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t
          ((hh₂ (x₀ + t • z)).hasFDerivAt.comp_hasDerivAt t hline)
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert (hd₀.const_sub (h (x₀ + z))).sub (h1s.mul hd₁) using 1
    dsimp [R']; ring
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  let g' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert h1s.pow 2 using 1
    dsimp [g']; ring
  obtain ⟨t, ht, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' zero_lt_one
    (fun t _ ↦ (hR_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hR_deriv t) g g'
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  have hg1 : g 1 = 0 := by simp [g]
  have hg0 : g 0 = 1 := by simp [g]
  have hR1 : R 1 = 0 := by simp [R]
  have hR0 : R 0 = h (x₀ + z) - h x₀ - ⟪gradient h x₀, z⟫ := by simp [R, inner_gradient_left]
  rw [hg1, hg0, hR1, hR0] at hratio
  dsimp [R', g'] at hratio
  have ht_ne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hfac : (1 - t) * (fderiv ℝ (fderiv ℝ h) (x₀ + t • z) z z -
      2 * (h (x₀ + z) - h x₀ - ⟪gradient h x₀, z⟫)) = 0 := by linarith
  have heq := (mul_eq_zero.mp hfac).resolve_left ht_ne
  refine ⟨x₀ + t • z, ⟨1 - t, t, (sub_pos.mpr ht.2).le, ht.1.le, sub_add_cancel 1 t, by module⟩,
    by linarith⟩

/-- Two-point form of the second-order Lagrange Taylor identity on `segment ℝ x₀ y`. -/
theorem exists_mem_segment_sub_taylor_second_order {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    ∃ c ∈ segment ℝ x₀ y,
      h y - h x₀ =
        ⟪gradient h x₀, y - x₀⟫ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) c (y - x₀) (y - x₀) := by
  simpa only [add_sub_cancel] using exists_mem_segment_taylor_second_order hh x₀ (y - x₀)

/-- **Pointwise quadratic upper bound on `-h`** under a global Hessian lower bound
`-σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v`. -/
theorem neg_apply_le_taylor_quad {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_diff : ContDiff ℝ 2 h) {σ_low : ℝ}
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    -h (x₀ + z) ≤ -h x₀ - ⟪gradient h x₀, z⟫ + (σ_low / 2) * ‖z‖ ^ 2 := by
  obtain ⟨c, _, hT⟩ := exists_mem_segment_taylor_second_order hh_diff x₀ z
  linarith [hh_hess c z]

/-- **First-order concave tangent upper bound**: if `h` is concave on `Set.univ` and differentiable
at `x₀`, then `h (x₀ + z) ≤ h x₀ + ⟪gradient h x₀, z⟫` for every increment `z`. -/
theorem apply_le_add_inner_gradient_of_concaveOn {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conc : ConcaveOn ℝ Set.univ h) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hh_diff : DifferentiableAt ℝ h x₀) (z : EuclideanSpace ℝ (Fin n)) :
    h (x₀ + z) ≤ h x₀ + ⟪gradient h x₀, z⟫ := by
  let φ : ℝ → ℝ := fun t ↦ h (x₀ + t • z)
  have hφ_conc : ConcaveOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : x₀ + (a * t₁ + b * t₂) • z = a • (x₀ + t₁ • z) + b • (x₀ + t₂ • z) := by
      calc x₀ + (a * t₁ + b * t₂) • z = (a + b) • x₀ + (a * t₁ + b * t₂) • z := by
            rw [hab, one_smul]
        _ = a • (x₀ + t₁ • z) + b • (x₀ + t₂ • z) := by module
    dsimp only [φ, smul_eq_mul]; rw [hpt]
    exact hh_conc.2 (mem_univ _) (mem_univ _) ha hb hab
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x₀
  have hx₀ : x₀ + (0 : ℝ) • z = x₀ := by simp
  have hφ_deriv : HasDerivAt φ ⟪gradient h x₀, z⟫ 0 := by
    have hd := (hx₀ ▸ hh_diff).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, hx₀, inner_gradient_left] using hd
  have hslope := hφ_conc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hφ_deriv
  rw [slope_def_field] at hslope
  simp only [φ, zero_smul, add_zero, one_smul, sub_zero, div_one] at hslope
  linarith

/-- Supporting-hyperplane lower bound on `-h` when `h` is concave on `Set.univ` and differentiable
at `x₀`. -/
theorem sub_inner_gradient_le_neg_apply_of_concaveOn {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conc : ConcaveOn ℝ Set.univ h) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hh_diff : DifferentiableAt ℝ h x₀) (y : EuclideanSpace ℝ (Fin n)) :
    -h x₀ - ⟪gradient h x₀, y - x₀⟫ ≤ -h y := by
  have hle := apply_le_add_inner_gradient_of_concaveOn hh_conc hh_diff (y - x₀)
  rw [add_sub_cancel] at hle; linarith

/-- Every `C²` function concave on `Set.univ` has negative-semidefinite Hessian everywhere:
`fderiv ℝ (fderiv ℝ h) y v v ≤ 0`. -/
theorem hessian_nonpos_of_concaveOn {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_diff : ContDiff ℝ 2 h) (hh_conc : ConcaveOn ℝ Set.univ h)
    (y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ h) y v v ≤ 0 := by
  have hh₁ : Differentiable ℝ h := hh_diff.differentiable (by norm_num)
  have hh₂ : Differentiable ℝ (fderiv ℝ h) :=
    (hh_diff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let ψ : ℝ → ℝ := fun s ↦ fderiv ℝ h (y + s • v) v
  have hψ_deriv : HasDerivAt ψ (fderiv ℝ (fderiv ℝ h) y v v) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hd := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      ((hh₂ (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline)
    simpa only [ψ, Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.apply_apply] using hd
  have hslope_tend : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ h) y v v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt hs)
  refine le_of_tendsto hslope_tend ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h1 := apply_le_add_inner_gradient_of_concaveOn hh_conc (hh₁ y) (s • v)
  have h2 := apply_le_add_inner_gradient_of_concaveOn hh_conc (hh₁ (y + s • v)) (-(s • v))
  rw [add_neg_cancel_right, inner_gradient_left, map_neg, map_smul, smul_eq_mul] at h2
  rw [inner_gradient_left, map_smul, smul_eq_mul] at h1
  have hdiff : s * (ψ s - ψ 0) ≤ 0 := by dsimp [ψ]; simp only [zero_smul, add_zero]; linarith
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right hdiff hs) hs.le

/-- **Quadratic growth of `-h`** under `ContDiff ℝ 2 h`, `ConcaveOn ℝ Set.univ h`, `0 ≤ σ_low`,
and `-σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v`. -/
theorem hasQuadGrowth_neg_of_concave_hessian_lower {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_diff : ContDiff ℝ 2 h) (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v) :
    HasQuadGrowth (fun y ↦ -h y) := by
  have hh₁ : Differentiable ℝ h := hh_diff.differentiable (by norm_num)
  refine ⟨hh_diff.continuous.neg.measurable, |h 0| + ‖gradient h 0‖ + σ_low / 2, by positivity,
    fun y ↦ ?_⟩
  have hub := neg_apply_le_taylor_quad hh_diff hh_hess 0 y
  have hlb := sub_inner_gradient_le_neg_apply_of_concaveOn hh_conc (hh₁ 0) y
  rw [zero_add] at hub; rw [sub_zero] at hlb
  have hcs := abs_real_inner_le_norm (gradient h 0) y
  have hcs_lo : -(‖gradient h 0‖ * ‖y‖) ≤ ⟪gradient h 0, y⟫ := (abs_le.mp hcs).1
  have hcs_hi : ⟪gradient h 0, y⟫ ≤ ‖gradient h 0‖ * ‖y‖ := (abs_le.mp hcs).2
  have hy_lin : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have hb0 : |h 0| ≤ |h 0| * (1 + ‖y‖ ^ 2) := by nlinarith [abs_nonneg (h 0), sq_nonneg ‖y‖]
  have hb1 : ‖gradient h 0‖ * ‖y‖ ≤ ‖gradient h 0‖ * (1 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hy_lin (norm_nonneg _)
  have hb2 : (σ_low / 2) * ‖y‖ ^ 2 ≤ (σ_low / 2) * (1 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hσ_nn (by norm_num))
  have hh0_lo : h 0 ≤ |h 0| := le_abs_self (h 0)
  have hh0_hi : -h 0 ≤ |h 0| := neg_le_abs (h 0)
  have hquad_nn : 0 ≤ (σ_low / 2) * (1 + ‖y‖ ^ 2) := by positivity
  dsimp only; rw [add_mul, add_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Quadratic growth of `w ↦ -h (controlAffineStep f g x u w)`** under `ContDiff ℝ 2 h`,
`ConcaveOn ℝ Set.univ h`, `0 ≤ σ_low`, and `-σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v`. -/
theorem hasQuadGrowth_neg_controlAffineStep_of_concave_hessian_lower {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v) :
    HasQuadGrowth (fun w ↦ -h (controlAffineStep f g x u w)) :=
  (hasQuadGrowth_neg_of_concave_hessian_lower hh_diff hh_conc hσ_nn hh_hess).comp_add_left
    (f x + (g x).toEuclideanLin u)

end TaylorAndGrowth

/-! ### General safe set worst-case CVaR bound, CBF admissibility, and SDP evaluation -/

section GeneralBoundAndSDP

/-- Second-order Taylor deviation loss `-⟪∇h(x_bar), zDev S_w ε w⟫ + (σ_low / 2) * ‖zDev S_w ε w‖²`
around a reference state `x_bar`. -/
noncomputable def generalQuadDev {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪gradient h x_bar, zDev S_w ε w⟫ + (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2

/-- Function-level definitional identity for `generalQuadDev`. -/
theorem generalQuadDev_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar : EuclideanSpace ℝ (Fin n)) :
    generalQuadDev h S_w ε σ_low x_bar =
      fun w ↦ -⟪gradient h x_bar, zDev S_w ε w⟫ + (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2 := rfl

/-- Pointwise evaluation of `generalQuadDev`. -/
@[simp, grind =]
lemma generalQuadDev_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar w : EuclideanSpace ℝ (Fin n)) :
    generalQuadDev h S_w ε σ_low x_bar w =
      -⟪gradient h x_bar, zDev S_w ε w⟫ + (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2 := rfl

/-- Expanded quadratic-in-`w` identity for `generalQuadDev` around an arbitrary `x_bar`. -/
theorem generalQuadDev_eq_expanded {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar w : EuclideanSpace ℝ (Fin n)) :
    generalQuadDev h S_w ε σ_low x_bar w =
      (σ_low / 2) * ‖w‖ ^ 2 - ⟪gradient h x_bar + σ_low • wBar S_w ε, w⟫ +
        (σ_low / 2) * ‖wBar S_w ε‖ ^ 2 + ⟪gradient h x_bar, wBar S_w ε⟫ := by
  rw [generalQuadDev_apply, zDev_apply, inner_sub_right, norm_sub_sq_real, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm w (wBar S_w ε)]
  ring

/-- **Expanded quadratic-in-`w` identity** around `xPlusBar f g S_w ε x u`. -/
theorem neg_inner_add_norm_zDev_sq_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
        (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2 =
      (σ_low / 2) * ‖w‖ ^ 2 -
        ⟪gradient h (xPlusBar f g S_w ε x u) + σ_low • wBar S_w ε, w⟫ +
        (σ_low / 2) * ‖wBar S_w ε‖ ^ 2 + ⟪gradient h (xPlusBar f g S_w ε x u), wBar S_w ε⟫ :=
  generalQuadDev_eq_expanded h S_w ε σ_low (xPlusBar f g S_w ε x u) w

private lemma inner_smul_one_toEuclideanLin {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫ = c * ‖w‖ ^ 2 := by
  have hlin : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w = c • w := by ext i; simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Identification of `generalQuadDev` with `quadLoss` around an arbitrary `x_bar`. -/
theorem generalQuadDev_eq_quadLoss {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar w : EuclideanSpace ℝ (Fin n)) :
    generalQuadDev h S_w ε σ_low x_bar w =
      quadLoss ((σ_low / 2) • 1) (-(2⁻¹ : ℝ) • (gradient h x_bar + σ_low • wBar S_w ε))
        ((σ_low / 2) * ‖wBar S_w ε‖ ^ 2 + ⟪gradient h x_bar, wBar S_w ε⟫) w := by
  rw [generalQuadDev_eq_expanded, quadLoss_apply, inner_smul_one_toEuclideanLin,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- **Identification with `quadLoss`** for the quadratic deviation loss around
`xPlusBar f g S_w ε x u`. -/
theorem neg_inner_add_norm_zDev_sq_eq_quadLoss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
        (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2 =
      quadLoss ((σ_low / 2) • 1)
        (-(2⁻¹ : ℝ) • (gradient h (xPlusBar f g S_w ε x u) + σ_low • wBar S_w ε))
        ((σ_low / 2) * ‖wBar S_w ε‖ ^ 2 +
          ⟪gradient h (xPlusBar f g S_w ε x u), wBar S_w ε⟫) w :=
  generalQuadDev_eq_quadLoss h S_w ε σ_low (xPlusBar f g S_w ε x u) w

/-- `generalQuadDev h S_w ε σ_low x_bar` satisfies `HasQuadGrowth`. -/
theorem hasQuadGrowth_generalQuadDev {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε σ_low : ℝ) (x_bar : EuclideanSpace ℝ (Fin n)) :
    HasQuadGrowth (generalQuadDev h S_w ε σ_low x_bar) := by
  rw [funext (generalQuadDev_eq_quadLoss h S_w ε σ_low x_bar)]
  exact hasQuadGrowth_quadLoss _ _ _

/-- When `0 ≤ σ_low`, `generalQuadDev h S_w ε σ_low x_bar` is convex on `Set.univ`. -/
theorem convexOn_generalQuadDev {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (x_bar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (generalQuadDev h S_w ε σ_low x_bar) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin n) := zDev S_w ε w₁
  let u₂ : EuclideanSpace ℝ (Fin n) := zDev S_w ε w₂
  have hz : zDev S_w ε (a • w₁ + b • w₂) = a • u₁ + b • u₂ := by
    simp only [u₁, u₂, zDev_apply]
    calc a • w₁ + b • w₂ - wBar S_w ε
      _ = a • w₁ + b • w₂ - (a + b) • wBar S_w ε := by rw [hab, one_smul]
      _ = a • (w₁ - wBar S_w ε) + b • (w₂ - wBar S_w ε) := by module
  have hnorm : ‖a • u₁ + b • u₂‖ ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
    have hb_eq : b = 1 - a := by linarith [hab]
    have hexp : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 = a * b * ‖u₁ - u₂‖ ^ 2 := by
      have ha2 : ‖a • u₁‖ ^ 2 = a ^ 2 * ‖u₁‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hb2 : ‖b • u₂‖ ^ 2 = b ^ 2 * ‖u₂‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [norm_add_sq_real, norm_sub_sq_real, ha2, hb2, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hb_eq]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u₁ - u₂‖)]
  simp only [generalQuadDev_apply, smul_eq_mul, hz, inner_add_right, inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hnorm (div_nonneg hσ_nn (by norm_num : (0 : ℝ) ≤ 2))]

/-- **Convexity in `w`** of the quadratic deviation loss around `xPlusBar f g S_w ε x u` when
`0 ≤ σ_low`. -/
theorem convexOn_neg_inner_add_norm_zDev_sq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun w ↦
      -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
        (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) :=
  convexOn_generalQuadDev h S_w ε hσ_nn (xPlusBar f g S_w ε x u)

/-- Extended-real worst-case $\mathrm{CVaR}$ upper bound for `-h(x⁺)` under `ContDiff ℝ 2 h` and
global Hessian lower bound `-σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v`. -/
theorem erealWcCVaR_neg_general_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_diff : ContDiff ℝ 2 h) {σ_low : ℝ}
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    erealWcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤
      ((-h (xPlusBar f g S_w ε x u) : ℝ) : EReal) +
        erealWcCVaR 0 S_w ε (fun w ↦
          -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
            (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) := by
  let x_bar : EuclideanSpace ℝ (Fin n) := xPlusBar f g S_w ε x u
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      -h (controlAffineStep f g x u w) ≤
        (-⟪gradient h x_bar, zDev S_w ε w⟫ + (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) + (-h x_bar) :=
    fun w ↦ by
      rw [controlAffineStep_eq_xPlusBar_add_zDev f g S_w ε x u w]
      linarith [neg_apply_le_taylor_quad hh_diff hh_hess x_bar (zDev S_w ε w)]
  exact (erealWcCVaR_mono hpt).trans_eq (by rw [erealWcCVaR_add_const, add_comm])

/-- **General concave safe set worst-case $\mathrm{CVaR}$ upper bound**: for positive-semidefinite
`S_w`, `ε ∈ (0, 1)`, `C²` concave `h` on `Set.univ`, and `-σ_low * ‖v‖ ^ 2 ≤ D²h(y)(v, v)` with
`0 ≤ σ_low`, `wcCVaR 0 S_w ε (-h(x⁺))` is bounded above by `-h(x̄⁺)` plus the worst-case
$\mathrm{CVaR}$ of the quadratic Taylor deviation around `x̄⁺`. -/
theorem wcCVaR_neg_general_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    wcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤
      -h (xPlusBar f g S_w ε x u) +
        wcCVaR 0 S_w ε (fun w ↦
          -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
            (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) := by
  let x_bar : EuclideanSpace ℝ (Fin n) := xPlusBar f g S_w ε x u
  have hL₁ : HasQuadGrowth (fun w ↦ -h (controlAffineStep f g x u w)) :=
    hasQuadGrowth_neg_controlAffineStep_of_concave_hessian_lower f g x u hh_diff hh_conc hσ_nn
      hh_hess
  have hL_dev : HasQuadGrowth (generalQuadDev h S_w ε σ_low x_bar) :=
    hasQuadGrowth_generalQuadDev h S_w ε σ_low x_bar
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      -h (controlAffineStep f g x u w) ≤ generalQuadDev h S_w ε σ_low x_bar w + (-h x_bar) :=
    fun w ↦ by
      rw [controlAffineStep_eq_xPlusBar_add_zDev f g S_w ε x u w, generalQuadDev_apply]
      linarith [neg_apply_le_taylor_quad hh_diff hh_hess x_bar (zDev S_w ε w)]
  exact (wcCVaR_mono hS hε hL₁ (hL_dev.fun_add (hasQuadGrowth_const (-h x_bar))) hpt).trans_eq
    (by rw [wcCVaR_add_const hS hε hL_dev (-h x_bar), add_comm]; rfl)

/-- Bundled `generalQuadDev` formulation of `wcCVaR_neg_general_le`. -/
theorem wcCVaR_neg_general_le_generalQuadDev {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    wcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤
      -h (xPlusBar f g S_w ε x u) +
        wcCVaR 0 S_w ε (generalQuadDev h S_w ε σ_low (xPlusBar f g S_w ε x u)) :=
  wcCVaR_neg_general_le f g hS hε hh_diff hh_conc hσ_nn hh_hess x u

/-- **Sufficient condition for risk-aware $\mathrm{CBF}$ admissibility on a general concave safe
set**: if `-h(x̄⁺)` plus the worst-case $\mathrm{CVaR}$ of the quadratic deviation is at most
`-α * h(x)`, then `IsRiskCBFAdmissible f g S_w ε α h x u` holds. -/
theorem isRiskCBFAdmissible_of_general_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hbd : -h (xPlusBar f g S_w ε x u) +
      wcCVaR 0 S_w ε (fun w ↦
        -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
          (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) ≤ -α * h x) :
    IsRiskCBFAdmissible f g S_w ε α h x u :=
  (isRiskCBFAdmissible_iff_wcCVaR hS hε α
    (hasQuadGrowth_neg_controlAffineStep_of_concave_hessian_lower f g x u hh_diff hh_conc hσ_nn
      hh_hess)).mpr
    ((wcCVaR_neg_general_le f g hS hε hh_diff hh_conc hσ_nn hh_hess x u).trans hbd)

/-- Bundled `generalQuadDev` formulation of `isRiskCBFAdmissible_of_general_bound`. -/
theorem isRiskCBFAdmissible_of_generalQuadDev_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    (hh_conc : ConcaveOn ℝ Set.univ h) {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (hh_hess : ∀ y v : EuclideanSpace ℝ (Fin n), -σ_low * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) y v v)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hbd : -h (xPlusBar f g S_w ε x u) +
      wcCVaR 0 S_w ε (generalQuadDev h S_w ε σ_low (xPlusBar f g S_w ε x u)) ≤ -α * h x) :
    IsRiskCBFAdmissible f g S_w ε α h x u :=
  isRiskCBFAdmissible_of_general_bound hS hε α hh_diff hh_conc hσ_nn hh_hess x u hbd

/-- Semidefinite-programming evaluation of `wcCVaR 0 S_w ε (generalQuadDev h S_w ε σ_low x_bar)`. -/
theorem wcCVaR_generalQuadDev_eq_sInf_sdp {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (σ_low : ℝ) (x_bar : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S_w ε (generalQuadDev h S_w ε σ_low x_bar) =
      sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
        IsQuadCVaRSDPFeasible ((σ_low / 2) • 1)
          (-(2⁻¹ : ℝ) • (gradient h x_bar + σ_low • wBar S_w ε))
          ((σ_low / 2) * ‖wBar S_w ε‖ ^ 2 + ⟪gradient h x_bar, wBar S_w ε⟫) β N ∧
          β + ε⁻¹ * (secondMomentMatrix 0 S_w * N).trace = val} := by
  rw [funext (generalQuadDev_eq_quadLoss h S_w ε σ_low x_bar)]
  exact wcCVaR_quadLoss_eq_sInf_sdp hS hε (Matrix.isSymm_one.smul (σ_low / 2)) _ _

/-- **Semidefinite-programming evaluation** of the general safe set worst-case $\mathrm{CVaR}$
deviation term for fixed `(x, u)`. -/
theorem wcCVaR_neg_inner_add_norm_zDev_sq_eq_sInf_sdp {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (σ_low : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    wcCVaR 0 S_w ε (fun w ↦
        -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
          (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) =
      sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
        IsQuadCVaRSDPFeasible ((σ_low / 2) • 1)
          (-(2⁻¹ : ℝ) • (gradient h (xPlusBar f g S_w ε x u) + σ_low • wBar S_w ε))
          ((σ_low / 2) * ‖wBar S_w ε‖ ^ 2 +
            ⟪gradient h (xPlusBar f g S_w ε x u), wBar S_w ε⟫) β N ∧
          β + ε⁻¹ * (secondMomentMatrix 0 S_w * N).trace = val} :=
  wcCVaR_generalQuadDev_eq_sInf_sdp h hS hε σ_low (xPlusBar f g S_w ε x u)

end GeneralBoundAndSDP

/-! ### Risk-neutral limit as `ε → 1⁻` and intended-domain barrier witnesses -/

section LimitAndWitnesses

/-- Mean lower bound for `cvar`: for any probability measure `P`, `ε ∈ (0, 1)`, and `L¹(P)` loss
`L`, `∫ ξ, L ξ ∂P ≤ cvar P ε L`. -/
theorem integral_le_cvar {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Integrable L P) :
    (∫ ξ, L ξ ∂P) ≤ cvar P ε L := by
  obtain ⟨⟨β, hβ⟩, _⟩ := isLeast_cvar hε hL
  dsimp only at hβ
  have hmax_nn : 0 ≤ ∫ ξ, max (L ξ - β) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hone_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
  have hsub_le : (∫ ξ, L ξ ∂P) - β ≤ ∫ ξ, max (L ξ - β) 0 ∂P := by
    have hint_sub : (∫ ξ, (L ξ - β) ∂P) = (∫ ξ, L ξ ∂P) - β := by
      rw [integral_sub hL (integrable_const β), integral_const, probReal_univ, one_smul]
    rw [← hint_sub]
    exact integral_mono (hL.sub (integrable_const β)) (integrable_max_sub hL β) fun _ ↦
      le_max_left _ _
  linarith [mul_le_mul_of_nonneg_right hone_le_inv hmax_nn]

private lemma hasQuadGrowth_const_mul_norm_sq {n : ℕ} (c : ℝ) :
    HasQuadGrowth (fun w : EuclideanSpace ℝ (Fin n) ↦ c * ‖w‖ ^ 2) := by
  have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ c * ‖w‖ ^ 2) = quadLoss (c • 1) 0 0 := by
    ext w
    rw [quadLoss_apply, inner_smul_one_toEuclideanLin, inner_zero_left, mul_zero, add_zero,
      add_zero]
  rw [heq]; exact hasQuadGrowth_quadLoss _ _ _

/-- Upper bound `wcCVaR 0 S_w ε (fun w ↦ c * ‖w‖ ^ 2) ≤ ε⁻¹ * (c * S_w.trace)` for `0 ≤ c`,
positive-semidefinite `S_w`, and `ε ∈ (0, 1)`. -/
theorem wcCVaR_const_mul_norm_sq_le {n : ℕ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {c : ℝ} (hc : 0 ≤ c) :
    wcCVaR 0 S_w ε (fun w ↦ c * ‖w‖ ^ 2) ≤ ε⁻¹ * (c * S_w.trace) := by
  have hL : HasQuadGrowth (fun w : EuclideanSpace ℝ (Fin n) ↦ c * ‖w‖ ^ 2) :=
    hasQuadGrowth_const_mul_norm_sq c
  rw [wcCVaR_eq_sInf_sSup hS hε hL]
  have h0 : 0 + ε⁻¹ * sSup ((fun P ↦ ∫ w, max (c * ‖w‖ ^ 2 - 0) 0 ∂P) ''
      ChanceConstrained.meanCovAmbiguitySet 0 S_w) ≤ ε⁻¹ * (c * S_w.trace) := by
    rw [zero_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.1.le)
    refine csSup_le ((ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _) ?_
    rintro _ ⟨P, hP, rfl⟩; dsimp only
    have hmax : (fun w : EuclideanSpace ℝ (Fin n) ↦ max (c * ‖w‖ ^ 2 - 0) 0) =
        fun w ↦ c * ‖w‖ ^ 2 := by ext w; rw [sub_zero]; exact max_eq_left (by positivity)
    rw [hmax, integral_const_mul, (integral_norm_sq_of_mem_meanCovAmbiguitySet hP).2, norm_zero]
    linarith
  exact (csInf_le (bddBelow_range_wcCvarObj_of_hasQuadGrowth 0 hS hε hL) ⟨0, rfl⟩).trans h0

/-- As `ε → 1⁻`, the worst-case $\mathrm{CVaR}$ of the quadratic Taylor deviation around
`xPlusBar f g S_w ε x u` converges to `(σ_low / 2) * S_w.trace`. -/
theorem tendsto_wcCVaR_generalQuadDev_nhdsWithin_one {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε ↦ wcCVaR 0 S_w ε (fun w ↦
        -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
          (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2))
      (𝓝[<] 1) (𝓝 ((σ_low / 2) * S_w.trace)) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := f x + (g x).toEuclideanLin u
  have hgrad_cont : Continuous (gradient h) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hh_diff.continuous_fderiv (by norm_num))
  let g_eps : ℝ → EuclideanSpace ℝ (Fin n) := fun ε ↦ gradient h (xPlusBar f g S_w ε x u)
  let q_eps : ℝ → EuclideanSpace ℝ (Fin n) := fun ε ↦ g_eps ε + σ_low • wBar S_w ε
  let r_eps : ℝ → ℝ := fun ε ↦ (σ_low / 2) * ‖wBar S_w ε‖ ^ 2 + ⟪g_eps ε, wBar S_w ε⟫
  have hg_tend : Tendsto g_eps (𝓝[<] 1) (𝓝 (gradient h x₀)) :=
    (hgrad_cont.tendsto x₀).comp (tendsto_xPlusBar_nhdsWithin_one f g S_w x u)
  have hw_tend : Tendsto (fun ε ↦ wBar S_w ε) (𝓝[<] 1) (𝓝 0) := tendsto_wBar_nhdsWithin_one S_w
  have hq_tend : Tendsto q_eps (𝓝[<] 1) (𝓝 (gradient h x₀)) := by
    simpa only [q_eps, smul_zero, add_zero] using hg_tend.add (hw_tend.const_smul σ_low)
  have hr_tend : Tendsto r_eps (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun ε ↦ (σ_low / 2) * ‖wBar S_w ε‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((hw_tend.norm).pow 2)
    have h2 : Tendsto (fun ε ↦ ⟪g_eps ε, wBar S_w ε⟫) (𝓝[<] 1) (𝓝 0) := by
      simpa using hg_tend.inner hw_tend
    simpa only [r_eps, add_zero] using h1.add h2
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  rcases ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₀ with ⟨hP₀_prob, hP₀_Lp, hP₀_mean, _⟩
  obtain ⟨hP₀_sq_int, hP₀_sq_val⟩ := integral_norm_sq_of_mem_meanCovAmbiguitySet hP₀
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at hP₀_sq_val
  let lb : ℝ → ℝ := fun ε ↦ (σ_low / 2) * S_w.trace + r_eps ε
  let ub : ℝ → ℝ := fun ε ↦ ε⁻¹ * ((σ_low / 2) * S_w.trace) +
    ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S_w).toEuclideanLin (q_eps ε)‖ +
    r_eps ε
  have hlb_tend : Tendsto lb (𝓝[<] 1) (𝓝 ((σ_low / 2) * S_w.trace)) := by
    simpa only [lb, add_zero] using tendsto_const_nhds.add hr_tend
  have hub_tend : Tendsto ub (𝓝[<] 1) (𝓝 ((σ_low / 2) * S_w.trace)) := by
    have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ((σ_low / 2) * S_w.trace)) (𝓝[<] 1)
        (𝓝 ((σ_low / 2) * S_w.trace)) := by
      have hid_inv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[<] 1) (𝓝 1) := by
        simpa using (tendsto_id.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using hid_inv.mul tendsto_const_nhds
    have hκ : Tendsto ChanceConstrained.cantelliReliabilityIndex (𝓝[<] 1) (𝓝 0) := by
      have hdiv : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / ε) 1 :=
        (continuous_const.sub continuous_id).continuousAt.div continuousAt_id one_ne_zero
      have hcont : ContinuousAt (fun ε : ℝ ↦ √((1 - ε) / ε)) 1 :=
        (Continuous.continuousAt (Continuous.sqrt continuous_id)).comp hdiv
      have hval : √((1 - (1 : ℝ)) / 1) = 0 := by norm_num
      rw [funext ChanceConstrained.cantelliReliabilityIndex_def]
      exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have hsqrt_q : Tendsto (fun ε ↦ ‖(CFC.sqrt S_w).toEuclideanLin (q_eps ε)‖) (𝓝[<] 1)
        (𝓝 ‖(CFC.sqrt S_w).toEuclideanLin (gradient h x₀)‖) :=
      (((CFC.sqrt S_w).toEuclideanLin.continuous_of_finiteDimensional.tendsto _).comp hq_tend).norm
    have hmid : Tendsto (fun ε ↦ ChanceConstrained.cantelliReliabilityIndex ε *
        ‖(CFC.sqrt S_w).toEuclideanLin (q_eps ε)‖) (𝓝[<] 1) (𝓝 0) := by
      simpa only [zero_mul] using hκ.mul hsqrt_q
    simpa only [ub, add_zero] using (hinv.add hmid).add hr_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend hub_tend ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    let L : EuclideanSpace ℝ (Fin n) → ℝ := generalQuadDev h S_w ε σ_low (xPlusBar f g S_w ε x u)
    have hL : HasQuadGrowth L := hasQuadGrowth_generalQuadDev _ _ _ _ _
    have hInt : Integrable L P₀ := integrable_of_hasQuadGrowth hL hP₀
    have hcvar_le : cvar P₀ ε L ≤ wcCVaR 0 S_w ε L := by
      rw [wcCVaR_eq_sSup_cvar hS hε hL]
      exact le_csSup (bddAbove_image_cvar_of_hasQuadGrowth 0 S_w hε hL) ⟨P₀, hP₀, rfl⟩
    have hint_eq : (∫ w, L w ∂P₀) = lb ε := by
      let f_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (σ_low / 2) * ‖w‖ ^ 2 - ⟪q_eps ε, w⟫
      have hexp : L = fun w ↦ f_diff w + r_eps ε := by
        ext w
        simpa only [L, f_diff, q_eps, r_eps, g_eps, add_assoc] using
          generalQuadDev_eq_expanded h S_w ε σ_low (xPlusBar f g S_w ε x u) w
      have hint_q : Integrable (fun w ↦ ⟪q_eps ε, w⟫) P₀ :=
        (toDual ℝ (EuclideanSpace ℝ (Fin n)) (q_eps ε)).integrable_comp
          (hP₀_Lp.integrable one_le_two)
      have hval_q : (∫ w, ⟪q_eps ε, w⟫ ∂P₀) = 0 := by
        simpa [hP₀_mean] using (toDual ℝ (EuclideanSpace ℝ (Fin n)) (q_eps ε)).integral_comp_comm
          (hP₀_Lp.integrable one_le_two)
      have hint_diff : Integrable f_diff P₀ := (hP₀_sq_int.const_mul (σ_low / 2)).sub hint_q
      have hval_diff : (∫ w, f_diff w ∂P₀) = (σ_low / 2) * S_w.trace := by
        dsimp only [f_diff]
        rw [integral_sub (f := fun w ↦ (σ_low / 2) * ‖w‖ ^ 2) (g := fun w ↦ ⟪q_eps ε, w⟫)
          (hP₀_sq_int.const_mul (σ_low / 2)) hint_q, integral_const_mul, hP₀_sq_val, hval_q,
          sub_zero]
      rw [hexp, integral_add (f := f_diff) (g := fun _ ↦ r_eps ε) hint_diff
        (integrable_const (r_eps ε)), hval_diff, integral_const, probReal_univ, one_smul]
    exact (hint_eq ▸ integral_le_cvar hε hInt).trans hcvar_le
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    let L_sq : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (σ_low / 2) * ‖w‖ ^ 2
    let L_lin : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ -⟪q_eps ε, w⟫
    have hL_sq : HasQuadGrowth L_sq := hasQuadGrowth_const_mul_norm_sq (σ_low / 2)
    have hL_lin : HasQuadGrowth L_lin := (hasQuadGrowth_inner (q_eps ε)).neg
    have hexp : (fun w ↦ -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
        (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) = fun w ↦ (L_sq + L_lin) w + r_eps ε := by
      ext w
      rw [neg_inner_add_norm_zDev_sq_eq f g h S_w ε σ_low x u w]
      dsimp [L_sq, L_lin, q_eps, r_eps, g_eps]; ring
    rw [hexp, wcCVaR_add_const hS hε (hL_sq.add hL_lin) (r_eps ε)]
    have hsub := wcCVaR_add_le (μ := 0) hS hε hL_sq hL_lin
    have hsq_le := wcCVaR_const_mul_norm_sq_le hS hε (div_nonneg hσ_nn (by norm_num : (0 : ℝ) ≤ 2))
    have hlin_eq : wcCVaR 0 S_w ε L_lin =
        ChanceConstrained.cantelliReliabilityIndex ε *
          ‖(CFC.sqrt S_w).toEuclideanLin (q_eps ε)‖ := by
      dsimp [L_lin]
      rw [wcCVaR_inner_neg_eq hS hε (q_eps ε), wcCVaR_inner_zero_eq hS hε (q_eps ε)]
    dsimp [ub, L_sq] at *; linarith

/-- **Risk-neutral $\varepsilon \to 1^-$ limit of the general safe set bound**: for
positive-semidefinite `S_w`, `C²` `h`, and `0 ≤ σ_low`, as `ε → 1⁻` the general worst-case
$\mathrm{CVaR}$ upper bound converges to `-h(f(x) + g(x) u) + (σ_low / 2) * Tr(S_w)`. -/
theorem tendsto_generalBound_nhdsWithin_one {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_diff : ContDiff ℝ 2 h)
    {σ_low : ℝ} (hσ_nn : 0 ≤ σ_low)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε ↦
        -h (xPlusBar f g S_w ε x u) +
          wcCVaR 0 S_w ε (fun w ↦
            -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
              (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2))
      (𝓝[<] 1)
      (𝓝 (-h (f x + (g x).toEuclideanLin u) + (σ_low / 2) * S_w.trace)) :=
  ((hh_diff.continuous.neg.tendsto _).comp (tendsto_xPlusBar_nhdsWithin_one f g S_w x u)).add
    (tendsto_wcCVaR_generalQuadDev_nhdsWithin_one f g hS hh_diff hσ_nn x u)

private lemma inner_symm_toEuclideanLin {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, E.toEuclideanLin b⟫ = ⟪E.toEuclideanLin a, b⟫ := by
  have hadj : Eᵀ.toEuclideanLin = LinearMap.adjoint E.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_left, ← hadj, hE.eq]

/-- Every ellipsoidal barrier `ellipsoidBarrier E r` is smooth (`ContDiff ℝ 2`). -/
theorem contDiff_ellipsoidBarrier {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ContDiff ℝ 2 (ellipsoidBarrier E r) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    E.toEuclideanLin.toContinuousLinearMap
  have heq : ellipsoidBarrier E r = fun x ↦ -⟪x, T x⟫ + r := by
    ext x; rw [ellipsoidBarrier_apply]; rfl
  rw [heq]; exact ((contDiff_id.inner ℝ T.contDiff).neg).add contDiff_const

private lemma hasFDerivAt_ellipsoidBarrier {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (ellipsoidBarrier E r)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (-(2 : ℝ) • E.toEuclideanLin y)) y := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    E.toEuclideanLin.toContinuousLinearMap
  have heq : ellipsoidBarrier E r = fun x ↦ -⟪x, T x⟫ + r := by
    ext x; rw [ellipsoidBarrier_apply]; rfl
  rw [heq]
  refine ((((hasFDerivAt_id y).inner ℝ (T.hasFDerivAt (x := y))).neg).add_const r).congr_fderiv ?_
  ext v
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  have h1 : ⟪y, T v⟫ = ⟪E.toEuclideanLin y, v⟫ := inner_symm_toEuclideanLin hE y v
  have h2 : ⟪v, T y⟫ = ⟪E.toEuclideanLin y, v⟫ := (real_inner_comm v (E.toEuclideanLin y)).symm
  linarith

/-- Gradient of `ellipsoidBarrier E r` for symmetric `E`:
`gradient (ellipsoidBarrier E r) y = -(2 : ℝ) • E.toEuclideanLin y`. -/
theorem gradient_ellipsoidBarrier {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (ellipsoidBarrier E r) y = -(2 : ℝ) • E.toEuclideanLin y :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_ellipsoidBarrier hE r y)).gradient

/-- Second Fréchet derivative of `ellipsoidBarrier E r` for symmetric `E`:
`fderiv ℝ (fderiv ℝ (ellipsoidBarrier E r)) y v w = -2 * ⟪E.toEuclideanLin v, w⟫`. -/
theorem fderiv_two_ellipsoidBarrier_apply {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (r : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (ellipsoidBarrier E r)) y v w = -2 * ⟪E.toEuclideanLin v, w⟫ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    E.toEuclideanLin.toContinuousLinearMap
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (-(2 : ℝ)) • ((toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp T)
  have hf1 : fderiv ℝ (ellipsoidBarrier E r) = D := by
    ext z u; rw [(hasFDerivAt_ellipsoidBarrier hE r z).fderiv]; simp [D, T]
  rw [hf1, D.fderiv]; simp [D, T]

/-- When `E` is positive semidefinite, `ellipsoidBarrier E r` is concave on `Set.univ`. -/
theorem concaveOn_ellipsoidBarrier {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosSemidef) (r : ℝ) :
    ConcaveOn ℝ Set.univ (ellipsoidBarrier E r) := by
  have hsymm : E.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE.isHermitian
  have hpsd : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪z, E.toEuclideanLin z⟫ := fun z ↦ by
    have hdot : ⟪z, E.toEuclideanLin z⟫ = star z.ofLp ⬝ᵥ (E *ᵥ z.ofLp) := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hdot]; exact hE.dotProduct_mulVec_nonneg z.ofLp
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [ellipsoidBarrier_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith [hab]
  have hexp : a * ⟪x₁, E.toEuclideanLin x₁⟫ + b * ⟪x₂, E.toEuclideanLin x₂⟫ -
      ⟪a • x₁ + b • x₂, E.toEuclideanLin (a • x₁ + b • x₂)⟫ =
      a * b * ⟪x₁ - x₂, E.toEuclideanLin (x₁ - x₂)⟫ := by
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [inner_symm_toEuclideanLin hsymm x₂ x₁, real_inner_comm (E.toEuclideanLin x₂) x₁, hb_eq]
    ring
  have hnn : 0 ≤ a * b * ⟪x₁ - x₂, E.toEuclideanLin (x₁ - x₂)⟫ :=
    mul_nonneg (mul_nonneg ha hb) (hpsd (x₁ - x₂))
  have hr_sum : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

/-- Global Hessian lower bound for `ellipsoidBarrier E r` with symmetric `E` and
`σ_low = 2 * ‖E.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem hessian_lower_ellipsoidBarrier {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (r : ℝ) (y v : EuclideanSpace ℝ (Fin n)) :
    -(2 * ‖E.toEuclideanLin.toContinuousLinearMap‖) * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (ellipsoidBarrier E r)) y v v := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    E.toEuclideanLin.toContinuousLinearMap
  rw [fderiv_two_ellipsoidBarrier_apply hE r y v v]
  have hle : ⟪T v, v⟫ ≤ ‖T‖ * ‖v‖ ^ 2 := calc
    ⟪T v, v⟫ ≤ |⟪T v, v⟫| := le_abs_self _
    _ ≤ ‖T v‖ * ‖v‖ := abs_real_inner_le_norm (T v) v
    _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
    _ = ‖T‖ * ‖v‖ ^ 2 := by ring
  dsimp [T] at hle; linarith

/-- **Tightness of the general safe set worst-case $\mathrm{CVaR}$ bound**: for the isotropic
quadratic barrier `h = ellipsoidBarrier ((σ_low / 2) • 1) r`, `wcCVaR_neg_general_le` holds with
exact equality for all `(x, u)`. -/
theorem wcCVaR_neg_ellipsoidBarrier_smul_one_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (σ_low r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    let h := ellipsoidBarrier ((σ_low / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) r
    wcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) =
      -h (xPlusBar f g S_w ε x u) +
        wcCVaR 0 S_w ε (fun w ↦
          -⟪gradient h (xPlusBar f g S_w ε x u), zDev S_w ε w⟫ +
            (σ_low / 2) * ‖zDev S_w ε w‖ ^ 2) := by
  intro h
  let E : Matrix (Fin n) (Fin n) ℝ := (σ_low / 2) • 1
  have hE_symm : E.IsSymm := Matrix.isSymm_one.smul (σ_low / 2)
  let x_bar : EuclideanSpace ℝ (Fin n) := xPlusBar f g S_w ε x u
  have hpt : (fun w ↦ -h (controlAffineStep f g x u w)) =
      fun w ↦ generalQuadDev h S_w ε σ_low x_bar w + (-h x_bar) := by
    ext w
    have hgrad : gradient h x_bar = -(σ_low • x_bar) := by
      have hlin : E.toEuclideanLin x_bar = (σ_low / 2) • x_bar := by ext i; simp [E]
      rw [gradient_ellipsoidBarrier hE_symm r x_bar, hlin]; module
    rw [controlAffineStep_eq_xPlusBar_add_zDev f g S_w ε x u w, generalQuadDev_apply]
    dsimp only [h, x_bar]
    rw [ellipsoidBarrier_apply, ellipsoidBarrier_apply, inner_smul_one_toEuclideanLin,
      inner_smul_one_toEuclideanLin, hgrad, norm_add_sq_real, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real]
    ring
  rw [hpt, wcCVaR_add_const hS hε (hasQuadGrowth_generalQuadDev h S_w ε σ_low x_bar) (-h x_bar),
    add_comm]
  rfl

end LimitAndWitnesses

end Papers.arxiv_2308_14265
