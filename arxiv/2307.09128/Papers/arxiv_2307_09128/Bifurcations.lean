module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_09128.Defs
public import Papers.arxiv_2307_09128.Equilibria
public import Papers.arxiv_2307_09128.Responses
public import Papers.arxiv_2307_09128.Stability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Temporal Bifurcations: Saddle-Node, Transcritical, Hopf Criterion, and Smooth Branch

This module formalizes Section 4 (`\label{TempBif}`, lines 201-271) of `arXiv:2307.09128`,
together with reusable `x`-parametric interior equilibrium branch functions and inverse-derivative
transfer lemmas:
- Parametric derivative of `hpFieldParam` and exact second Fréchet derivatives of `hpField`.
- Smooth `x`-parametric interior branch `(branchD2 f₁ f₂, branchY f₁, branchZ f₁ f₂ d₁)`,
  characteristic coefficients `branchP₂`, `branchP₁`, `branchP₀`, `branchDelta`, strict
  anti-monotonicity of `branchD2` on `[xS, 1]`, inverse `branchX`, and `deriv_comp_local_inv`.
- Section 4.1 (lines 210-233): saddle-node zero-eigenvalue simplicity, right/left null vectors,
  Sotomayor parametric and quadratic transversality conditions (strictly negative via `PerCapitaHyp`
  condition (c)), and the exact `C²` fold curve `x ↦ (d₂(x), y(x), z(x))`.
- Section 4.2 (lines 235-258): transcritical rank-2 Jacobian, simple zero eigenvalue, explicit
  disproof of the literal `V₂` denominator typo (`f₁'(x_b)` vs `f₁(x_b)`) with a rational
  Holling II witness, null vectors for the repaired `V`, Sotomayor transversality conditions, and
  topological bifurcation via `Bifurcation.IsBifurcationPointAlong.of_curve`.
- Section 4.3 (lines 262-271): Liu's Hopf criterion (`liuDelta`, `liuCriterion`), spectral
  equivalence via `Polynomial.exists_purelyImaginary_root_of_cubic_hopf`, eigenvalue real-part
  transversality formula, non-Hopf property along `E_⋆`, positivity of `P₀` along `E_•`, and
  `a₂₂ = z_* (f₂(y_*)/y_* - f₂'(y_*)) > 0`.

## Main declarations

- `Papers.«arxiv-2307.09128».branchY`, `branchD2`, `branchZ`, `branchX`, `branchP₂`, `branchP₁`,
  `branchP₀`, `branchDelta`, `hasDerivAt_branchY`, `hasDerivAt_branchD2`, `strictAntiOn_branchD2`,
  `deriv_comp_local_inv`
- `Papers.«arxiv-2307.09128».saddleNodeRightVec`, `saddleNodeLeftVec`, `saddleNode_a11_eq_zero`,
  `saddleNode_charpoly`, `saddleNode_det_eq_zero`, `saddleNode_simple_zero_eigenvalue`,
  `saddleNode_mulVec_right`, `saddleNode_transpose_mulVec_left`,
  `saddleNode_param_deriv_transversality`, `saddleNode_second_deriv_transversality`,
  `saddleNode_fold_curve`
- `Papers.«arxiv-2307.09128».transcriticalRightVecLiteral`, `transcriticalRightVec`,
  `transcriticalLeftVec`, `transcritical_rank_two`, `transcritical_simple_zero_eigenvalue`,
  `not_mem_ker_transcriticalRightVecLiteral`, `not_mem_ker_transcriticalRightVecLiteral_witness`,
  `transcritical_mulVec_right`, `transcritical_transpose_mulVec_left`,
  `transcritical_param_deriv_zero`, `transcritical_mixed_deriv_transversality`,
  `transcritical_second_deriv_transversality`, `isBifurcationPointAlong_transcritical`
- `Papers.«arxiv-2307.09128».liuDelta`, `liuCriterion`, `liu_spectrum_iff`, `liu_spectrum_roots`,
  `liu_transversality_deriv_re`, `not_liuCriterion_E_star`, `interiorP₀_pos_E_bullet`,
  `perCapita_sub_deriv_pos`, `a22_E_star_eq`

## Source correspondence

- `Arxiv_submission.tex` (`\label{TempBif}`, lines 201-271).

## Formalization notes

- Lines 248 and 257 contain a typographical denominator `f₁'(x_b^T)` instead of `f₁(x_b^T)` in the
  second component of the transcritical right null vector `V`; disproved in
  `not_mem_ker_transcriticalRightVecLiteral` and repaired in `transcriticalRightVec` and
  `transcritical_second_deriv_transversality`. Line 256 omits the `d₂` subscript on `DF_{d₂}`.
- Line 231 writes `-2 - f₁''(x_*^S) y_*^S ≠ 0` without proving nonvanishing; we prove
  `-2 - f₁''(x_*^S) y_*^S = -x_*^S y_*^S f̃₁''(x_*^S) < 0` using `PerCapitaHyp` condition (c).
- Lines 271-275 Hopf derivative/count claims are refuted separately in `HopfRefutations`.
-/

public section

open Filter Polynomial Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2307_09128

/-! ### 1. Parametric and Second Derivatives of `hpField` -/

private lemma hasDerivAt_hpFieldParam_fst (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    HasDerivAt (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) ![0, 0, -p 2] d₂ := by
  let c : Fin 3 → ℝ :=
    ![p 0 - p 0 ^ 2 - f₁ (p 0) * p 1, f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2, f₂ (p 1) * p 2]
  have hfun : (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) = fun d ↦ c + d • ![0, 0, -p 2] := by
    ext d i
    fin_cases i <;> simp [c, hpFieldParam_apply, sub_eq_add_neg]
  rw [hfun]
  have hadd := (hasDerivAt_const d₂ c).fun_add
    ((hasDerivAt_id d₂).smul_const (![0, 0, -p 2] : Fin 3 → ℝ))
  exact hadd.congr_deriv (by simp)

/-- Exact parameter derivative `∂_{d₂} F(p; d₂) = ![0, 0, -p 2]`. -/
theorem deriv_hpFieldParam (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) d₂ = ![0, 0, -p 2] :=
  (hasDerivAt_hpFieldParam_fst f₁ f₂ d₁ d₂ p).deriv

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))

/-- Iterated directional derivative `D_q (DF(q) V)(p) V` agrees with the bilinear evaluation
`D²F(p)(V, V)` whenever `f₁` and `f₂` are `C²` at `p 0` and `p 1`. -/
theorem secondFDeriv_hpField_eq {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {p V : Fin 3 → ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ (p 0)) (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) :
    fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p V =
      fderiv ℝ (fderiv ℝ (hpField f₁ f₂ d₁ d₂)) p V V := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (hpField f₁ f₂ d₁ d₂)) p :=
    ((contDiffAt_hpField hf₁ hf₂).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const V)]
  simp

private lemma secondFDeriv_hpField_coords {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {p V : Fin 3 → ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ (p 0)) (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) :
    (fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p V) 0 =
      -2 * V 0 ^ 2 - 2 * deriv f₁ (p 0) * V 0 * V 1 - p 1 * deriv (deriv f₁) (p 0) * V 0 ^ 2 ∧
    (fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p V) 2 =
      2 * deriv f₂ (p 1) * V 1 * V 2 + p 2 * deriv (deriv f₂) (p 1) * V 1 ^ 2 := by
  let π0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let π1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let π2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hev1 : ∀ᶠ q : Fin 3 → ℝ in 𝓝 p, DifferentiableAt ℝ f₁ (q 0) :=
    ((continuous_apply 0).continuousAt.eventually (hf₁.eventually (by simp))).mono fun _ h ↦
      h.differentiableAt (by norm_num)
  have hev2 : ∀ᶠ q : Fin 3 → ℝ in 𝓝 p, DifferentiableAt ℝ f₂ (q 1) :=
    ((continuous_apply 1).continuousAt.eventually (hf₂.eventually (by simp))).mono fun _ h ↦
      h.differentiableAt (by norm_num)
  have hev : (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) =ᶠ[𝓝 p]
      fun q ↦ hpJacobian f₁ f₂ d₁ d₂ q *ᵥ V := by
    filter_upwards [hev1, hev2] with q hq1 hq2
    rw [(hasFDerivAt_hpField_of_differentiableAt hq1 hq2).fderiv]; rfl
  have hdG : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p :=
    (((contDiffAt_hpField hf₁ hf₂).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const V)
  have h0d := π0.hasFDerivAt (x := p)
  have h1d := π1.hasFDerivAt (x := p)
  have h2d := π2.hasFDerivAt (x := p)
  have hf1d := (hf₁.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt p h0d
  have hf1'd := (differentiableAt_deriv_of_contDiffAt_two hf₁).hasDerivAt.comp_hasFDerivAt p h0d
  have hf2d := (hf₂.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt p h1d
  have hf2'd := (differentiableAt_deriv_of_contDiffAt_two hf₂).hasDerivAt.comp_hasFDerivAt p h1d
  have hcomp0 := ((((hasFDerivAt_const (1 : ℝ) p).sub (h0d.const_mul 2)).sub
    (h1d.mul hf1'd)).mul_const (V 0)).add (hf1d.neg.mul_const (V 1))
  have hcomp2 := ((h2d.mul hf2'd).mul_const (V 1)).add
    ((hf2d.sub (hasFDerivAt_const d₂ p)).mul_const (V 2))
  have hev0 : (fun q ↦ (fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) 0) =ᶠ[𝓝 p]
      fun q ↦ (1 - 2 * q 0 - q 1 * deriv f₁ (q 0)) * V 0 + (-f₁ (q 0)) * V 1 :=
    hev.mono fun q hq ↦ by
      dsimp only at hq ⊢
      rw [congrFun hq 0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hpJacobian_apply]
  have hev2' : (fun q ↦ (fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) 2) =ᶠ[𝓝 p]
      fun q ↦ (q 2 * deriv f₂ (q 1)) * V 1 + (f₂ (q 1) - d₂) * V 2 :=
    hev.mono fun q hq ↦ by
      dsimp only at hq ⊢
      rw [congrFun hq 2]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hpJacobian_apply]
  have hcomp0' : HasFDerivAt
      (fun q ↦ (1 - 2 * q 0 - q 1 * deriv f₁ (q 0)) * V 0 + (-f₁ (q 0)) * V 1) _ p :=
    hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [π0, π1])
  have hcomp2' : HasFDerivAt
      (fun q ↦ (q 2 * deriv f₂ (q 1)) * V 1 + (f₂ (q 1) - d₂) * V 2) _ p :=
    hcomp2.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [π1, π2])
  have hfd0 : (fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p V) 0 =
      fderiv ℝ (fun q ↦ (fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) 0) p V :=
    (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L V)
      (π0.hasFDerivAt.comp p hdG.hasFDerivAt).fderiv).symm
  have hfd2 : (fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) p V) 2 =
      fderiv ℝ (fun q ↦ (fderiv ℝ (hpField f₁ f₂ d₁ d₂) q V) 2) p V :=
    (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L V)
      (π2.hasFDerivAt.comp p hdG.hasFDerivAt).fderiv).symm
  refine ⟨?_, ?_⟩
  · rw [hfd0, hev0.fderiv_eq, hcomp0'.fderiv]; simp [π0, π1]; ring
  · rw [hfd2, hev2'.fderiv_eq, hcomp2'.fderiv]; simp [π1, π2]; ring

/-! ### 2. Smooth `x`-Parametric Equilibrium Branch -/

/-- The `y`-coordinate `(1 - x) / f̃₁(x)` along the `x`-parametric interior branch. -/
noncomputable def branchY (f₁ : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x) / perCapita f₁ x
lemma branchY_def (f₁ : ℝ → ℝ) (x : ℝ) : branchY f₁ x = (1 - x) / perCapita f₁ x := by rfl
@[simp] lemma branchY_apply (f₁ : ℝ → ℝ) (x : ℝ) :
    branchY f₁ x = (1 - x) / perCapita f₁ x := by rfl

/-- The parameter `d₂ = f₂(branchY f₁ x)` along the `x`-parametric interior branch. -/
noncomputable def branchD2 (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ := f₂ (branchY f₁ x)
lemma branchD2_def (f₁ f₂ : ℝ → ℝ) (x : ℝ) : branchD2 f₁ f₂ x = f₂ (branchY f₁ x) := by rfl
/-- Evaluation of `branchD2`. -/
lemma branchD2_apply (f₁ f₂ : ℝ → ℝ) (x : ℝ) : branchD2 f₁ f₂ x = f₂ (branchY f₁ x) := by rfl

/-- The `z`-coordinate `(f₁(x) - d₁) / f̃₂(branchY f₁ x)` along the `x`-parametric branch. -/
noncomputable def branchZ (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) : ℝ :=
  (f₁ x - d₁) / perCapita f₂ (branchY f₁ x)
lemma branchZ_def (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchZ f₁ f₂ d₁ x = (f₁ x - d₁) / perCapita f₂ (branchY f₁ x) := by rfl
/-- Evaluation of `branchZ`. -/
lemma branchZ_apply (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchZ f₁ f₂ d₁ x = (f₁ x - d₁) / perCapita f₂ (branchY f₁ x) := by rfl

lemma branchY_pos {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < branchY f₁ x := div_pos (by linarith) (hp₁.pos_of_nonneg hx0)

lemma branchY_nonneg {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ branchY f₁ x := div_nonneg (by linarith) (hp₁.pos_of_nonneg hx0).le

lemma branchY_one (f₁ : ℝ → ℝ) : branchY f₁ 1 = 0 := by simp
lemma branchD2_one {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) : branchD2 f₁ f₂ 1 = 0 := by
  simp [branchD2_def, hf₂]

lemma branchD2_pos {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < branchD2 f₁ f₂ x := hf₂.pos_of_pos (branchY_pos hp₁ hx0 hx1)

lemma branchZ_pos {f₁ f₂ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd₁ : d₁ < f₁ x) : 0 < branchZ f₁ f₂ d₁ x :=
  div_pos (by linarith) (hp₂.pos_of_nonneg (branchY_nonneg hp₁ hx0 hx1))

/-- Every point on the `x`-parametric branch solves `hpField = 0` when per-capita denominators
are nonzero. -/
theorem hpField_branch_eq_zero {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) {d₁ x : ℝ}
    (hpc₁ : perCapita f₁ x ≠ 0) (hpc₂ : perCapita f₂ (branchY f₁ x) ≠ 0) :
    hpField f₁ f₂ d₁ (branchD2 f₁ f₂ x) ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x] = 0 := by
  rw [hpField_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_perCapita_eq f₁ hf₁ x, branchY_def]; field_simp [hpc₁]; ring
  · rw [← mul_perCapita_eq f₂ hf₂ (branchY f₁ x), branchZ_def]; field_simp [hpc₂]; ring
  · rw [branchD2_def]; ring

/-- On `x ∈ (0, 1)` with `d₁ < f₁ x`, the `x`-parametric branch lies in `interiorOctant` and is a
feasible equilibrium at `d₂ = branchD2 f₁ f₂ x`. -/
theorem branch_mem_interiorOctant {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    (hp₁ : PerCapitaHyp f₁) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ} (hx : x ∈ Ioo 0 1)
    (hd₁ : d₁ < f₁ x) :
    ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x] ∈ interiorOctant ∧
      feasibleEquilibrium f₁ f₂ d₁ (branchD2 f₁ f₂ x) ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x] := by
  have hy := branchY_pos hp₁ hx.1.le hx.2
  have hz := branchZ_pos hp₁ hp₂ hx.1.le hx.2.le hd₁
  have hmem : ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x] ∈ interiorOctant := by
    rw [mem_interiorOctant_iff]; exact ⟨hx.1, hy, hz⟩
  refine ⟨hmem, ?_⟩
  rw [feasibleEquilibrium_iff]
  exact ⟨interiorOctant_subset_feasibleOctant hmem,
    hpField_branch_eq_zero hf₁ hf₂ (hp₁.pos_of_nonneg hx.1.le).ne' (hp₂.pos_of_nonneg hy.le).ne'⟩

/-- Exact derivative of `branchY f₁` for `x ≥ 0`. -/
theorem hasDerivAt_branchY {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (branchY f₁)
      ((-perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x) / perCapita f₁ x ^ 2) x := by
  rw [funext (branchY_def f₁)]
  have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by simp)
  exact (h1x.div (hp₁.differentiableAt hx).hasDerivAt (hp₁.pos_of_nonneg hx).ne').congr_deriv
    (by ring)

/-- Algebraic factorization `y'(x) = -(1 + y(x) f̃₁'(x)) / f̃₁(x)` for `x ≥ 0`. -/
theorem deriv_branchY_eq {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {x : ℝ} (hx : 0 ≤ x) :
    deriv (branchY f₁) x = -(1 + branchY f₁ x * deriv (perCapita f₁) x) / perCapita f₁ x := by
  rw [(hasDerivAt_branchY hp₁ hx).deriv, branchY_def]
  field_simp [(hp₁.pos_of_nonneg hx).ne']; ring

/-- Exact derivative of `branchD2 f₁ f₂` for `x ∈ [0, 1]`. -/
theorem hasDerivAt_branchD2 {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (branchD2 f₁ f₂)
      (deriv f₂ (branchY f₁ x) *
        ((-perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x) / perCapita f₁ x ^ 2)) x := by
  rw [funext (branchD2_def f₁ f₂)]
  exact (hf₂.differentiableAt (branchY_nonneg hp₁ hx0 hx1)).hasDerivAt.comp x
    (hasDerivAt_branchY hp₁ hx0)

lemma contDiffAt_branchY {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ 2 (branchY f₁) x := by
  rw [funext (branchY_def f₁)]
  exact ((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_id).div
    (hp₁.contDiffAt_two x hx) (hp₁.pos_of_nonneg hx).ne'

lemma contDiffAt_branchD2 {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ContDiffAt ℝ 2 (branchD2 f₁ f₂) x := by
  rw [funext (branchD2_def f₁ f₂)]
  exact (hf₂.contDiffAt_two _ (branchY_nonneg hp₁ hx0 hx1)).comp x (contDiffAt_branchY hp₁ hx0)

lemma contDiffAt_branchZ {f₁ f₂ : ℝ → ℝ} {f₁Inf : ℝ} (hf₁ : FunctionalResponseHyp f₁ f₁Inf)
    (hp₁ : PerCapitaHyp f₁) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ContDiffAt ℝ 2 (branchZ f₁ f₂ d₁) x := by
  rw [funext (branchZ_def f₁ f₂ d₁)]
  have hy := branchY_nonneg hp₁ hx0 hx1
  exact ((hf₁.contDiffAt_two x hx0).sub (contDiffAt_const (c := d₁))).div
    ((hp₂.contDiffAt_two _ hy).comp x (contDiffAt_branchY hp₁ hx0)) (hp₂.pos_of_nonneg hy).ne'

private lemma saddleNode_numerator_strictAntiOn {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) :
    StrictAntiOn (fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x) (Icc 0 1) := by
  let G : ℝ → ℝ := fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x
  have hG_deriv : ∀ x ≥ (0 : ℝ), HasDerivAt G (-(1 - x) * deriv (deriv (perCapita f₁)) x) x := by
    intro x hx
    have h1 := (hp₁.differentiableAt hx).hasDerivAt.neg
    have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by simp)
    have h2 := h1x.mul
      (differentiableAt_deriv_of_contDiffAt_two (hp₁.contDiffAt_two x hx)).hasDerivAt
    exact (h1.sub h2).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun x hx ↦ (hG_deriv x hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hG_deriv x hx.1.le).deriv]
  have h2pos := hp₁.second_deriv_pos x hx.1.le
  have h1x : 0 < 1 - x := by linarith [hx.2]
  nlinarith

private lemma saddleNode_numerator_eq_zero {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {xS : ℝ}
    (hxS : 0 ≤ xS) (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) :
    -perCapita f₁ xS - (1 - xS) * deriv (perCapita f₁) xS = 0 := by
  rw [branchY_def] at htanS
  field_simp [(hp₁.pos_of_nonneg hxS).ne'] at htanS
  linarith

/-- Along `(xS, 1)`, `branchY f₁` has strictly negative derivative. -/
theorem deriv_branchY_neg_of_mem_Ioo {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {xS : ℝ}
    (hxS0 : 0 ≤ xS) (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) {x : ℝ}
    (hx : x ∈ Ioo xS 1) : deriv (branchY f₁) x < 0 := by
  have hx0 : 0 ≤ x := hxS0.trans hx.1.le
  have hnum_lt : -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x < 0 := by
    rw [← saddleNode_numerator_eq_zero hp₁ hxS0 htanS]
    exact saddleNode_numerator_strictAntiOn hp₁ ⟨hxS0, (hx.1.trans hx.2).le⟩ ⟨hx0, hx.2.le⟩ hx.1
  rw [(hasDerivAt_branchY hp₁ hx0).deriv]
  exact div_neg_of_neg_of_pos hnum_lt (sq_pos_of_pos (hp₁.pos_of_nonneg hx0))

/-- Along `(xS, 1)`, `branchD2 f₁ f₂` has strictly negative derivative. -/
theorem deriv_branchD2_neg_of_mem_Ioo {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS : ℝ} (hxS0 : 0 ≤ xS)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) {x : ℝ} (hx : x ∈ Ioo xS 1) :
    deriv (branchD2 f₁ f₂) x < 0 := by
  have hx0 : 0 ≤ x := hxS0.trans hx.1.le
  rw [(hasDerivAt_branchD2 hp₁ hf₂ hx0 hx.2.le).deriv, ← (hasDerivAt_branchY hp₁ hx0).deriv]
  exact mul_neg_of_pos_of_neg (hf₂.deriv_pos _ (branchY_nonneg hp₁ hx0 hx.2.le))
    (deriv_branchY_neg_of_mem_Ioo hp₁ hxS0 htanS hx)

/-- `branchD2 f₁ f₂` is strictly decreasing on `[xS, 1]` at a saddle-node threshold `xS`. -/
theorem strictAntiOn_branchD2 {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS : ℝ} (hxS0 : 0 ≤ xS)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) :
    StrictAntiOn (branchD2 f₁ f₂) (Icc xS 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc xS 1)
    (fun x hx ↦
      (hasDerivAt_branchD2 hp₁ hf₂ (hxS0.trans hx.1) hx.2).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_branchD2_neg_of_mem_Ioo hp₁ hf₂ hxS0 htanS hx

/-! ### 3. Section 4.1: Saddle-Node Bifurcation -/

/-- Right null vector `V` of `J_{E_*^S}` (`Arxiv_submission.tex:221-225`). -/
noncomputable def saddleNodeRightVec (f₁ f₂ : ℝ → ℝ) (xS yS : ℝ) : Fin 3 → ℝ :=
  ![1, 0, yS * deriv f₁ xS / f₂ yS]
lemma saddleNodeRightVec_def (f₁ f₂ : ℝ → ℝ) (xS yS : ℝ) :
    saddleNodeRightVec f₁ f₂ xS yS = ![1, 0, yS * deriv f₁ xS / f₂ yS] := by rfl
lemma saddleNodeRightVec_apply (f₁ f₂ : ℝ → ℝ) (xS yS : ℝ) (i : Fin 3) :
    saddleNodeRightVec f₁ f₂ xS yS i = ![1, 0, yS * deriv f₁ xS / f₂ yS] i := by rfl

/-- Left null vector `W` of `J_{E_*^S}` (`Arxiv_submission.tex:225-229`). -/
noncomputable def saddleNodeLeftVec (f₁ f₂ : ℝ → ℝ) (xS yS zS : ℝ) : Fin 3 → ℝ :=
  ![1, 0, f₁ xS / (zS * deriv f₂ yS)]
lemma saddleNodeLeftVec_def (f₁ f₂ : ℝ → ℝ) (xS yS zS : ℝ) :
    saddleNodeLeftVec f₁ f₂ xS yS zS = ![1, 0, f₁ xS / (zS * deriv f₂ yS)] := by rfl
lemma saddleNodeLeftVec_apply (f₁ f₂ : ℝ → ℝ) (xS yS zS : ℝ) (i : Fin 3) :
    saddleNodeLeftVec f₁ f₂ xS yS zS i = ![1, 0, f₁ xS / (zS * deriv f₂ yS)] i := by rfl

/-- At `yS * f̃₁'(xS) = -1` and `1 - xS = yS * f̃₁(xS)`, the `(1,1)` Jacobian entry vanishes
(`Arxiv_submission.tex:221`). -/
theorem saddleNode_a11_eq_zero {f₁ : ℝ → ℝ} {xS yS : ℝ} (hf₁_diff : DifferentiableAt ℝ f₁ xS)
    (hxS : 0 < xS) (hroot : 1 - xS = yS * perCapita f₁ xS)
    (htan : yS * deriv (perCapita f₁) xS = -1) : 1 - 2 * xS - yS * deriv f₁ xS = 0 := by
  have hev : perCapita f₁ =ᶠ[𝓝 xS] fun t ↦ f₁ t / t :=
    eventually_of_mem (Ioi_mem_nhds hxS) fun t ht ↦ perCapita_of_ne_zero f₁ ht.ne'
  have hpc' : deriv (perCapita f₁) xS = (deriv f₁ xS * xS - f₁ xS) / xS ^ 2 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 xS := hasDerivAt_id xS
    rw [hev.deriv_eq, (hf₁_diff.hasDerivAt.fun_div hid hxS.ne').deriv, mul_one]
  rw [perCapita_of_ne_zero f₁ hxS.ne'] at hroot
  have h1 : yS * f₁ xS = xS * (1 - xS) := by field_simp [hxS.ne'] at hroot; linarith
  have h2 : yS * (deriv f₁ xS * xS - f₁ xS) = -xS ^ 2 := by
    rw [hpc'] at htan; field_simp [hxS.ne'] at htan; linarith
  exact (mul_eq_zero.mp (by linear_combination -h1 - h2 :
    xS * (1 - 2 * xS - yS * deriv f₁ xS) = 0)).resolve_left hxS.ne'

/-- Factored characteristic polynomial of `J_{E_*^S}` (`Arxiv_submission.tex:221`). -/
theorem saddleNode_charpoly {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xS yS zS : ℝ}
    (ha11 : 1 - 2 * xS - yS * deriv f₁ xS = 0) (hf₂ : f₂ yS = d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS]).charpoly =
      X * (X ^ 2 - C (f₁ xS - d₁ - zS * deriv f₂ yS) * X +
        C (yS * deriv f₁ xS * f₁ xS + zS * f₂ yS * deriv f₂ yS)) := by
  rw [charpoly_hpJacobian_interior hf₂, interiorP₂_apply, interiorP₁_apply, interiorP₀_apply,
    ha11, hf₂]
  simp only [zero_add, zero_mul, mul_zero, C_0, add_zero, map_add, map_sub, map_neg]
  ring

/-- Determinant of `J_{E_*^S}` is zero (`Arxiv_submission.tex:221`). -/
theorem saddleNode_det_eq_zero {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xS yS zS : ℝ}
    (ha11 : 1 - 2 * xS - yS * deriv f₁ xS = 0) (hf₂ : f₂ yS = d₂) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS]).det = 0 := by
  rw [det_hpJacobian_interior hf₂, interiorP₀_apply, ha11, mul_zero, neg_zero]

/-- Simple zero eigenvalue at `E_*^S`: `charpoly(0) = 0` and
`charpoly'(0) = yS * f₁'(xS) * f₁(xS) + zS * f₂(yS) * f₂'(yS) > 0`. -/
theorem saddleNode_simple_zero_eigenvalue {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xS yS zS : ℝ}
    (ha11 : 1 - 2 * xS - yS * deriv f₁ xS = 0) (hf₂ : f₂ yS = d₂) (hyS : 0 < yS) (hzS : 0 < zS)
    (hf₁_pos : 0 < f₁ xS) (hf₂_pos : 0 < f₂ yS) (hf₁'_pos : 0 < deriv f₁ xS)
    (hf₂'_pos : 0 < deriv f₂ yS) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS]).charpoly.eval 0 = 0 ∧
      (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS]).charpoly.derivative.eval 0 =
        yS * deriv f₁ xS * f₁ xS + zS * f₂ yS * deriv f₂ yS ∧
      0 < (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS]).charpoly.derivative.eval 0 := by
  rw [saddleNode_charpoly ha11 hf₂]
  have hd : (X * (X ^ 2 - C (f₁ xS - d₁ - zS * deriv f₂ yS) * X +
      C (yS * deriv f₁ xS * f₁ xS + zS * f₂ yS * deriv f₂ yS))).derivative.eval 0 =
      yS * deriv f₁ xS * f₁ xS + zS * f₂ yS * deriv f₂ yS := by
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
      eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_C]
    ring
  exact ⟨by simp, hd, by rw [hd]; positivity⟩

/-- Right null vector relation `J_{E_*^S} *ᵥ V = 0` (`Arxiv_submission.tex:221-225`). -/
theorem saddleNode_mulVec_right {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xS yS zS : ℝ}
    (ha11 : 1 - 2 * xS - yS * deriv f₁ xS = 0) (hf₂ : f₂ yS = d₂) (hf₂_ne : f₂ yS ≠ 0) :
    hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS] *ᵥ saddleNodeRightVec f₁ f₂ xS yS = 0 := by
  rw [hpJacobian_interior hf₂]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, saddleNodeRightVec_apply, ha11, hf₂]
  field_simp [hf₂ ▸ hf₂_ne]; ring

/-- Left null vector relation `(J_{E_*^S})ᵀ *ᵥ W = 0` (`Arxiv_submission.tex:225-229`). -/
theorem saddleNode_transpose_mulVec_left {f₁ f₂ : ℝ → ℝ} {d₁ d₂ xS yS zS : ℝ}
    (ha11 : 1 - 2 * xS - yS * deriv f₁ xS = 0) (hf₂ : f₂ yS = d₂) (hzS : zS ≠ 0)
    (hf₂' : deriv f₂ yS ≠ 0) :
    (hpJacobian f₁ f₂ d₁ d₂ ![xS, yS, zS])ᵀ *ᵥ saddleNodeLeftVec f₁ f₂ xS yS zS = 0 := by
  rw [hpJacobian_interior hf₂]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      saddleNodeLeftVec_apply, ha11]
  field_simp [hzS, hf₂']; ring

/-- Sotomayor parameter-derivative transversality at `E_*^S`:
`W ⬝ᵥ ∂_{d₂} F(E_*^S; d₂^S) = -f₁(xS) / f₂'(yS) ≠ 0` (`Arxiv_submission.tex:230`). -/
theorem saddleNode_param_deriv_transversality {f₁ f₂ : ℝ → ℝ} {d₁ d₂S xS yS zS : ℝ}
    (hzS : zS ≠ 0) (hf₁_ne : f₁ xS ≠ 0) (hf₂'_ne : deriv f₂ yS ≠ 0) :
    saddleNodeLeftVec f₁ f₂ xS yS zS ⬝ᵥ
        deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, ![xS, yS, zS])) d₂S =
      -f₁ xS / deriv f₂ yS ∧
    saddleNodeLeftVec f₁ f₂ xS yS zS ⬝ᵥ
        deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, ![xS, yS, zS])) d₂S ≠ 0 := by
  rw [deriv_hpFieldParam]
  have hval : saddleNodeLeftVec f₁ f₂ xS yS zS ⬝ᵥ ![0, 0, -![xS, yS, zS] 2] =
      -f₁ xS / deriv f₂ yS := by
    simp only [Fin.isValue, dotProduct, Fin.sum_univ_three, saddleNodeLeftVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add]
    field_simp [hzS, hf₂'_ne]
  exact ⟨hval, by rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hf₁_ne) hf₂'_ne⟩

/-- Sotomayor quadratic transversality at `E_*^S` (`Arxiv_submission.tex:231`):
`W ⬝ᵥ D²F(E_*^S; d₂^S)(V, V) = -2 - f₁''(xS) yS = -xS yS f̃₁''(xS) < 0`. -/
theorem saddleNode_second_deriv_transversality {f₁ f₂ : ℝ → ℝ} {d₁ d₂S xS yS zS : ℝ}
    (hf₁0 : f₁ 0 = 0) (hp₁ : PerCapitaHyp f₁) (hf₁_c2 : ContDiffAt ℝ 2 f₁ xS)
    (hf₂_c2 : ContDiffAt ℝ 2 f₂ yS) (hxS : 0 < xS) (hyS : 0 < yS)
    (htanS : yS * deriv (perCapita f₁) xS = -1) :
    let V := saddleNodeRightVec f₁ f₂ xS yS
    let W := saddleNodeLeftVec f₁ f₂ xS yS zS
    fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂S) q V) ![xS, yS, zS] V =
        fderiv ℝ (fderiv ℝ (hpField f₁ f₂ d₁ d₂S)) ![xS, yS, zS] V V ∧
      W ⬝ᵥ fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂S) q V) ![xS, yS, zS] V =
        -2 - deriv (deriv f₁) xS * yS ∧
      -2 - deriv (deriv f₁) xS * yS = -xS * yS * deriv (deriv (perCapita f₁)) xS ∧
      W ⬝ᵥ fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂S) q V) ![xS, yS, zS] V < 0 := by
  intro V W
  have hc0 : ContDiffAt ℝ 2 f₁ ((![xS, yS, zS] : Fin 3 → ℝ) 0) := by simpa using hf₁_c2
  have hc1 : ContDiffAt ℝ 2 f₂ ((![xS, yS, zS] : Fin 3 → ℝ) 1) := by simpa using hf₂_c2
  obtain ⟨h0, h2⟩ := secondFDeriv_hpField_coords (d₁ := d₁) (d₂ := d₂S) (V := V) hc0 hc1
  have hdot : W ⬝ᵥ fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂S) q V) ![xS, yS, zS] V =
      -2 - deriv (deriv f₁) xS * yS := by
    rw [dotProduct, Fin.sum_univ_three, show W 0 = 1 from rfl, show W 1 = 0 from rfl,
      zero_mul, one_mul, h0, h2, show V 0 = 1 from rfl, show V 1 = 0 from rfl]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hsec : -2 - deriv (deriv f₁) xS * yS = -xS * yS * deriv (deriv (perCapita f₁)) xS := by
    rw [hp₁.second_deriv_eq hf₁0 hxS]; linear_combination -2 * htanS
  have hneg : W ⬝ᵥ fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂S) q V) ![xS, yS, zS] V < 0 := by
    rw [hdot, hsec]
    have hxy : 0 < xS * yS := mul_pos hxS hyS
    have hpc2 := hp₁.second_deriv_pos xS hxS.le
    nlinarith
  exact ⟨secondFDeriv_hpField_eq (d₁ := d₁) (d₂ := d₂S) (V := V) hc0 hc1, hdot, hsec, hneg⟩

/-- Exact `C²` fold-bifurcation curve `x ↦ (branchD2 f₁ f₂ x, branchY f₁ x, branchZ f₁ f₂ d₁ x)`
through `(d₂^S, xS, yS, zS)` with `d₂'(xS) = 0` and `d₂''(xS) < 0`. -/
theorem saddleNode_fold_curve {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ d₂S xS yS zS : ℝ}
    (hxS : xS ∈ Ioo 0 1) (hyS : yS = branchY f₁ xS)
    (htanS : yS * deriv (perCapita f₁) xS = -1) (hd₂S : d₂S = branchD2 f₁ f₂ xS)
    (hzS : zS = branchZ f₁ f₂ d₁ xS) :
    ContDiffAt ℝ 2 (branchD2 f₁ f₂) xS ∧ ContDiffAt ℝ 2 (branchY f₁) xS ∧
      ContDiffAt ℝ 2 (branchZ f₁ f₂ d₁) xS ∧
      branchD2 f₁ f₂ xS = d₂S ∧ branchY f₁ xS = yS ∧ branchZ f₁ f₂ d₁ xS = zS ∧
      deriv (branchD2 f₁ f₂) xS = 0 ∧ deriv (deriv (branchD2 f₁ f₂)) xS < 0 ∧
      ∀ᶠ x in 𝓝 xS,
        hpFieldParam f₁ f₂ d₁ (branchD2 f₁ f₂ x, ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]) = 0 := by
  have hxS0 : 0 ≤ xS := hxS.1.le
  have hcY := contDiffAt_branchY hp₁ hxS0
  have hG0 := saddleNode_numerator_eq_zero hp₁ hxS0 (hyS ▸ htanS)
  have hdY0 : deriv (branchY f₁) xS = 0 := by
    rw [(hasDerivAt_branchY hp₁ hxS0).deriv, hG0, zero_div]
  have hdD20 : deriv (branchD2 f₁ f₂) xS = 0 := by
    rw [(hasDerivAt_branchD2 hp₁ hf₂ hxS0 hxS.2.le).deriv, hG0, zero_div, mul_zero]
  let G : ℝ → ℝ := fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x
  have hG_deriv : HasDerivAt G (-(1 - xS) * deriv (deriv (perCapita f₁)) xS) xS := by
    have h1 := (hp₁.differentiableAt hxS0).hasDerivAt.neg
    have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) xS :=
      ((hasDerivAt_const xS (1 : ℝ)).sub (hasDerivAt_id xS)).congr_deriv (by simp)
    have h2 := h1x.mul (differentiableAt_deriv_of_contDiffAt_two
      (hp₁.contDiffAt_two xS hxS0)).hasDerivAt
    exact (h1.sub h2).congr_deriv (by ring)
  have hY'_eq : deriv (branchY f₁) =ᶠ[𝓝 xS] fun t ↦ G t / perCapita f₁ t ^ 2 :=
    eventually_of_mem (Ici_mem_nhds hxS.1) fun t ht ↦ (hasDerivAt_branchY hp₁ ht).deriv
  have hden_deriv : HasDerivAt (fun t ↦ perCapita f₁ t ^ 2)
      (2 * perCapita f₁ xS * deriv (perCapita f₁) xS) xS := by
    simpa [mul_assoc] using (hp₁.differentiableAt hxS0).hasDerivAt.fun_pow 2
  have hY2_deriv := hG_deriv.fun_div hden_deriv (pow_ne_zero 2 (hp₁.pos_of_nonneg hxS0).ne')
  have hY2_neg : deriv (deriv (branchY f₁)) xS < 0 := by
    rw [hY'_eq.deriv_eq, hY2_deriv.deriv, show G xS = 0 from hG0, zero_mul, sub_zero]
    have hpc2 := hp₁.second_deriv_pos xS hxS0
    have hpc_sq := sq_pos_of_pos (hp₁.pos_of_nonneg hxS0)
    have h1x : 0 < 1 - xS := sub_pos.mpr hxS.2
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h1x) hpc2) hpc_sq)
      (by positivity)
  have hD2'_eq : deriv (branchD2 f₁ f₂) =ᶠ[𝓝 xS]
      fun t ↦ (deriv f₂ ∘ branchY f₁) t * deriv (branchY f₁) t :=
    eventually_of_mem (Icc_mem_nhds hxS.1 hxS.2) fun t ht ↦ by
      rw [(hasDerivAt_branchD2 hp₁ hf₂ ht.1 ht.2).deriv, ← (hasDerivAt_branchY hp₁ ht.1).deriv]
      rfl
  have hf2'_comp := (differentiableAt_deriv_of_contDiffAt_two
    (hf₂.contDiffAt_two _ (branchY_nonneg hp₁ hxS0 hxS.2.le))).comp xS
    (hcY.differentiableAt (by norm_num))
  have hD2_2 := hf2'_comp.hasDerivAt.fun_mul
    (differentiableAt_deriv_of_contDiffAt_two hcY).hasDerivAt
  have hD2_2_neg : deriv (deriv (branchD2 f₁ f₂)) xS < 0 := by
    rw [hD2'_eq.deriv_eq, hD2_2.deriv, hdY0, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (hf₂.deriv_pos _ (branchY_nonneg hp₁ hxS0 hxS.2.le)) hY2_neg
  have hsol : ∀ᶠ x in 𝓝 xS,
      hpFieldParam f₁ f₂ d₁ (branchD2 f₁ f₂ x, ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]) = 0 :=
    eventually_of_mem (Ioo_mem_nhds hxS.1 hxS.2) fun x hx ↦ by
      rw [hpFieldParam_apply]
      exact hpField_branch_eq_zero hf₁.zero_at_zero hf₂.zero_at_zero
        (hp₁.pos_of_nonneg hx.1.le).ne'
        (hp₂.pos_of_nonneg (branchY_nonneg hp₁ hx.1.le hx.2.le)).ne'
  exact ⟨contDiffAt_branchD2 hp₁ hf₂ hxS0 hxS.2.le, hcY,
    contDiffAt_branchZ hf₁ hp₁ hp₂ hxS0 hxS.2.le, hd₂S.symm, hyS.symm, hzS.symm,
    hdD20, hD2_2_neg, hsol⟩

/-! ### 4. Section 4.2: Transcritical Bifurcation -/

/-- Literal right vector `V` from `Arxiv_submission.tex:246-250` (with `f₁'(x_b)` typo). -/
noncomputable def transcriticalRightVecLiteral (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) : Fin 3 → ℝ :=
  ![1, (1 - 2 * xb - yb * deriv f₁ xb) / deriv f₁ xb, yb * deriv f₁ xb / f₂ yb]
lemma transcriticalRightVecLiteral_def (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) :
    transcriticalRightVecLiteral f₁ f₂ xb yb =
      ![1, (1 - 2 * xb - yb * deriv f₁ xb) / deriv f₁ xb, yb * deriv f₁ xb / f₂ yb] := by rfl
lemma transcriticalRightVecLiteral_apply (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) (i : Fin 3) :
    transcriticalRightVecLiteral f₁ f₂ xb yb i =
      ![1, (1 - 2 * xb - yb * deriv f₁ xb) / deriv f₁ xb, yb * deriv f₁ xb / f₂ yb] i := by rfl

/-- Repaired right null vector `V` of `J_{E_b^T}` (with denominator `f₁(x_b)`). -/
noncomputable def transcriticalRightVec (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) : Fin 3 → ℝ :=
  ![1, (1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb, yb * deriv f₁ xb / f₂ yb]
lemma transcriticalRightVec_def (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) :
    transcriticalRightVec f₁ f₂ xb yb =
      ![1, (1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb, yb * deriv f₁ xb / f₂ yb] := by rfl
lemma transcriticalRightVec_apply (f₁ f₂ : ℝ → ℝ) (xb yb : ℝ) (i : Fin 3) :
    transcriticalRightVec f₁ f₂ xb yb i =
      ![1, (1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb, yb * deriv f₁ xb / f₂ yb] i := by rfl

/-- Left null vector `W = (0, 0, 1)ᵀ` of `J_{E_b^T}` (`Arxiv_submission.tex:250-254`). -/
def transcriticalLeftVec : Fin 3 → ℝ := ![0, 0, 1]
lemma transcriticalLeftVec_def : transcriticalLeftVec = ![0, 0, 1] := by rfl
lemma transcriticalLeftVec_apply (i : Fin 3) :
    transcriticalLeftVec i = (![0, 0, 1] : Fin 3 → ℝ) i := by rfl

/-- At `E_b^T` with `f₁(x_b) = d₁` and `f₂(y_b) = d₂^T`, the upper-left `2 × 2` minor equals
`y_b f₁(x_b) f₁'(x_b) > 0` and the Jacobian has exact rank `2` (`Arxiv_submission.tex:246`). -/
theorem transcritical_rank_two {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁ : f₁ xb = d₁) (hf₂ : f₂ yb = d₂T) (hyb : 0 < yb) (hf₁_pos : 0 < f₁ xb)
    (hf₁'_pos : 0 < deriv f₁ xb) :
    let J := hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0]
    (J.submatrix Fin.castSucc Fin.castSucc).det = yb * f₁ xb * deriv f₁ xb ∧
      0 < (J.submatrix Fin.castSucc Fin.castSucc).det ∧ J.rank = 2 := by
  intro J
  have hJ : J = Matrix.of ![![1 - 2 * xb - yb * deriv f₁ xb, -f₁ xb, 0],
      ![yb * deriv f₁ xb, 0, -f₂ yb], ![0, 0, 0]] := by
    rw [show J = hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0] from rfl, hpJacobian_Eb hf₁, hf₂, sub_self]
  have hdet : (J.submatrix Fin.castSucc Fin.castSucc).det = yb * f₁ xb * deriv f₁ xb := by
    rw [hJ, Matrix.det_fin_two]
    simp [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one]; ring
  have hdet_pos : 0 < (J.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [hdet]; exact mul_pos (mul_pos hyb hf₁_pos) hf₁'_pos
  let b : Fin 2 → (Fin 3 → ℝ) := ![Pi.single 0 (1 : ℝ), Pi.single 1 (1 : ℝ)]
  have hrange : J.mulVecLin.range = Submodule.span ℝ (Set.range b) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩
      have hv2 : (J *ᵥ v) 2 = 0 := by
        rw [hJ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hdec : J *ᵥ v = (J *ᵥ v) 0 • b 0 + (J *ᵥ v) 1 • b 1 := by
        ext i; fin_cases i <;> simp [b, hv2]
      change J *ᵥ v ∈ Submodule.span ℝ (Set.range b)
      rw [hdec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨![0, -(1 / f₁ xb), 0], ?_⟩
        change J *ᵥ ![0, -(1 / f₁ xb), 0] = b 0; rw [hJ]
        ext k; fin_cases k <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hf₁_pos.ne']
      · refine ⟨![1 / (yb * deriv f₁ xb),
            (1 - 2 * xb - yb * deriv f₁ xb) / (f₁ xb * yb * deriv f₁ xb), 0], ?_⟩
        change J *ᵥ _ = b 1; rw [hJ]
        ext k; fin_cases k <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · field_simp [hf₁_pos.ne', hyb.ne', hf₁'_pos.ne']; ring
        · field_simp [hyb.ne', hf₁'_pos.ne']
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.isValue, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val', Pi.single_eq_same,
      ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, Matrix.cons_val_fin_one,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_zero,
      add_zero, Pi.zero_apply, one_ne_zero, zero_add, b] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨hdet, hdet_pos, by rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- Simple zero eigenvalue at `E_b^T`: `charpoly(0) = 0` and
`charpoly'(0) = y_b * f₁(x_b) * f₁'(x_b) > 0`. -/
theorem transcritical_simple_zero_eigenvalue {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁ : f₁ xb = d₁) (hf₂ : f₂ yb = d₂T) (hyb : 0 < yb) (hf₁_pos : 0 < f₁ xb)
    (hf₁'_pos : 0 < deriv f₁ xb) :
    (hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0]).charpoly.eval 0 = 0 ∧
      (hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0]).charpoly.derivative.eval 0 =
        yb * f₁ xb * deriv f₁ xb ∧
      0 < (hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0]).charpoly.derivative.eval 0 := by
  have hchar : (hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0]).charpoly =
      X * (X ^ 2 - C (1 - 2 * xb - yb * deriv f₁ xb) * X + C (yb * f₁ xb * deriv f₁ xb)) := by
    rw [charpoly_hpJacobian_Eb hf₁, hf₂, sub_self, C_0, sub_zero]
  rw [hchar]
  have hd : (X * (X ^ 2 - C (1 - 2 * xb - yb * deriv f₁ xb) * X +
      C (yb * f₁ xb * deriv f₁ xb))).derivative.eval 0 = yb * f₁ xb * deriv f₁ xb := by
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
      eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_C]; ring
  exact ⟨by simp, hd, by rw [hd]; exact mul_pos (mul_pos hyb hf₁_pos) hf₁'_pos⟩

/-- Disproof (`Arxiv_submission.tex:248`): literal `transcriticalRightVecLiteral` fails
`J *ᵥ V = 0` whenever `f₁'(x_b) ≠ f₁(x_b)` and `1 - 2 x_b - y_b f₁'(x_b) ≠ 0`. -/
theorem not_mem_ker_transcriticalRightVecLiteral {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁ : f₁ xb = d₁) (hne_deriv : deriv f₁ xb ≠ f₁ xb)
    (hne_a11 : 1 - 2 * xb - yb * deriv f₁ xb ≠ 0) :
    hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0] *ᵥ transcriticalRightVecLiteral f₁ f₂ xb yb ≠ 0 := by
  intro hzero
  have hrow0 := congrFun hzero 0
  rw [hpJacobian_Eb hf₁] at hrow0
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    transcriticalRightVecLiteral_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, mul_one, zero_mul, add_zero,
    Pi.zero_apply] at hrow0
  by_cases hd0 : deriv f₁ xb = 0
  · rw [hd0, mul_zero, sub_zero, div_zero, mul_zero, add_zero] at hrow0
    rw [hd0, mul_zero, sub_zero] at hne_a11
    exact hne_a11 hrow0
  · have hfac : (1 - 2 * xb - yb * deriv f₁ xb) * (deriv f₁ xb - f₁ xb) / deriv f₁ xb = 0 := by
      field_simp [hd0] at hrow0 ⊢; linarith
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hfac).resolve_right hd0) with h1 | h2
    · exact hne_a11 h1
    · exact hne_deriv (sub_eq_zero.mp h2)

/-- Explicit Holling II witness `(4, 2, 1, 1, 1/2)` satisfying all standing hypotheses and
refuting `J *ᵥ V_literal = 0` at `E_b^T = (1/6, 5/18, 0)`, `d₂^T = 5/23`. -/
theorem not_mem_ker_transcriticalRightVecLiteral_witness :
    let f₁ := hollingII 4 2; let f₂ := hollingII 1 1
    let d₁ : ℝ := 1 / 2; let xb : ℝ := 1 / 6; let yb : ℝ := 5 / 18; let d₂T : ℝ := 5 / 23
    FunctionalResponseHyp f₁ 2 ∧ PerCapitaHyp f₁ ∧ FunctionalResponseHyp f₂ 1 ∧ PerCapitaHyp f₂ ∧
      0 < d₁ ∧ d₁ < f₁ 1 ∧ feasibleEquilibrium f₁ f₂ d₁ d₂T ![xb, yb, 0] ∧
      hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0] *ᵥ
        transcriticalRightVecLiteral f₁ f₂ xb yb ≠ 0 := by
  intro f₁ f₂ d₁ xb yb d₂T
  have hf1 : FunctionalResponseHyp f₁ 2 := by
    have h := functionalResponseHyp_hollingII (a := 4) (b := 2) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hf2 : FunctionalResponseHyp f₂ 1 := by
    have h := functionalResponseHyp_hollingII (a := 1) (b := 1) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hf1_1 : d₁ < f₁ 1 := by dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  have hf1_xb : f₁ xb = d₁ := by dsimp [f₁, xb, d₁]; rw [hollingII_def]; norm_num
  have heq : feasibleEquilibrium f₁ f₂ d₁ d₂T ![xb, yb, 0] := by
    rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff]
    refine ⟨⟨by norm_num [xb], by norm_num [yb], le_rfl⟩, ?_, ?_, by simp⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf1_xb]; dsimp [d₁, xb, yb]; norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf1_xb]
      dsimp [d₁, yb]; norm_num
  have hd_xb : deriv f₁ xb = 9 / 4 := by
    dsimp [f₁]; rw [deriv_hollingII (by norm_num) (by norm_num [xb])]; norm_num [xb]
  exact ⟨hf1, perCapitaHyp_hollingII (by norm_num) (by norm_num), hf2,
    perCapitaHyp_hollingII (by norm_num) (by norm_num), by norm_num [d₁], hf1_1, heq,
    not_mem_ker_transcriticalRightVecLiteral hf1_xb
      (by rw [hd_xb, hf1_xb]; dsimp [d₁]; norm_num) (by rw [hd_xb]; dsimp [xb, yb]; norm_num)⟩

/-- Repaired right null vector relation `J_{E_b^T} *ᵥ V = 0`. -/
theorem transcritical_mulVec_right {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁ : f₁ xb = d₁) (hf₂ : f₂ yb = d₂T) (hf₁_ne : f₁ xb ≠ 0) (hf₂_ne : f₂ yb ≠ 0) :
    hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0] *ᵥ transcriticalRightVec f₁ f₂ xb yb = 0 := by
  rw [hpJacobian_Eb hf₁]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, transcriticalRightVec_apply, hf₂]
  · field_simp [hf₁_ne]; ring
  · field_simp [hf₂ ▸ hf₂_ne]; ring

/-- Left null vector relation `(J_{E_b^T})ᵀ *ᵥ W = 0`. -/
theorem transcritical_transpose_mulVec_left {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₂ : f₂ yb = d₂T) :
    (hpJacobian f₁ f₂ d₁ d₂T ![xb, yb, 0])ᵀ *ᵥ transcriticalLeftVec = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, transcriticalLeftVec_apply,
      hpJacobian_apply, hf₂]

/-- First Sotomayor transcritical condition `W ⬝ᵥ ∂_{d₂} F(E_b^T; d₂^T) = 0`. -/
theorem transcritical_param_deriv_zero (f₁ f₂ : ℝ → ℝ) (d₁ d₂T xb yb : ℝ) :
    transcriticalLeftVec ⬝ᵥ deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, ![xb, yb, 0])) d₂T = 0 := by
  rw [deriv_hpFieldParam]; simp [dotProduct, Fin.sum_univ_three, transcriticalLeftVec_apply]

/-- Second Sotomayor transcritical condition (`Arxiv_submission.tex:256`):
`W ⬝ᵥ D_{(x,y,z)}(∂_{d₂} F)(E_b^T; d₂^T) V = -y_b f₁'(x_b) / f₂(y_b) = -y_b f₁'(x_b) / d₂^T ≠ 0`. -/
theorem transcritical_mixed_deriv_transversality {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₂ : f₂ yb = d₂T) (hyb : 0 < yb) (hf₁'_pos : 0 < deriv f₁ xb) (hd₂T : 0 < d₂T) :
    let V := transcriticalRightVec f₁ f₂ xb yb
    transcriticalLeftVec ⬝ᵥ
        fderiv ℝ (fun p ↦ deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) d₂T) ![xb, yb, 0] V =
      -yb * deriv f₁ xb / f₂ yb ∧
    -yb * deriv f₁ xb / f₂ yb = -yb * deriv f₁ xb / d₂T ∧
    -yb * deriv f₁ xb / d₂T ≠ 0 := by
  intro V
  let π2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => 0 | 2 => -π2
  have hfun : (fun p : Fin 3 → ℝ ↦ deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) d₂T) = L := by
    ext p i
    rw [deriv_hpFieldParam]
    fin_cases i <;> simp [L, π2]
  have hfd : fderiv ℝ (fun p ↦ deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) d₂T)
      ![xb, yb, 0] V = ![0, 0, -V 2] := by
    rw [hfun, L.hasFDerivAt.fderiv]; ext i; fin_cases i <;> simp [L, π2]
  have hdot : transcriticalLeftVec ⬝ᵥ
      fderiv ℝ (fun p ↦ deriv (fun d ↦ hpFieldParam f₁ f₂ d₁ (d, p)) d₂T) ![xb, yb, 0] V =
      -yb * deriv f₁ xb / f₂ yb := by
    rw [hfd]
    simp [dotProduct, Fin.sum_univ_three, transcriticalLeftVec_apply, V,
      transcriticalRightVec_apply]; ring
  exact ⟨hdot, by rw [hf₂],
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hyb.ne') hf₁'_pos.ne') hd₂T.ne'⟩

/-- Third Sotomayor transcritical condition with repaired `V` (`Arxiv_submission.tex:257`):
`W ⬝ᵥ D²F(E_b^T; d₂^T)(V, V) = 2 f₂'(y_b) ((1 - 2 x_b - y_b f₁'(x_b)) / f₁(x_b))
(y_b f₁'(x_b) / f₂(y_b)) ≠ 0`. -/
theorem transcritical_second_deriv_transversality {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁_c2 : ContDiffAt ℝ 2 f₁ xb) (hf₂_c2 : ContDiffAt ℝ 2 f₂ yb)
    (ha11 : 1 - 2 * xb - yb * deriv f₁ xb ≠ 0) (hyb : yb ≠ 0) (hf₁_ne : f₁ xb ≠ 0)
    (hf₁'_ne : deriv f₁ xb ≠ 0) (hf₂_ne : f₂ yb ≠ 0) (hf₂'_ne : deriv f₂ yb ≠ 0) :
    let V := transcriticalRightVec f₁ f₂ xb yb
    fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂T) q V) ![xb, yb, 0] V =
        fderiv ℝ (fderiv ℝ (hpField f₁ f₂ d₁ d₂T)) ![xb, yb, 0] V V ∧
      transcriticalLeftVec ⬝ᵥ
          fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂T) q V) ![xb, yb, 0] V =
        2 * deriv f₂ yb * ((1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb) *
          (yb * deriv f₁ xb / f₂ yb) ∧
      transcriticalLeftVec ⬝ᵥ
          fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂T) q V) ![xb, yb, 0] V ≠ 0 := by
  intro V
  have hc0 : ContDiffAt ℝ 2 f₁ ((![xb, yb, 0] : Fin 3 → ℝ) 0) := by simpa using hf₁_c2
  have hc1 : ContDiffAt ℝ 2 f₂ ((![xb, yb, 0] : Fin 3 → ℝ) 1) := by simpa using hf₂_c2
  obtain ⟨_, h2⟩ := secondFDeriv_hpField_coords (d₁ := d₁) (d₂ := d₂T) (V := V) hc0 hc1
  have hdot : transcriticalLeftVec ⬝ᵥ
      fderiv ℝ (fun q ↦ fderiv ℝ (hpField f₁ f₂ d₁ d₂T) q V) ![xb, yb, 0] V =
      2 * deriv f₂ yb * ((1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb) *
        (yb * deriv f₁ xb / f₂ yb) := by
    simp only [dotProduct, Fin.sum_univ_three, transcriticalLeftVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add]
    rw [h2]
    simp [V, transcriticalRightVec_apply]
  have hne : 2 * deriv f₂ yb * ((1 - 2 * xb - yb * deriv f₁ xb) / f₁ xb) *
      (yb * deriv f₁ xb / f₂ yb) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hf₂'_ne) (div_ne_zero ha11 hf₁_ne))
      (div_ne_zero (mul_ne_zero hyb hf₁'_ne) hf₂_ne)
  exact ⟨secondFDeriv_hpField_eq (d₁ := d₁) (d₂ := d₂T) (V := V) hc0 hc1, hdot,
    by rw [hdot]; exact hne⟩

/-- Topological bifurcation certificate at `d₂^T` along `d₂ ↦ ![x_b, y_b, 0]` via
`Bifurcation.IsBifurcationPointAlong.of_curve`. -/
theorem isBifurcationPointAlong_transcritical {f₁ f₂ : ℝ → ℝ} {d₁ d₂T xb yb : ℝ}
    (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) (hf₁_cont : ContinuousAt f₁ xb)
    (hf₂_cont : ContinuousAt f₂ yb) (hxb : 0 < xb) (hyb : 0 < yb) (hd₁ : 0 < d₁)
    (hf₂_eq : f₂ yb = d₂T) (hf₂_pos : 0 < f₂ yb)
    (heq : hpField f₁ f₂ d₁ d₂T ![xb, yb, 0] = 0) :
    Bifurcation.IsBifurcationPointAlong (hpFieldParam f₁ f₂ d₁) (fun _ ↦ ![xb, yb, 0]) d₂T := by
  have hf₁_eq : f₁ xb = d₁ := by
    have h1 := congrFun heq 1
    simp only [hpField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, sub_zero, Pi.zero_apply] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hyb.ne')
  have hyb_eq : branchY f₁ xb = yb := by
    have h0 := congrFun heq 0
    simp only [hpField_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    rw [branchY_def, perCapita_of_ne_zero f₁ hxb.ne']
    field_simp [hxb.ne', show f₁ xb ≠ 0 from hf₁_eq ▸ hd₁.ne']; linarith
  have hpc₁_cont : ContinuousAt (perCapita f₁) xb :=
    (hf₁_cont.div continuousAt_id hxb.ne').congr
      (eventually_of_mem (Ioi_mem_nhds hxb) fun t ht ↦ (perCapita_of_ne_zero f₁ ht.ne').symm)
  have hpc₁_ne : perCapita f₁ xb ≠ 0 := by
    rw [perCapita_of_ne_zero f₁ hxb.ne', hf₁_eq]; exact div_ne_zero hd₁.ne' hxb.ne'
  have hY_cont : ContinuousAt (branchY f₁) xb :=
    (continuousAt_const.sub continuousAt_id).div hpc₁_cont hpc₁_ne
  have hD2_cont : ContinuousAt (branchD2 f₁ f₂) xb :=
    hf₂_cont.comp_of_eq hY_cont hyb_eq
  have hpc₂_cont : ContinuousAt (perCapita f₂) yb :=
    (hf₂_cont.div continuousAt_id hyb.ne').congr
      (eventually_of_mem (Ioi_mem_nhds hyb) fun t ht ↦ (perCapita_of_ne_zero f₂ ht.ne').symm)
  have hpc₂_ne : perCapita f₂ yb ≠ 0 := by
    rw [perCapita_of_ne_zero f₂ hyb.ne']; exact div_ne_zero hf₂_pos.ne' hyb.ne'
  have hZ_cont : ContinuousAt (branchZ f₁ f₂ d₁) xb :=
    (hf₁_cont.sub continuousAt_const).div (hpc₂_cont.comp_of_eq hY_cont hyb_eq)
      (by rw [hyb_eq]; exact hpc₂_ne)
  let γx : ℝ → Fin 3 → ℝ := fun s ↦ ![s, branchY f₁ s, branchZ f₁ f₂ d₁ s]
  have hγx_cont : ContinuousAt γx xb := continuousAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact continuousAt_id
    · exact hY_cont
    · exact hZ_cont
  have hγx_xb : γx xb = ![xb, yb, 0] := by
    ext i; fin_cases i
    · rfl
    · exact hyb_eq
    · simp [γx, branchZ_def, hf₁_eq]
  have hpc₂_ev : ∀ᶠ s in 𝓝 xb, perCapita f₂ (branchY f₁ s) ≠ 0 :=
    (hpc₂_cont.comp_of_eq hY_cont hyb_eq).eventually_ne
      (by change perCapita f₂ (branchY f₁ xb) ≠ 0; rw [hyb_eq]; exact hpc₂_ne)
  refine Bifurcation.IsBifurcationPointAlong.of_curve (by simpa [hpFieldParam_apply] using heq)
    hD2_cont hγx_cont (by rw [branchD2_def, hyb_eq, hf₂_eq]) hγx_xb ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hpc₁_cont.eventually_ne hpc₁_ne),
    nhdsWithin_le_nhds hpc₂_ev] with s hs h1 h2
  exact ⟨by rw [hpFieldParam_apply]; exact hpField_branch_eq_zero hf₁0 hf₂0 h1 h2,
    fun h_eq ↦ hs (by simpa [γx] using congrFun h_eq 0)⟩

/-! ### 5. Section 4.3: Sound Hopf Results and Branch Inverse Transfer -/

/-- Liu's Hopf discriminant `Δ(d₂) = P₁(d₂) P₂(d₂) - P₀(d₂)` (`Arxiv_submission.tex:264`). -/
def liuDelta (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) : ℝ := P₁ d * P₂ d - P₀ d
lemma liuDelta_def (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) :
    liuDelta P₂ P₁ P₀ d = P₁ d * P₂ d - P₀ d := by rfl
@[simp] lemma liuDelta_apply (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) :
    liuDelta P₂ P₁ P₀ d = P₁ d * P₂ d - P₀ d := by rfl

/-- Liu's Hopf criterion: `P₀(d) > 0`, `P₂(d) > 0`, `Δ(d) = 0`, and `Δ'(d) ≠ 0`. -/
noncomputable def liuCriterion (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) : Prop :=
  0 < P₀ d ∧ 0 < P₂ d ∧ liuDelta P₂ P₁ P₀ d = 0 ∧ deriv (liuDelta P₂ P₁ P₀) d ≠ 0
lemma liuCriterion_def (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) :
    liuCriterion P₂ P₁ P₀ d =
      (0 < P₀ d ∧ 0 < P₂ d ∧ liuDelta P₂ P₁ P₀ d = 0 ∧ deriv (liuDelta P₂ P₁ P₀) d ≠ 0) := by rfl
/-- Applied form of `liuCriterion`. -/
lemma liuCriterion_apply (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) :
    liuCriterion P₂ P₁ P₀ d =
      (0 < P₀ d ∧ 0 < P₂ d ∧ liuDelta P₂ P₁ P₀ d = 0 ∧ deriv (liuDelta P₂ P₁ P₀) d ≠ 0) := by rfl
@[simp, grind =] lemma liuCriterion_iff (P₂ P₁ P₀ : ℝ → ℝ) (d : ℝ) :
    liuCriterion P₂ P₁ P₀ d ↔
      0 < P₀ d ∧ 0 < P₂ d ∧ liuDelta P₂ P₁ P₀ d = 0 ∧ deriv (liuDelta P₂ P₁ P₀) d ≠ 0 := by rfl

/-- Spectral characterization of Liu's Hopf algebra via
`Polynomial.exists_purelyImaginary_root_of_cubic_hopf`. -/
theorem liu_spectrum_iff (P₂ P₁ P₀ : ℝ → ℝ) (d₀ : ℝ) :
    (0 < P₀ d₀ ∧ 0 < P₂ d₀ ∧ liuDelta P₂ P₁ P₀ d₀ = 0) ↔
      (∃ r : ℝ, r < 0 ∧ r ^ 3 + P₂ d₀ * r ^ 2 + P₁ d₀ * r + P₀ d₀ = 0) ∧
      (∃ w : ℂ, w.re = 0 ∧ 0 < w.im ∧
        w ^ 3 + (P₂ d₀ : ℂ) * w ^ 2 + (P₁ d₀ : ℂ) * w + (P₀ d₀ : ℂ) = 0) := by
  constructor
  · rintro ⟨hP₀, hP₂, hΔ⟩
    rw [liuDelta_apply] at hΔ
    have hP₀_eq : P₀ d₀ = P₂ d₀ * P₁ d₀ := by linarith
    have hP₁ : 0 < P₁ d₀ := by nlinarith
    exact ⟨⟨-P₂ d₀, neg_lt_zero.mpr hP₂, by rw [hP₀_eq]; ring⟩,
      Polynomial.exists_purelyImaginary_root_of_cubic_hopf hP₁ hP₀_eq⟩
  · rintro ⟨⟨r, hr, hreq⟩, ⟨w, hre, him, hweq⟩⟩
    have hw_eq : w = ⟨0, w.im⟩ := Complex.ext hre rfl
    have hw2 : w ^ 2 = ⟨-(w.im ^ 2), 0⟩ := by rw [hw_eq]; apply Complex.ext <;> simp [sq]
    have hw3 : w ^ 3 = ⟨0, -(w.im ^ 3)⟩ := by
      rw [pow_succ, hw2, hw_eq]; apply Complex.ext <;> simp; ring
    have him_eq : -(w.im ^ 3) + P₁ d₀ * w.im = 0 := by
      have h := congrArg Complex.im hweq
      rw [hw3, hw2] at h
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, mul_zero, Complex.ofReal_im,
        mul_neg, zero_mul, neg_zero, add_zero, Complex.zero_im] at h
      linarith
    have hre_eq : -P₂ d₀ * w.im ^ 2 + P₀ d₀ = 0 := by
      have h := congrArg Complex.re hweq
      rw [hw3, hw2] at h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, mul_neg, Complex.ofReal_im,
        mul_zero, sub_zero, zero_add, hre, zero_mul, sub_self, add_zero, Complex.zero_re] at h
      linarith
    have hP₁_eq : P₁ d₀ = w.im ^ 2 := by
      linarith [(mul_eq_zero.mp (by linarith : w.im * (P₁ d₀ - w.im ^ 2) = 0)).resolve_left him.ne']
    have hP₁ : 0 < P₁ d₀ := by rw [hP₁_eq]; exact sq_pos_of_pos him
    have hΔ : liuDelta P₂ P₁ P₀ d₀ = 0 := by rw [liuDelta_apply, hP₁_eq]; linarith
    have hfac_r : (r + P₂ d₀) * (r ^ 2 + P₁ d₀) = 0 := by
      rw [liuDelta_apply] at hΔ; linear_combination hreq + hΔ
    have hr_eq : r = -P₂ d₀ :=
      eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp hfac_r).resolve_right (by positivity : 0 < r ^ 2 + P₁ d₀).ne')
    have hP₂ : 0 < P₂ d₀ := by linarith
    exact ⟨by rw [liuDelta_apply] at hΔ; nlinarith, hP₂, hΔ⟩

/-- Complete root characterization `-P₂, ± i √P₁` at Liu's Hopf threshold. -/
theorem liu_spectrum_roots {P₂ P₁ P₀ : ℝ → ℝ} {d₀ : ℝ}
    (hP₀ : 0 < P₀ d₀) (hP₂ : 0 < P₂ d₀) (hΔ : liuDelta P₂ P₁ P₀ d₀ = 0) :
    0 < P₁ d₀ ∧ (-(P₂ d₀) : ℝ) < 0 ∧
      (∀ z : ℂ, z ^ 3 + (P₂ d₀ : ℂ) * z ^ 2 + (P₁ d₀ : ℂ) * z + (P₀ d₀ : ℂ) = 0 ↔
        z = -(P₂ d₀ : ℂ) ∨ z = Complex.I * Real.sqrt (P₁ d₀) ∨
          z = -(Complex.I * Real.sqrt (P₁ d₀))) := by
  rw [liuDelta_apply] at hΔ
  have hP₁ : 0 < P₁ d₀ := by nlinarith
  have hsq : ((Real.sqrt (P₁ d₀) : ℂ)) ^ 2 = (P₁ d₀ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hP₁.le
  have hP₀C : (P₀ d₀ : ℂ) = (P₁ d₀ : ℂ) * (P₂ d₀ : ℂ) := by exact_mod_cast (sub_eq_zero.mp hΔ).symm
  refine ⟨hP₁, neg_lt_zero.mpr hP₂, fun z ↦ ?_⟩
  have hfac : z ^ 3 + (P₂ d₀ : ℂ) * z ^ 2 + (P₁ d₀ : ℂ) * z + (P₀ d₀ : ℂ) =
      (z + (P₂ d₀ : ℂ)) * (z - Complex.I * Real.sqrt (P₁ d₀)) *
        (z + Complex.I * Real.sqrt (P₁ d₀)) := by
    calc z ^ 3 + (P₂ d₀ : ℂ) * z ^ 2 + (P₁ d₀ : ℂ) * z + (P₀ d₀ : ℂ)
        = (z + (P₂ d₀ : ℂ)) * (z ^ 2 + (P₁ d₀ : ℂ)) := by rw [hP₀C]; ring
      _ = (z + (P₂ d₀ : ℂ)) * (z ^ 2 - (Complex.I * Real.sqrt (P₁ d₀)) ^ 2) := by
          rw [mul_pow, Complex.I_sq, hsq]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero,
    add_eq_zero_iff_eq_neg, or_assoc]

/-- Hopf transversality derivative identity: for any `C¹` root branch `λ(d)` with
`λ(d₀) = i √(P₁(d₀))`, `d/dd (Re λ)(d₀) = -Δ'(d₀) / (2 (P₁(d₀) + P₂(d₀)^2))`. -/
theorem liu_transversality_deriv_re {P₂ P₁ P₀ : ℝ → ℝ} {lam : ℝ → ℂ} {d₀ : ℝ}
    (hP₂ : DifferentiableAt ℝ P₂ d₀) (hP₁ : DifferentiableAt ℝ P₁ d₀)
    (hP₀ : DifferentiableAt ℝ P₀ d₀) (hlam : DifferentiableAt ℝ lam d₀) (hP₁_pos : 0 < P₁ d₀)
    (hlam₀ : lam d₀ = Complex.I * Real.sqrt (P₁ d₀))
    (hroot : ∀ᶠ d in 𝓝 d₀,
      lam d ^ 3 + (P₂ d : ℂ) * lam d ^ 2 + (P₁ d : ℂ) * lam d + (P₀ d : ℂ) = 0) :
    deriv (fun d ↦ (lam d).re) d₀ =
        -deriv (liuDelta P₂ P₁ P₀) d₀ / (2 * (P₁ d₀ + P₂ d₀ ^ 2)) ∧
      (deriv (fun d ↦ (lam d).re) d₀ ≠ 0 ↔ deriv (liuDelta P₂ P₁ P₀) d₀ ≠ 0) := by
  have hP₂C := hP₂.hasDerivAt.ofReal_comp
  have hP₁C := hP₁.hasDerivAt.ofReal_comp
  have hP₀C := hP₀.hasDerivAt.ofReal_comp
  have hlam' := hlam.hasDerivAt
  have hlam3 : HasDerivAt (fun d ↦ lam d ^ 3) (3 * lam d₀ ^ 2 * deriv lam d₀) d₀ := by
    simpa using (hlam'.fun_pow 3)
  have hlam2 : HasDerivAt (fun d ↦ lam d ^ 2) (2 * lam d₀ * deriv lam d₀) d₀ := by
    simpa using (hlam'.fun_pow 2)
  have hF := ((hlam3.fun_add (hP₂C.fun_mul hlam2)).fun_add (hP₁C.fun_mul hlam')).fun_add hP₀C
  have hroot_eq : (fun d ↦ lam d ^ 3 + (P₂ d : ℂ) * lam d ^ 2 +
      (P₁ d : ℂ) * lam d + (P₀ d : ℂ)) =ᶠ[𝓝 d₀] fun _ ↦ 0 := hroot
  have heqC : 3 * lam d₀ ^ 2 * deriv lam d₀ +
      (↑(deriv P₂ d₀) * lam d₀ ^ 2 + ↑(P₂ d₀) * (2 * lam d₀ * deriv lam d₀)) +
      (↑(deriv P₁ d₀) * lam d₀ + ↑(P₁ d₀) * deriv lam d₀) + ↑(deriv P₀ d₀) = 0 := by
    have hd := hF.deriv
    rw [hroot_eq.deriv_eq, deriv_const] at hd
    exact hd.symm
  set w : ℝ := Real.sqrt (P₁ d₀)
  have hw2 : w ^ 2 = P₁ d₀ := Real.sq_sqrt hP₁_pos.le
  have hlam_sq : lam d₀ ^ 2 = (-(P₁ d₀) : ℝ) := by
    rw [hlam₀, mul_pow, Complex.I_sq]
    calc (-(1 : ℂ)) * ((w : ℂ) ^ 2) = (-(w ^ 2) : ℝ) := by push_cast; ring
      _ = (-(P₁ d₀) : ℝ) := by rw [hw2]
  rw [hlam_sq, hlam₀] at heqC
  have hre := congrArg Complex.re heqC
  have him := congrArg Complex.im heqC
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_mul, add_zero, Complex.I_re, Complex.I_im, sub_self, one_mul, zero_add,
    zero_sub, Complex.zero_re, Complex.add_im, Complex.neg_im, neg_zero, Complex.zero_im] at hre him
  have hΔ_deriv : HasDerivAt (liuDelta P₂ P₁ P₀)
      (deriv P₁ d₀ * P₂ d₀ + P₁ d₀ * deriv P₂ d₀ - deriv P₀ d₀) d₀ := by
    rw [funext (liuDelta_def P₂ P₁ P₀)]
    exact (hP₁.hasDerivAt.mul hP₂.hasDerivAt).sub hP₀.hasDerivAt
  have hre_lam : deriv (fun d ↦ (lam d).re) d₀ = (deriv lam d₀).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt d₀ hlam').deriv
  have hden_pos : 0 < 2 * (P₁ d₀ + P₂ d₀ ^ 2) := by positivity
  have hformula : deriv (fun d ↦ (lam d).re) d₀ =
      -deriv (liuDelta P₂ P₁ P₀) d₀ / (2 * (P₁ d₀ + P₂ d₀ ^ 2)) := by
    rw [hre_lam, eq_div_iff hden_pos.ne']
    apply mul_left_cancel₀ hP₁_pos.ne'
    rw [hΔ_deriv.deriv]
    linear_combination -P₁ d₀ * hre + P₂ d₀ * w * him -
      (P₂ d₀ * deriv P₁ d₀ + 2 * P₂ d₀ ^ 2 * (deriv lam d₀).re) * hw2
  refine ⟨hformula, ?_⟩
  rw [hformula, ne_eq, div_eq_zero_iff, neg_eq_zero]; simp [hden_pos.ne']

/-- Along `E_⋆` (`y_* f̃₁'(x_⋆) < -1`), `P₀ < 0` and Liu's Hopf criterion fails
(`Arxiv_submission.tex:268`). -/
theorem not_liuCriterion_E_star {f₁ f₂ : ℝ → ℝ} {P₂ P₁ P₀ : ℝ → ℝ} {d₂ x y z : ℝ}
    (hf₁0 : f₁ 0 = 0) (hp₁ : PerCapitaHyp f₁) (hx : 0 < x) (hz : 0 < z) (hd₂ : 0 < d₂)
    (hf₂' : 0 < deriv f₂ y) (hroot : 1 - x = y * perCapita f₁ x)
    (hstar : y * deriv (perCapita f₁) x < -1) (hP₀ : P₀ d₂ = interiorP₀ f₁ f₂ d₂ x y z) :
    0 < 1 - 2 * x - y * deriv f₁ x ∧ interiorP₀ f₁ f₂ d₂ x y z < 0 ∧
      ¬ liuCriterion P₂ P₁ P₀ d₂ := by
  have ha11 : 0 < 1 - 2 * x - y * deriv f₁ x := by
    rw [one_sub_two_mul_sub_mul_deriv_eq hf₁0 hp₁ hx.le hroot]; nlinarith
  have hP₀_neg := interiorP₀_neg_of_pos hd₂ hz hf₂' ha11
  refine ⟨ha11, hP₀_neg, fun hliu ↦ ?_⟩
  rw [liuCriterion_iff, hP₀] at hliu; linarith

/-- Sign helper: `1 - 2 * x - y * f₁'(x) < 0` gives `0 < interiorP₀ f₁ f₂ d₂ x y z`. -/
theorem interiorP₀_pos_of_neg {f₁ f₂ : ℝ → ℝ} {d₂ x y z : ℝ} (hd₂ : 0 < d₂) (hz : 0 < z)
    (hf₂'_pos : 0 < deriv f₂ y) (hdot : 1 - 2 * x - y * deriv f₁ x < 0) :
    0 < interiorP₀ f₁ f₂ d₂ x y z := by
  rw [interiorP₀_apply]
  have hpos : 0 < d₂ * z * deriv f₂ y := mul_pos (mul_pos hd₂ hz) hf₂'_pos
  nlinarith

/-- Along `E_•` (`-1 < y_* f̃₁'(x_•)`), `1 - 2 x_• - y_• f₁'(x_•) < 0` and `P₀ > 0`
(`Arxiv_submission.tex:268`). -/
theorem interiorP₀_pos_E_bullet {f₁ f₂ : ℝ → ℝ} {d₂ x y z : ℝ} (hf₁0 : f₁ 0 = 0)
    (hp₁ : PerCapitaHyp f₁) (hx : 0 < x) (hz : 0 < z) (hd₂ : 0 < d₂) (hf₂' : 0 < deriv f₂ y)
    (hroot : 1 - x = y * perCapita f₁ x) (hdot : -1 < y * deriv (perCapita f₁) x) :
    1 - 2 * x - y * deriv f₁ x < 0 ∧ 0 < interiorP₀ f₁ f₂ d₂ x y z := by
  have ha11 : 1 - 2 * x - y * deriv f₁ x < 0 := by
    rw [one_sub_two_mul_sub_mul_deriv_eq hf₁0 hp₁ hx.le hroot]; nlinarith
  exact ⟨ha11, interiorP₀_pos_of_neg hd₂ hz hf₂' ha11⟩

/-- By condition (b) on `perCapita f₂`, `f₂(y)/y - f₂'(y) = -y f̃₂'(y) > 0` for `y > 0`
(`Arxiv_submission.tex:271`). -/
theorem perCapita_sub_deriv_pos {f₂ : ℝ → ℝ} (hf₂0 : f₂ 0 = 0) (hp₂ : PerCapitaHyp f₂) {y : ℝ}
    (hy : 0 < y) :
    f₂ y / y - deriv f₂ y = -y * deriv (perCapita f₂) y ∧ 0 < f₂ y / y - deriv f₂ y := by
  have heq : f₂ y / y - deriv f₂ y = -y * deriv (perCapita f₂) y := by
    rw [hp₂.deriv_eq hf₂0 hy.le, perCapita_of_ne_zero f₂ hy.ne']; ring
  exact ⟨heq, by rw [heq]; have := hp₂.deriv_neg y hy.le; nlinarith⟩

/-- At an interior equilibrium, `a₂₂ = f₁(x_*) - d₁ - z_* f₂'(y_*) = z_* (f₂(y_*)/y_* - f₂'(y_*))
> 0` (`Arxiv_submission.tex:271`). -/
theorem a22_E_star_eq {f₁ f₂ : ℝ → ℝ} (hf₂0 : f₂ 0 = 0) (hp₂ : PerCapitaHyp f₂)
    {d₁ x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (heq : f₁ x - d₁ = perCapita f₂ y * z) :
    f₁ x - d₁ - z * deriv f₂ y = z * (f₂ y / y - deriv f₂ y) ∧ 0 < f₁ x - d₁ - z * deriv f₂ y := by
  have heq' : f₁ x - d₁ - z * deriv f₂ y = z * (f₂ y / y - deriv f₂ y) := by
    rw [heq, perCapita_of_ne_zero f₂ hy.ne']; ring
  exact ⟨heq', by rw [heq']; exact mul_pos hz (perCapita_sub_deriv_pos hf₂0 hp₂ hy).2⟩

/-! ### 6. Characteristic Coefficients Along the `x`-Branch and Local Inverse Transfer -/

/-- `P₂` evaluated along the `x`-parametric interior branch. -/
noncomputable def branchP₂ (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) : ℝ :=
  interiorP₂ f₁ f₂ d₁ x (branchY f₁ x) (branchZ f₁ f₂ d₁ x)
lemma branchP₂_def (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₂ f₁ f₂ d₁ x = interiorP₂ f₁ f₂ d₁ x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl
/-- Evaluation of `branchP₂`. -/
lemma branchP₂_apply (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₂ f₁ f₂ d₁ x = interiorP₂ f₁ f₂ d₁ x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl

/-- `P₁` evaluated along the `x`-parametric interior branch. -/
noncomputable def branchP₁ (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) : ℝ :=
  interiorP₁ f₁ f₂ d₁ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x)
lemma branchP₁_def (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₁ f₁ f₂ d₁ x =
      interiorP₁ f₁ f₂ d₁ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl
/-- Evaluation of `branchP₁`. -/
lemma branchP₁_apply (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₁ f₁ f₂ d₁ x =
      interiorP₁ f₁ f₂ d₁ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl

/-- `P₀` evaluated along the `x`-parametric interior branch. -/
noncomputable def branchP₀ (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) : ℝ :=
  interiorP₀ f₁ f₂ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x)
lemma branchP₀_def (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₀ f₁ f₂ d₁ x =
      interiorP₀ f₁ f₂ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl
/-- Evaluation of `branchP₀`. -/
lemma branchP₀_apply (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchP₀ f₁ f₂ d₁ x =
      interiorP₀ f₁ f₂ (branchD2 f₁ f₂ x) x (branchY f₁ x) (branchZ f₁ f₂ d₁ x) := by rfl

/-- Liu's discriminant `Δ` evaluated along the `x`-parametric interior branch. -/
noncomputable def branchDelta (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) : ℝ :=
  liuDelta (branchP₂ f₁ f₂ d₁) (branchP₁ f₁ f₂ d₁) (branchP₀ f₁ f₂ d₁) x
lemma branchDelta_def (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchDelta f₁ f₂ d₁ x =
      liuDelta (branchP₂ f₁ f₂ d₁) (branchP₁ f₁ f₂ d₁) (branchP₀ f₁ f₂ d₁) x := by rfl
/-- Evaluation of `branchDelta`. -/
lemma branchDelta_apply (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    branchDelta f₁ f₂ d₁ x =
      branchP₁ f₁ f₂ d₁ x * branchP₂ f₁ f₂ d₁ x - branchP₀ f₁ f₂ d₁ x := by rfl

/-- Characteristic polynomial of `hpJacobian` along the `x`-parametric interior branch. -/
theorem charpoly_hpJacobian_branch (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    (hpJacobian f₁ f₂ d₁ (branchD2 f₁ f₂ x) ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]).charpoly =
      X ^ 3 + C (branchP₂ f₁ f₂ d₁ x) * X ^ 2 +
        C (branchP₁ f₁ f₂ d₁ x) * X + C (branchP₀ f₁ f₂ d₁ x) :=
  charpoly_hpJacobian_interior (branchD2_def f₁ f₂ x).symm

/-- Hurwitz stability along the `x`-parametric branch via `branchP₂`, `branchP₀`, `branchDelta`. -/
theorem isHurwitzStable_branch_iff (f₁ f₂ : ℝ → ℝ) (d₁ x : ℝ) :
    (hpJacobian f₁ f₂ d₁ (branchD2 f₁ f₂ x) ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]).IsHurwitzStable
      ↔ 0 < branchP₂ f₁ f₂ d₁ x ∧ 0 < branchP₀ f₁ f₂ d₁ x ∧ 0 < branchDelta f₁ f₂ d₁ x := by
  rw [isHurwitzStable_interior_iff (branchD2_def f₁ f₂ x).symm, branchDelta_apply, branchP₂_def,
    branchP₁_def, branchP₀_def]
  exact ⟨fun ⟨h2, h0, hlt⟩ ↦ ⟨h2, h0, by linarith⟩, fun ⟨h2, h0, hgt⟩ ↦ ⟨h2, h0, by linarith⟩⟩

private lemma branch_pieces_differentiableAt {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    DifferentiableAt ℝ (branchY f₁) x ∧
      DifferentiableAt ℝ (branchZ f₁ f₂ d₁) x ∧
      DifferentiableAt ℝ (branchD2 f₁ f₂) x ∧
      DifferentiableAt ℝ f₁ x ∧
      DifferentiableAt ℝ (deriv f₁) x ∧
      DifferentiableAt ℝ (fun t ↦ deriv f₂ (branchY f₁ t)) x :=
  have hy := (contDiffAt_branchY hp₁ hx0).differentiableAt (by norm_num)
  ⟨hy, (contDiffAt_branchZ hf₁ hp₁ hp₂ hx0 hx1).differentiableAt (by norm_num),
    (contDiffAt_branchD2 hp₁ hf₂ hx0 hx1).differentiableAt (by norm_num),
    hf₁.differentiableAt hx0,
    differentiableAt_deriv_of_contDiffAt_two (hf₁.contDiffAt_two x hx0),
    (differentiableAt_deriv_of_contDiffAt_two
      (hf₂.contDiffAt_two _ (branchY_nonneg hp₁ hx0 hx1))).comp x hy⟩

lemma differentiableAt_branchP₂ {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DifferentiableAt ℝ (branchP₂ f₁ f₂ d₁) x := by
  obtain ⟨hy, hz, _, hf1, hf1', hf2'⟩ := branch_pieces_differentiableAt hf₁ hp₁ hf₂ hp₂ hx0 hx1
  rw [show branchP₂ f₁ f₂ d₁ = fun t ↦ -(1 - 2 * t - branchY f₁ t * deriv f₁ t + f₁ t - d₁ -
      branchZ f₁ f₂ d₁ t * deriv f₂ (branchY f₁ t)) from
    funext fun t ↦ by simp [branchP₂_def, interiorP₂_apply]]
  exact ((((((differentiableAt_const (1 : ℝ)).sub (differentiableAt_fun_id.const_mul 2)).sub
    (hy.mul hf1')).add hf1).sub (differentiableAt_const d₁)).sub (hz.mul hf2')).neg

lemma differentiableAt_branchP₁ {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DifferentiableAt ℝ (branchP₁ f₁ f₂ d₁) x := by
  obtain ⟨hy, hz, hd2, hf1, hf1', hf2'⟩ := branch_pieces_differentiableAt hf₁ hp₁ hf₂ hp₂ hx0 hx1
  rw [show branchP₁ f₁ f₂ d₁ = fun t ↦ (1 - 2 * t - branchY f₁ t * deriv f₁ t) *
      (f₁ t - d₁ - branchZ f₁ f₂ d₁ t * deriv f₂ (branchY f₁ t)) + branchY f₁ t * f₁ t *
      deriv f₁ t + branchD2 f₁ f₂ t * branchZ f₁ f₂ d₁ t * deriv f₂ (branchY f₁ t) from
    funext fun t ↦ by simp [branchP₁_def, interiorP₁_apply]]
  have ha11 := ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_fun_id.const_mul 2)).sub
    (hy.mul hf1')
  have ha22 := (hf1.sub (differentiableAt_const d₁)).sub (hz.mul hf2')
  exact ((ha11.mul ha22).add ((hy.mul hf1).mul hf1')).add ((hd2.mul hz).mul hf2')

lemma differentiableAt_branchP₀ {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DifferentiableAt ℝ (branchP₀ f₁ f₂ d₁) x := by
  obtain ⟨hy, hz, hd2, _, hf1', hf2'⟩ := branch_pieces_differentiableAt hf₁ hp₁ hf₂ hp₂ hx0 hx1
  rw [show branchP₀ f₁ f₂ d₁ = fun t ↦ -branchD2 f₁ f₂ t * branchZ f₁ f₂ d₁ t *
      deriv f₂ (branchY f₁ t) * (1 - 2 * t - branchY f₁ t * deriv f₁ t) from
    funext fun t ↦ by simp [branchP₀_def, interiorP₀_apply]]
  have ha11 := ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_fun_id.const_mul 2)).sub
    (hy.mul hf1')
  exact ((hd2.neg.mul hz).mul hf2').mul ha11

lemma differentiableAt_branchDelta {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂) {d₁ x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : DifferentiableAt ℝ (branchDelta f₁ f₂ d₁) x := by
  rw [funext (branchDelta_apply f₁ f₂ d₁)]
  exact ((differentiableAt_branchP₁ hf₁ hp₁ hf₂ hp₂ hx0 hx1).mul
    (differentiableAt_branchP₂ hf₁ hp₁ hf₂ hp₂ hx0 hx1)).sub
    (differentiableAt_branchP₀ hf₁ hp₁ hf₂ hp₂ hx0 hx1)

/-- Continuity of a left inverse `g` on `(dlo, dhi)` of a strictly anti-monotone `f` on
`(u, v)`. -/
theorem continuousAt_of_strictAntiOn_left_inv {f g : ℝ → ℝ} {u v dlo dhi d₀ : ℝ}
    (hf : StrictAntiOn f (Ioo u v)) (hd₀ : d₀ ∈ Ioo dlo dhi)
    (hg_mem : ∀ d ∈ Ioo dlo dhi, g d ∈ Ioo u v) (hfg : ∀ d ∈ Ioo dlo dhi, f (g d) = d) :
    ContinuousAt g d₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x₀ := g d₀; have hx₀ := hg_mem d₀ hd₀
  set r : ℝ := min ε (min (x₀ - u) (v - x₀))
  have hr : 0 < r := lt_min hε (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  have hr1 : r ≤ ε := min_le_left _ _
  have hr2 : r ≤ x₀ - u := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ v - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := x₀ - r / 2; let b : ℝ := x₀ + r / 2
  have ha_mem : a ∈ Ioo u v :=
    ⟨by dsimp only [a]; linarith [hx₀.2], by dsimp only [a]; linarith [hx₀.2]⟩
  have hb_mem : b ∈ Ioo u v :=
    ⟨by dsimp only [b]; linarith [hx₀.1], by dsimp only [b]; linarith [hx₀.1]⟩
  have hfa : f x₀ < f a := hf ha_mem hx₀ (by dsimp only [a]; linarith)
  have hfb : f b < f x₀ := hf hx₀ hb_mem (by dsimp only [b, x₀]; linarith)
  have hfx₀ : f x₀ = d₀ := hfg d₀ hd₀
  let δ : ℝ := min (min (d₀ - dlo) (dhi - d₀)) (min (d₀ - f b) (f a - d₀))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hd₀.1) (sub_pos.mpr hd₀.2))
    (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ d₀ - dlo := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ dhi - d₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ d₀ - f b := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ f a - d₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun {d} hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hd
  have hd_mem : d ∈ Ioo dlo dhi := ⟨by linarith, by linarith⟩
  have hfgd := hfg d hd_mem
  have hgd_mem := hg_mem d hd_mem
  have ha_lt : a < g d := by
    by_contra hle; push Not at hle; have := hf.antitoneOn hgd_mem ha_mem hle; linarith
  have hb_lt : g d < b := by
    by_contra hle; push Not at hle; have := hf.antitoneOn hb_mem hgd_mem hle; linarith
  dsimp only [a, b, x₀] at ha_lt hb_lt
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Chain rule with a local left inverse (`HasDerivAt` version via
`HasDerivAt.of_local_left_inverse`). -/
theorem hasDerivAt_comp_local_inv {f g h : ℝ → ℝ} {f' h' a : ℝ}
    (hg : ContinuousAt g a) (hf : HasDerivAt f f' (g a)) (hf' : f' ≠ 0)
    (hinv : ∀ᶠ y in 𝓝 a, f (g y) = y) (hh : HasDerivAt h h' (g a)) :
    HasDerivAt (fun y ↦ h (g y)) (h' / f') a :=
  (hh.comp a (HasDerivAt.of_local_left_inverse hg hf hf' hinv)).congr_deriv
    (div_eq_mul_inv h' f').symm

/-- Chain rule with a local left inverse (`deriv` equality version). -/
theorem deriv_comp_local_inv {f g h : ℝ → ℝ} {f' h' a : ℝ}
    (hg : ContinuousAt g a) (hf : HasDerivAt f f' (g a)) (hf' : f' ≠ 0)
    (hinv : ∀ᶠ y in 𝓝 a, f (g y) = y) (hh : HasDerivAt h h' (g a)) :
    deriv (fun y ↦ h (g y)) a = h' / f' :=
  (hasDerivAt_comp_local_inv hg hf hf' hinv hh).deriv

/-- Inverse `x`-coordinate along the upper interior branch `x_•(d₂) ∈ (xS, 1)` solving
`branchD2 f₁ f₂ x = d₂`. -/
noncomputable def branchX (f₁ f₂ : ℝ → ℝ) (xS d : ℝ) : ℝ :=
  Classical.epsilon fun x ↦ x ∈ Ioo xS 1 ∧ branchD2 f₁ f₂ x = d
lemma branchX_def (f₁ f₂ : ℝ → ℝ) (xS d : ℝ) :
    branchX f₁ f₂ xS d = Classical.epsilon fun x ↦ x ∈ Ioo xS 1 ∧ branchD2 f₁ f₂ x = d := by rfl
/-- Applied form of `branchX`. -/
lemma branchX_apply (f₁ f₂ : ℝ → ℝ) (xS d : ℝ) :
    branchX f₁ f₂ xS d = Classical.epsilon fun x ↦ x ∈ Ioo xS 1 ∧ branchD2 f₁ f₂ x = d := by rfl

/-- Membership and defining equation `branchD2 f₁ f₂ (branchX f₁ f₂ xS d) = d` on
`(0, branchD2 f₁ f₂ xS)`. -/
theorem branchX_spec {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS d : ℝ} (hxS : xS ∈ Ioo 0 1)
    (_htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hd : d ∈ Ioo 0 (branchD2 f₁ f₂ xS)) :
    branchX f₁ f₂ xS d ∈ Ioo xS 1 ∧ branchD2 f₁ f₂ (branchX f₁ f₂ xS d) = d := by
  have hcont : ContinuousOn (branchD2 f₁ f₂) (Icc xS 1) := fun x hx ↦
    (hasDerivAt_branchD2 hp₁ hf₂ (hxS.1.le.trans hx.1) hx.2).continuousAt.continuousWithinAt
  have h1 := branchD2_one (f₁ := f₁) hf₂.zero_at_zero
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc' hxS.2.le hcont ⟨h1 ▸ hd.1.le, hd.2.le⟩
  have hx_lo : xS < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by rw [← h] at hfx; linarith [hd.2]
  have hx_hi : x < 1 := lt_of_le_of_ne hxIcc.2 fun h ↦ by rw [h, h1] at hfx; linarith [hd.1]
  have hex : ∃ y, y ∈ Ioo xS 1 ∧ branchD2 f₁ f₂ y = d := ⟨x, ⟨hx_lo, hx_hi⟩, hfx⟩
  exact Classical.epsilon_spec hex

/-- Recovery `branchX f₁ f₂ xS (branchD2 f₁ f₂ x) = x` on `(xS, 1)`. -/
theorem branchX_eq_of_mem {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS x : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) (hx : x ∈ Ioo xS 1) :
    branchX f₁ f₂ xS (branchD2 f₁ f₂ x) = x := by
  have hanti := strictAntiOn_branchD2 hp₁ hf₂ hxS.1.le htanS
  have hd : branchD2 f₁ f₂ x ∈ Ioo 0 (branchD2 f₁ f₂ xS) :=
    ⟨branchD2_pos hp₁ hf₂ (hxS.1.le.trans hx.1.le) hx.2,
      hanti ⟨le_rfl, hxS.2.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩
  obtain ⟨hmem, heq⟩ := branchX_spec hp₁ hf₂ hxS htanS hd
  exact (hanti.mono Ioo_subset_Icc_self).injOn hmem hx heq

/-- Continuity of `branchX f₁ f₂ xS` on `(0, branchD2 f₁ f₂ xS)`. -/
theorem continuousAt_branchX {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS d : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hd : d ∈ Ioo 0 (branchD2 f₁ f₂ xS)) : ContinuousAt (branchX f₁ f₂ xS) d :=
  continuousAt_of_strictAntiOn_left_inv
    ((strictAntiOn_branchD2 hp₁ hf₂ hxS.1.le htanS).mono Ioo_subset_Icc_self) hd
    (fun _ hy ↦ (branchX_spec hp₁ hf₂ hxS htanS hy).1)
    (fun _ hy ↦ (branchX_spec hp₁ hf₂ hxS htanS hy).2)

/-- Strict anti-monotonicity of `branchX f₁ f₂ xS` on `(0, branchD2 f₁ f₂ xS)`. -/
theorem strictAntiOn_branchX {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1) :
    StrictAntiOn (branchX f₁ f₂ xS) (Ioo 0 (branchD2 f₁ f₂ xS)) := by
  have hanti := (strictAntiOn_branchD2 hp₁ hf₂ hxS.1.le htanS).mono Ioo_subset_Icc_self
  intro a ha b hb hab
  obtain ⟨ha_mem, ha_eq⟩ := branchX_spec hp₁ hf₂ hxS htanS ha
  obtain ⟨hb_mem, hb_eq⟩ := branchX_spec hp₁ hf₂ hxS htanS hb
  by_contra hle; push Not at hle; have := hanti.antitoneOn ha_mem hb_mem hle; linarith

/-- Differentiability and exact inverse derivative of `branchX f₁ f₂ xS`. -/
theorem hasDerivAt_branchX {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS d : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hd : d ∈ Ioo 0 (branchD2 f₁ f₂ xS)) :
    HasDerivAt (branchX f₁ f₂ xS) (deriv (branchD2 f₁ f₂) (branchX f₁ f₂ xS d))⁻¹ d := by
  obtain ⟨hx_mem, _⟩ := branchX_spec hp₁ hf₂ hxS htanS hd
  have hx0 := hxS.1.le.trans hx_mem.1.le
  exact HasDerivAt.of_local_left_inverse (continuousAt_branchX hp₁ hf₂ hxS htanS hd)
    ((hasDerivAt_branchD2 hp₁ hf₂ hx0 hx_mem.2.le).congr_deriv
      (hasDerivAt_branchD2 hp₁ hf₂ hx0 hx_mem.2.le).deriv.symm)
    (deriv_branchD2_neg_of_mem_Ioo hp₁ hf₂ hxS.1.le htanS hx_mem).ne
    (eventually_of_mem (Ioo_mem_nhds hd.1 hd.2) fun _ hy ↦ (branchX_spec hp₁ hf₂ hxS htanS hy).2)

/-- Reusable `HasDerivAt` transfer for `d ↦ h (branchX f₁ f₂ xS d)`. -/
theorem hasDerivAt_comp_branchX {f₁ f₂ h : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS d h' : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hd : d ∈ Ioo 0 (branchD2 f₁ f₂ xS)) (hh : HasDerivAt h h' (branchX f₁ f₂ xS d)) :
    HasDerivAt (fun y ↦ h (branchX f₁ f₂ xS y))
      (h' / deriv (branchD2 f₁ f₂) (branchX f₁ f₂ xS d)) d :=
  (hh.comp d (hasDerivAt_branchX hp₁ hf₂ hxS htanS hd)).congr_deriv (div_eq_mul_inv h' _).symm

/-- Reusable `deriv` transfer `d/d(d₂) h(x_•(d₂)) = h'(x_•(d₂)) / d₂'(x_•(d₂))`. -/
theorem deriv_comp_branchX {f₁ f₂ h : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS d h' : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hd : d ∈ Ioo 0 (branchD2 f₁ f₂ xS)) (hh : HasDerivAt h h' (branchX f₁ f₂ xS d)) :
    deriv (fun y ↦ h (branchX f₁ f₂ xS y)) d = h' / deriv (branchD2 f₁ f₂) (branchX f₁ f₂ xS d) :=
  (hasDerivAt_comp_branchX hp₁ hf₂ hxS htanS hd hh).deriv

end Papers.arxiv_2307_09128
