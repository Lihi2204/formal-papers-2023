module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967 (v1),
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Papers.arxiv_2303_01967.HpMeshRefinement
public import Papers.arxiv_2303_01967.SigmoidRational

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal $hp$ Geometric Grading and General $(x^\alpha, \sigma)$ Convergence

This module formalizes the strict global optimality of the geometric mesh grading factor
$\sigma_* = (\sqrt{2} - 1)^2$ and general $(x^\alpha, \sigma)$ DeVore--Scherer tapered $hp$
layer approximation from Section 2 ("Rational approximation $\leftrightarrow$ $hp$ mesh
refinement") of Daan Huybrechs and Lloyd N. Trefethen, *Sigmoid functions and multiscale
resolution of singularities* (`arXiv:2303.01967v1`), under standard Lean axioms.

For geometric refinement with ratio $\sigma \in (0, 1)$ applied to $x^\alpha$ ($\alpha > 0$),
the $hp$ convergence rate exponent is
$E(\alpha, \sigma) = 2\alpha (-\log \sigma) \log((1 + \sqrt{\sigma}) / (1 - \sqrt{\sigma}))$.
A third-derivative Rolle-theorem sign analysis on $u = \sqrt{\sigma} \in (0, 1)$ proves that
$E(\alpha, \sigma)$ attains its strict global maximum at $\sigma_* = (\sqrt{2} - 1)^2$, with
maximum value $4\alpha (\log(\sqrt{2} + 1))^2$, strictly exceeding the dyadic grading rate
$E(1 / 2, 1 / 2) = (\log 2) \log((\sqrt{2} + 1)^2)$ for $\alpha = 1 / 2$. Furthermore, linear
degree tapering with slope $\mu(\alpha, \sigma, \rho) = \alpha (-\log \sigma) / \log \rho$ achieves
uniform accuracy $O((\sigma^\alpha)^M)$ across all geometric layers $[\sigma^{j+1}, \sigma^j]$.

## Main declarations

* `Papers.arxiv_2303_01967.geomHpRateExponent`,
  `Papers.arxiv_2303_01967.geomHpRateExponent_def`,
  `Papers.arxiv_2303_01967.geomHpRateExponent_optimalGradingFactor`,
  `Papers.arxiv_2303_01967.strictMaxOn_geomHpRateExponent_optimalGradingFactor`: exact $hp$
  convergence rate exponent for $(x^\alpha, \sigma)$ and strict global maximality at
  $\sigma_* = (\sqrt{2} - 1)^2$.
* `Papers.arxiv_2303_01967.geomHpRateExponent_one_half_one_half_lt_optimal`: exact dyadic rate
  identity $E(1 / 2, 1 / 2) = (\log 2) \log \rho_*$ and strict improvement under optimal grading
  $\sigma_* = (\sqrt{2} - 1)^2$.
* `Papers.arxiv_2303_01967.rpowLayerSlope`,
  `Papers.arxiv_2303_01967.rpowLayerSlope_def`,
  `Papers.arxiv_2303_01967.bestUniformError_rpow_geom_layer_le_of_linear_taper`: general
  $(x^\alpha, \sigma)$ DeVore--Scherer linear-tapering layer error bound.

## Source correspondence

From Section 2 (`p.tex:204-208`) of `arXiv:2303.01967v1`:
* Optimal grading ratio $\sigma_* = (\sqrt{2} - 1)^2$ and general $(x^\alpha, \sigma)$ $hp$
  convergence (`p.tex:204-208`): `geomHpRateExponent`, `geomHpRateExponent_def`,
  `geomHpRateExponent_optimalGradingFactor`,
  `strictMaxOn_geomHpRateExponent_optimalGradingFactor`,
  `geomHpRateExponent_one_half_one_half_lt_optimal`, `rpowLayerSlope`, `rpowLayerSlope_def`,
  `bestUniformError_rpow_geom_layer_le_of_linear_taper`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Polynomial Topology

namespace Papers.arxiv_2303_01967

/-! ### Optimality of $(\sqrt{2} - 1)^2$ and General $(x^\alpha, \sigma)$ $hp$ Convergence -/

section OptimalGradingAndGeneralHp

/-- Exact $hp$ rate exponent
$2\alpha (-\log \sigma) \log\bigl(\frac{1 + \sqrt{\sigma}}{1 - \sqrt{\sigma}}\bigr)$
governing geometric mesh refinement with ratio $\sigma \in (0, 1)$ for $x^\alpha$. -/
noncomputable def geomHpRateExponent (α σ : ℝ) : ℝ :=
  2 * α * (-Real.log σ) * Real.log (maxGeomBernsteinRho σ)

theorem geomHpRateExponent_def (α σ : ℝ) :
    geomHpRateExponent α σ =
      2 * α * (-Real.log σ) * Real.log (maxGeomBernsteinRho σ) := by rfl

private lemma sqrt_optimalGradingFactor :
    Real.sqrt optimalGradingFactor = Real.sqrt 2 - 1 := by
  rw [optimalGradingFactor_def]
  have hpos : 0 ≤ Real.sqrt 2 - 1 :=
    sub_nonneg.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)).le
  exact Real.sqrt_sq hpos

private lemma maxGeomBernsteinRho_optimalGradingFactor :
    maxGeomBernsteinRho optimalGradingFactor = Real.sqrt 2 + 1 := by
  rw [maxGeomBernsteinRho_def, sqrt_optimalGradingFactor]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hden : 1 - (Real.sqrt 2 - 1) ≠ 0 := by
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  field_simp [hden]; nlinarith

/-- Value of `geomHpRateExponent α` at the optimal grading factor
$\sigma_* = (\sqrt{2} - 1)^2$: $4\alpha (\log(\sqrt{2} + 1))^2$. -/
theorem geomHpRateExponent_optimalGradingFactor (α : ℝ) :
    geomHpRateExponent α optimalGradingFactor = 4 * α * (Real.log (Real.sqrt 2 + 1)) ^ 2 := by
  rw [geomHpRateExponent_def, maxGeomBernsteinRho_optimalGradingFactor]
  have hinv : optimalGradingFactor = ((Real.sqrt 2 + 1) ^ 2)⁻¹ := by
    rw [optimalGradingFactor_def, ← inv_pow]
    congr 1
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hp : Real.sqrt 2 + 1 ≠ 0 := by positivity
    field_simp [hp]; nlinarith
  rw [hinv, Real.log_inv, Real.log_pow]
  push_cast; ring

private noncomputable def optRateAuxG (u : ℝ) : ℝ :=
  (-Real.log u) * Real.log ((1 + u) / (1 - u))

private noncomputable def optRateAuxH (u : ℝ) : ℝ :=
  -(1 - u ^ 2) * Real.log ((1 + u) / (1 - u)) - 2 * u * Real.log u

private noncomputable def optRateAuxH1 (u : ℝ) : ℝ :=
  2 * u * Real.log ((1 + u) / (1 - u)) - 2 * Real.log u - 4

private noncomputable def optRateAuxH2 (u : ℝ) : ℝ :=
  2 * Real.log ((1 + u) / (1 - u)) + 4 * u / (1 - u ^ 2) - 2 / u

private lemma hasDerivAt_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1p : 1 + u ≠ 0 := by linarith
  have h1m : 1 - u ≠ 0 := by linarith
  have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
    have hraw := ((hasDerivAt_const u 1).fun_add (hasDerivAt_id u)).fun_div
      ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)) h1m
    refine hraw.congr_deriv ?_
    dsimp; ring
  have hlog : HasDerivAt Real.log ((1 + u) / (1 - u))⁻¹ ((1 + u) / (1 - u)) :=
    Real.hasDerivAt_log (div_pos (by linarith) (by linarith)).ne'
  refine (HasDerivAt.comp (h := fun x : ℝ ↦ (1 + x) / (1 - x)) u hlog hdiv).congr_deriv ?_
  field_simp [h1p, h1m, h1u]; ring

private lemma hasDerivAt_optRateAuxG {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt optRateAuxG (optRateAuxH u / (u * (1 - u ^ 2))) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hd :=
    (Real.hasDerivAt_log hu_ne).fun_neg.fun_mul (hasDerivAt_log_one_add_div_one_sub hu0 hu1)
  refine hd.congr_deriv ?_
  dsimp [optRateAuxH]
  field_simp [hu_ne, h1u_ne]; ring

private lemma hasDerivAt_optRateAuxH {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt optRateAuxH (optRateAuxH1 u) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2)) (-(0 - (2 : ℕ) * u ^ (2 - 1))) u :=
    ((hasDerivAt_const u 1).fun_sub (hasDerivAt_pow 2 u)).fun_neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log x)
      ((2 * 1) * Real.log u + (2 * u) * u⁻¹) u :=
    ((hasDerivAt_id u).const_mul 2).fun_mul (Real.hasDerivAt_log hu_ne)
  refine ((hd1.fun_mul (hasDerivAt_log_one_add_div_one_sub hu0 hu1)).fun_sub hd2).congr_deriv ?_
  dsimp [optRateAuxH1]
  field_simp [hu_ne, h1u_ne]; ring

private lemma hasDerivAt_optRateAuxH1 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt optRateAuxH1 (optRateAuxH2 u) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log ((1 + x) / (1 - x)))
      ((2 * 1) * Real.log ((1 + u) / (1 - u)) + (2 * u) * (2 / (1 - u ^ 2))) u :=
    ((hasDerivAt_id u).const_mul 2).fun_mul (hasDerivAt_log_one_add_div_one_sub hu0 hu1)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x) (2 * u⁻¹) u :=
    (Real.hasDerivAt_log hu_ne).const_mul 2
  refine ((hd1.fun_sub hd2).sub_const 4).congr_deriv ?_
  dsimp [optRateAuxH2]
  field_simp [hu_ne, h1u_ne]; ring

private lemma strictMonoOn_optRateAuxH2 : StrictMonoOn optRateAuxH2 (Set.Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun u hu ↦ ?_
  · have hcont_log : ContinuousOn (fun x : ℝ ↦ 2 * Real.log ((1 + x) / (1 - x))) (Set.Ioo 0 1) :=
      continuousOn_const.mul (ContinuousOn.log
        (ContinuousOn.div (continuousOn_const.add continuousOn_id)
          (continuousOn_const.sub continuousOn_id) fun x hx ↦ by linarith [hx.2])
        fun x hx ↦ (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne')
    have hcont_rat : ContinuousOn (fun x : ℝ ↦ 4 * x / (1 - x ^ 2)) (Set.Ioo 0 1) :=
      ContinuousOn.div (continuousOn_const.mul continuousOn_id)
        (continuousOn_const.sub (continuousOn_pow 2)) fun x hx ↦ by nlinarith [hx.1, hx.2]
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ 2 / x) (Set.Ioo 0 1) :=
      ContinuousOn.div continuousOn_const continuousOn_id fun x hx ↦ hx.1.ne'
    exact (hcont_log.add hcont_rat).sub hcont_inv
  · rw [interior_Ioo] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hu_ne : u ≠ 0 := hu0.ne'
    have h1u_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hd1 := (hasDerivAt_log_one_add_div_one_sub hu0 hu1).const_mul 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * x / (1 - x ^ 2))
        (((4 * 1) * (1 - u ^ 2) - (4 * u) * (0 - (2 : ℕ) * u ^ (2 - 1))) / (1 - u ^ 2) ^ 2) u :=
      ((hasDerivAt_id u).const_mul 4).fun_div
        ((hasDerivAt_const u 1).fun_sub (hasDerivAt_pow 2 u)) h1u_ne
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 / x)
        ((0 * u - 2 * 1) / u ^ 2) u :=
      (hasDerivAt_const u 2).fun_div (hasDerivAt_id u) hu_ne
    have hd : HasDerivAt optRateAuxH2
        (2 * (2 / (1 - u ^ 2)) +
          ((4 * 1) * (1 - u ^ 2) - (4 * u) * (0 - (2 : ℕ) * u ^ (2 - 1))) / (1 - u ^ 2) ^ 2 -
          (0 * u - 2 * 1) / u ^ 2) u :=
      (hd1.fun_add hd2).fun_sub hd3
    rw [hd.deriv]
    have hpos1 : 0 < 4 / (1 - u ^ 2) := div_pos (by norm_num) (by nlinarith)
    have hpos2 : 0 < 4 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 :=
      div_pos (by positivity) (sq_pos_of_ne_zero h1u_ne)
    have hpos3 : 0 < 2 / u ^ 2 := div_pos two_pos (sq_pos_of_pos hu0)
    have heq : 2 * (2 / (1 - u ^ 2)) +
        ((4 * 1) * (1 - u ^ 2) - (4 * u) * (0 - (2 : ℕ) * u ^ (2 - 1))) / (1 - u ^ 2) ^ 2 -
        (0 * u - 2 * 1) / u ^ 2 =
        4 / (1 - u ^ 2) + 4 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 + 2 / u ^ 2 := by
      field_simp [hu_ne, h1u_ne]; ring
    linarith

private lemma tendsto_mul_log_nhdsGT_zero_aux :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * Real.sqrt x) 0 :=
      continuousAt_const.mul (Real.continuous_sqrt.continuousAt (x := 0))
    simpa using hc.continuousWithinAt.tendsto
  have hneg : Tendsto (fun x : ℝ ↦ -(x * Real.log x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
      nlinarith [hx.1]
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1.le
      have hlog_inv : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans (by linarith)
      have hlogx : -Real.log x ≤ 2 * (Real.sqrt x)⁻¹ := by
        have h1 : -Real.log x = 2 * Real.log (Real.sqrt x)⁻¹ := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow, Real.log_inv]
          push_cast; ring
        linarith
      calc -(x * Real.log x) = x * (-Real.log x) := by ring
        _ ≤ x * (2 * (Real.sqrt x)⁻¹) := mul_le_mul_of_nonneg_left hlogx hx.1.le
        _ = Real.sqrt x ^ 2 * (2 * (Real.sqrt x)⁻¹) := by rw [hsq]
        _ = 2 * Real.sqrt x := by field_simp [hs.ne']
  simpa using hneg.neg

private noncomputable def optRateAuxHExt (u : ℝ) : ℝ :=
  if u ≤ 0 ∨ 1 ≤ u then 0 else optRateAuxH u

private lemma continuousOn_optRateAuxHExt : ContinuousOn optRateAuxHExt (Set.Icc (0 : ℝ) 1) := by
  have hIoo : ContinuousOn optRateAuxHExt (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.congr (fun u hu ↦
      (hasDerivAt_optRateAuxH hu.1 hu.2).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    dsimp [optRateAuxHExt]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact hu)
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have hlim : Tendsto optRateAuxHExt (𝓝[>] (0 : ℝ)) (𝓝 (optRateAuxHExt 0)) := by
      rw [show optRateAuxHExt 0 = 0 by simp [optRateAuxHExt]]
      refine Tendsto.congr' (f₁ := optRateAuxH) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
        dsimp [optRateAuxHExt]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact hx)).symm
      · have h1 : Tendsto (fun x : ℝ ↦ -(1 - x ^ 2) * Real.log ((1 + x) / (1 - x)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun x : ℝ ↦ -(1 - x ^ 2) * Real.log ((1 + x) / (1 - x))) 0 :=
            ContinuousAt.mul (by fun_prop)
              (ContinuousAt.log
                ((continuousAt_const.add continuousAt_id).div
                  (continuousAt_const.sub continuousAt_id) (by norm_num))
                (by norm_num))
          simpa using hc.continuousWithinAt.tendsto
        have h2 : Tendsto (fun x : ℝ ↦ 2 * (x * Real.log x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using tendsto_mul_log_nhdsGT_zero_aux.const_mul 2
        have hsub : Tendsto (fun x : ℝ ↦
            -(1 - x ^ 2) * Real.log ((1 + x) / (1 - x)) - 2 * x * Real.log x)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [mul_assoc] using h1.sub h2
        exact hsub
    exact (continuousWithinAt_Ioi_iff_Ici.mp hlim).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hlim : Tendsto optRateAuxHExt (𝓝[<] (1 : ℝ)) (𝓝 (optRateAuxHExt 1)) := by
        rw [show optRateAuxHExt 1 = 0 by simp [optRateAuxHExt]]
        refine Tendsto.congr' (f₁ := optRateAuxH) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
          dsimp [optRateAuxHExt]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact hx)).symm
        · have hrew : ∀ᶠ x in 𝓝[<] (1 : ℝ),
              -(1 - x ^ 2) * Real.log (1 + x) +
                (1 + x) * ((1 - x) * Real.log (1 - x)) - 2 * x * Real.log x =
              optRateAuxH x := by
            filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
            dsimp [optRateAuxH]
            rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
            ring
          refine Tendsto.congr' hrew ?_
          have ht1 : Tendsto (fun x : ℝ ↦ -(1 - x ^ 2) * Real.log (1 + x))
              (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have hc : ContinuousAt (fun x : ℝ ↦ -(1 - x ^ 2) * Real.log (1 + x)) 1 :=
              ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) (by norm_num))
            simpa using hc.continuousWithinAt.tendsto
          have ht2 : Tendsto (fun x : ℝ ↦ (1 + x) * ((1 - x) * Real.log (1 - x)))
              (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have h1x : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
              have hc : ContinuousAt (fun x : ℝ ↦ 1 + x) 1 := continuousAt_const.add continuousAt_id
              rw [show (2 : ℝ) = 1 + 1 by norm_num]
              exact hc.continuousWithinAt.tendsto
            have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 :=
                  continuousAt_const.sub continuousAt_id
                simpa using hc.continuousWithinAt.tendsto
              · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
                exact sub_pos.mpr hx
            simpa using h1x.mul (tendsto_mul_log_nhdsGT_zero_aux.comp hsub)
          have ht3 : Tendsto (fun x : ℝ ↦ 2 * x * Real.log x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have hc : ContinuousAt (fun x : ℝ ↦ 2 * x * Real.log x) 1 :=
              ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) one_ne_zero)
            simpa using hc.continuousWithinAt.tendsto
          simpa using (ht1.add ht2).sub ht3
      exact (continuousWithinAt_Iio_iff_Iic.mp hlim).mono Icc_subset_Iic_self
    · exact (hIoo.continuousAt (Ioo_mem_nhds hu0 hu1)).continuousWithinAt

private lemma optRateAuxH_sqrtTwoSubOne : optRateAuxH (Real.sqrt 2 - 1) = 0 := by
  set u : ℝ := Real.sqrt 2 - 1
  have hu_pos : 0 < u := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1u : 1 - u ^ 2 = 2 * u := by dsimp [u]; nlinarith
  have hdiv : (1 + u) / (1 - u) = u⁻¹ := by
    have h1 : 1 - u ≠ 0 := by
      dsimp [u]
      linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq h1]
    dsimp [u]; nlinarith
  dsimp [optRateAuxH]
  rw [h1u, hdiv, Real.log_inv]
  ring

private lemma optRateAuxH_ne_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hne : u ≠ Real.sqrt 2 - 1) : optRateAuxH u ≠ 0 := by
  intro hu_eq
  set u₀ : ℝ := Real.sqrt 2 - 1
  have hu₀_pos : 0 < u₀ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have hu₀_lt : u₀ < 1 := by
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hcont_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ContinuousOn optRateAuxHExt (Set.Icc a b) := fun ha _ hb ↦
    continuousOn_optRateAuxHExt.mono (Set.Icc_subset_Icc ha hb)
  have hderiv_sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → ∀ x ∈ Set.Ioo a b,
      HasDerivAt optRateAuxHExt (optRateAuxH1 x) x := fun ha hb x hx ↦ by
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb
    refine (hasDerivAt_optRateAuxH hx0 hx1).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
    dsimp [optRateAuxHExt]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact hy)
  have h_four_zeros : ∀ {a b c d : ℝ}, 0 ≤ a → a < b → b < c → c < d → d ≤ 1 →
      optRateAuxHExt a = 0 → optRateAuxHExt b = 0 →
      optRateAuxHExt c = 0 → optRateAuxHExt d = 0 → False := by
    intro a b c d ha hab hbc hcd hd hfa hfb hfc hfd
    obtain ⟨ξ₁, hξ₁, h1ξ₁⟩ := exists_hasDerivAt_eq_zero hab
      (hcont_sub ha hab.le (hbc.le.trans (hcd.le.trans hd))) (hfa.trans hfb.symm)
      (fun x hx ↦ hderiv_sub ha (hbc.le.trans (hcd.le.trans hd)) x hx)
    obtain ⟨ξ₂, hξ₂, h1ξ₂⟩ := exists_hasDerivAt_eq_zero hbc
      (hcont_sub (ha.trans hab.le) hbc.le (hcd.le.trans hd)) (hfb.trans hfc.symm)
      (fun x hx ↦ hderiv_sub (ha.trans hab.le) (hcd.le.trans hd) x hx)
    obtain ⟨ξ₃, hξ₃, h1ξ₃⟩ := exists_hasDerivAt_eq_zero hcd
      (hcont_sub (ha.trans (hab.le.trans hbc.le)) hcd.le hd) (hfc.trans hfd.symm)
      (fun x hx ↦ hderiv_sub (ha.trans (hab.le.trans hbc.le)) hd x hx)
    have hξ₁₂ : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
    have hξ₂₃ : ξ₂ < ξ₃ := hξ₂.2.trans hξ₃.1
    have hξ₁_in : ξ₁ ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_lt ha hξ₁.1, lt_of_lt_of_le (hξ₁₂.trans hξ₂₃) (hξ₃.2.le.trans hd)⟩
    have hξ₂_in : ξ₂ ∈ Set.Ioo 0 1 :=
      ⟨hξ₁_in.1.trans hξ₁₂, lt_of_lt_of_le hξ₂₃ (hξ₃.2.le.trans hd)⟩
    have hξ₃_in : ξ₃ ∈ Set.Ioo 0 1 :=
      ⟨hξ₂_in.1.trans hξ₂₃, lt_of_lt_of_le hξ₃.2 hd⟩
    have hcont1 : ∀ {p q : ℝ}, 0 < p → q < 1 → p ≤ q →
        ContinuousOn optRateAuxH1 (Set.Icc p q) := fun hp hq _ x hx ↦
      (hasDerivAt_optRateAuxH1 (lt_of_lt_of_le hp hx.1)
        (lt_of_le_of_lt hx.2 hq)).continuousAt.continuousWithinAt
    obtain ⟨η₁, hη₁, h2η₁⟩ := exists_hasDerivAt_eq_zero hξ₁₂
      (hcont1 hξ₁_in.1 hξ₂_in.2 hξ₁₂.le) (h1ξ₁.trans h1ξ₂.symm)
      fun x hx ↦ hasDerivAt_optRateAuxH1 (hξ₁_in.1.trans hx.1) (hx.2.trans hξ₂_in.2)
    obtain ⟨η₂, hη₂, h2η₂⟩ := exists_hasDerivAt_eq_zero hξ₂₃
      (hcont1 hξ₂_in.1 hξ₃_in.2 hξ₂₃.le) (h1ξ₂.trans h1ξ₃.symm)
      fun x hx ↦ hasDerivAt_optRateAuxH1 (hξ₂_in.1.trans hx.1) (hx.2.trans hξ₃_in.2)
    have hη₁_in : η₁ ∈ Set.Ioo 0 1 :=
      ⟨hξ₁_in.1.trans hη₁.1, hη₁.2.trans hξ₂_in.2⟩
    have hη₂_in : η₂ ∈ Set.Ioo 0 1 :=
      ⟨hξ₂_in.1.trans hη₂.1, hη₂.2.trans hξ₃_in.2⟩
    have hlt := strictMonoOn_optRateAuxH2 hη₁_in hη₂_in (hη₁.2.trans hη₂.1)
    linarith
  have h0 : optRateAuxHExt 0 = 0 := by simp [optRateAuxHExt]
  have h1 : optRateAuxHExt 1 = 0 := by simp [optRateAuxHExt]
  have hu_ext : optRateAuxHExt u = 0 := by
    dsimp [optRateAuxHExt]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hu0, hu1⟩)).trans hu_eq
  have hu₀_ext : optRateAuxHExt u₀ = 0 := by
    dsimp [optRateAuxHExt]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by push Not; exact ⟨hu₀_pos, hu₀_lt⟩)).trans
      optRateAuxH_sqrtTwoSubOne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_four_zeros le_rfl hu0 hlt hu₀_lt le_rfl h0 hu_ext hu₀_ext h1
  · exact h_four_zeros le_rfl hu₀_pos hgt hu1 le_rfl h0 hu₀_ext hu_ext h1

private lemma optRateAuxH_pos_left {u : ℝ} (hu0 : 0 < u) (hu_lt : u < Real.sqrt 2 - 1) :
    0 < optRateAuxH u := by
  set u₀ : ℝ := Real.sqrt 2 - 1
  have hq_lt : (1 / 4 : ℝ) < u₀ := by
    have : (5 / 4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    dsimp [u₀]; linarith
  have hu₀_lt : u₀ < 1 := by
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hq_pos : 0 < optRateAuxH (1 / 4) := by
    dsimp [optRateAuxH]
    have hlog53 : Real.log (5 / 3 : ℝ) < 2 / 3 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3) (by norm_num)
      linarith
    have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [show (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) = 5 / 3 by norm_num, hlog14]
    linarith
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn optRateAuxH (Set.Icc a b) :=
    fun a b ha hb x hx ↦
      (hasDerivAt_optRateAuxH (ha.trans_le hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact optRateAuxH_ne_zero hu0 (hu_lt.trans hu₀_lt) hu_lt.ne heq
  · rcases le_total u (1 / 4) with huq | hqu
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc huq
        (hcont u (1 / 4) hu0 (hq_lt.trans hu₀_lt)) ⟨hlt.le, hq_pos.le⟩
      exact optRateAuxH_ne_zero (hu0.trans_le hc.1) (hc.2.trans_lt (hq_lt.trans hu₀_lt))
        (hc.2.trans_lt hq_lt).ne hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hqu
        (hcont (1 / 4) u (by norm_num) (hu_lt.trans hu₀_lt)) ⟨hlt.le, hq_pos.le⟩
      exact optRateAuxH_ne_zero ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hc.1)
        (hc.2.trans_lt (hu_lt.trans hu₀_lt)) (hc.2.trans_lt hu_lt).ne hce

private lemma optRateAuxH_neg_right {u : ℝ} (hu_gt : Real.sqrt 2 - 1 < u) (hu1 : u < 1) :
    optRateAuxH u < 0 := by
  set u₀ : ℝ := Real.sqrt 2 - 1
  have hu₀_pos : 0 < u₀ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have hh_gt : u₀ < 1 / 2 := by
    have : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp [u₀]; linarith
  have hh_neg : optRateAuxH (1 / 2) < 0 := by
    dsimp [optRateAuxH]
    have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    have hlog3 : Real.log 2 + 1 / 3 ≤ Real.log 3 := by
      rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      linarith
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num, one_div, Real.log_inv]
    linarith
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn optRateAuxH (Set.Icc a b) :=
    fun a b ha hb x hx ↦
      (hasDerivAt_optRateAuxH (ha.trans_le hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  by_contra! hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · exact optRateAuxH_ne_zero (hu₀_pos.trans hu_gt) hu1 hu_gt.ne' heq.symm
  · rcases le_total u (1 / 2) with huh | hhu
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' huh
        (hcont u (1 / 2) (hu₀_pos.trans hu_gt) (by norm_num)) ⟨hh_neg.le, hgt.le⟩
      exact optRateAuxH_ne_zero (hu₀_pos.trans (hu_gt.trans_le hc.1))
        (hc.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) (hu_gt.trans_le hc.1).ne' hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hhu
        (hcont (1 / 2) u (by norm_num) hu1) ⟨hh_neg.le, hgt.le⟩
      exact optRateAuxH_ne_zero ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.1)
        (hc.2.trans_lt hu1) (hh_gt.trans_le hc.1).ne' hce

private lemma strictMaxOn_optRateAuxG {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hne : u ≠ Real.sqrt 2 - 1) : optRateAuxG u < optRateAuxG (Real.sqrt 2 - 1) := by
  set u₀ : ℝ := Real.sqrt 2 - 1
  have hu₀_pos : 0 < u₀ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have hu₀_lt : u₀ < 1 := by
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn optRateAuxG (Set.Icc a b) :=
    fun a b ha hb x hx ↦
      (hasDerivAt_optRateAuxG (ha.trans_le hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope optRateAuxG
      (fun x ↦ optRateAuxH x / (x * (1 - x ^ 2))) hlt (hcont u u₀ hu0 hu₀_lt)
      fun x hx ↦ hasDerivAt_optRateAuxG (hu0.trans hx.1) (hx.2.trans hu₀_lt)
    have hξ0 : 0 < ξ := hu0.trans hξ.1
    have hξ1 : ξ < 1 := hξ.2.trans hu₀_lt
    have hden : 0 < ξ * (1 - ξ ^ 2) := mul_pos hξ0 (by nlinarith)
    have hpos : 0 < (optRateAuxG u₀ - optRateAuxG u) / (u₀ - u) := by
      rw [← hslope]
      exact div_pos (optRateAuxH_pos_left hξ0 hξ.2) hden
    have hdiff := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos
    linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope optRateAuxG
      (fun x ↦ optRateAuxH x / (x * (1 - x ^ 2))) hgt (hcont u₀ u hu₀_pos hu1)
      fun x hx ↦ hasDerivAt_optRateAuxG (hu₀_pos.trans hx.1) (hx.2.trans hu1)
    have hξ0 : 0 < ξ := hu₀_pos.trans hξ.1
    have hξ1 : ξ < 1 := hξ.2.trans hu1
    have hden : 0 < ξ * (1 - ξ ^ 2) := mul_pos hξ0 (by nlinarith)
    have hneg : (optRateAuxG u - optRateAuxG u₀) / (u - u₀) < 0 := by
      rw [← hslope]
      exact div_neg_of_neg_of_pos (optRateAuxH_neg_right hξ.1 hξ1) hden
    have hdiff := (div_neg_iff.mp hneg).resolve_left
      (fun h ↦ by linarith [h.2, sub_pos.mpr hgt])
    linarith

private lemma geomHpRateExponent_sq_eq (α : ℝ) {u : ℝ} (hu : 0 < u) :
    geomHpRateExponent α (u ^ 2) = 4 * α * optRateAuxG u := by
  rw [geomHpRateExponent_def, maxGeomBernsteinRho_def, Real.sqrt_sq hu.le, Real.log_pow]
  dsimp [optRateAuxG]
  ring

/-- **Strict global optimality of $(\sqrt{2} - 1)^2$**: for every singularity exponent
$\alpha > 0$ and every geometric grading factor
$\sigma \in (0, 1) \setminus \{(\sqrt{2} - 1)^2\}$,
`geomHpRateExponent α σ < geomHpRateExponent α optimalGradingFactor`. -/
theorem strictMaxOn_geomHpRateExponent_optimalGradingFactor {α : ℝ} (hα : 0 < α) :
    ∀ σ ∈ Set.Ioo (0 : ℝ) 1, σ ≠ optimalGradingFactor →
      geomHpRateExponent α σ < geomHpRateExponent α optimalGradingFactor := by
  intro σ hσ hne
  set u : ℝ := Real.sqrt σ
  set u₀ : ℝ := Real.sqrt 2 - 1
  have hu0 : 0 < u := Real.sqrt_pos.mpr hσ.1
  have hu1 : u < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hσ.2)
  have hu_sq : u ^ 2 = σ := Real.sq_sqrt hσ.1.le
  have hu₀_sq : u₀ ^ 2 = optimalGradingFactor := optimalGradingFactor_def.symm
  have hune : u ≠ u₀ := fun heq ↦ hne (by rw [← hu_sq, ← hu₀_sq, heq])
  have hu₀_pos : 0 < u₀ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  rw [← hu_sq, ← hu₀_sq, geomHpRateExponent_sq_eq α hu0, geomHpRateExponent_sq_eq α hu₀_pos]
  exact mul_lt_mul_of_pos_left (strictMaxOn_optRateAuxG hu0 hu1 hune) (by positivity)

/-- For $\alpha = 1 / 2$ and dyadic grading $\sigma = 1 / 2$, `geomHpRateExponent (1 / 2) (1 / 2)`
equals $(\log 2) \log((\sqrt{2} + 1)^2)$ and is strictly smaller than the optimal geometric
grading exponent `geomHpRateExponent (1 / 2) optimalGradingFactor`. -/
theorem geomHpRateExponent_one_half_one_half_lt_optimal :
    Real.log 2 * Real.log optimalSqrtBernsteinRho = geomHpRateExponent (1 / 2) (1 / 2) ∧
      geomHpRateExponent (1 / 2) (1 / 2) < geomHpRateExponent (1 / 2) optimalGradingFactor := by
  have h1 : Real.log 2 * Real.log optimalSqrtBernsteinRho = geomHpRateExponent (1 / 2) (1 / 2) := by
    rw [geomHpRateExponent_def, maxGeomBernsteinRho_one_half,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  refine ⟨h1, strictMaxOn_geomHpRateExponent_optimalGradingFactor (by norm_num) (1 / 2)
    ⟨by norm_num, by norm_num⟩ ?_⟩
  intro heq
  have hlt := optimalGradingFactor_bounds.2
  linarith

/-- Linear degree-tapering slope
$\mu(\alpha, \sigma, \rho) = \frac{\alpha (-\log \sigma)}{\log \rho}$
for general $(x^\alpha, \sigma)$ geometric $hp$ mesh refinement. -/
noncomputable def rpowLayerSlope (α σ ρ : ℝ) : ℝ :=
  α * (-Real.log σ) / Real.log ρ

theorem rpowLayerSlope_def (α σ ρ : ℝ) :
    rpowLayerSlope α σ ρ = α * (-Real.log σ) / Real.log ρ := by rfl

/-- **General $(x^\alpha, \sigma)$ DeVore–Scherer Step 4**: on geometric layers
$[\sigma^{j+1}, \sigma^j]$ ($0 < \sigma < 1$, $\alpha > 0$), linearly tapered polynomial degrees
$\lceil \mu(\alpha, \sigma, \rho) (M - j) \rceil$
($1 < \rho < \frac{1 + \sqrt{\sigma}}{1 - \sqrt{\sigma}}$)
achieve uniform accuracy $O((\sigma^\alpha)^M)$ across all layers $j < M$. -/
theorem bestUniformError_rpow_geom_layer_le_of_linear_taper {α σ ρ : ℝ} (hα : 0 < α)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hρ1 : 1 < ρ) (hρ2 : ρ < maxGeomBernsteinRho σ) :
    ∃ K > 0, ∀ (M : ℕ) (j : Fin M),
      Polynomial.bestUniformError (σ ^ (j.1 + 1)) (σ ^ j.1)
          (Nat.ceil (rpowLayerSlope α σ ρ * ((M - j.1 : ℕ) : ℝ)))
          (rpowOnIcc α (σ ^ (j.1 + 1)) (σ ^ j.1) hα (by positivity)) ≤
        K * (σ ^ α) ^ M := by
  obtain ⟨K, hK, hstep3⟩ := exists_exp_poly_approx_rpow_sigma_one hα hσ0 hσ1 hρ1 hρ2
  refine ⟨K, hK, fun M j ↦ ?_⟩
  let m : ℕ := M - j.1
  let d : ℕ := Nat.ceil (rpowLayerSlope α σ ρ * (m : ℝ))
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hrho_le : ρ ^ (-(d : ℤ)) ≤ (σ ^ α) ^ m := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast ρ d, Real.rpow_def_of_pos hρ0, ← Real.exp_neg,
      ← Real.rpow_natCast (σ ^ α) m, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hσ0 α),
      Real.log_rpow hσ0, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.le_ceil (rpowLayerSlope α σ ρ * (m : ℝ))) hlogρ.le
    have hcancel : rpowLayerSlope α σ ρ * (m : ℝ) * Real.log ρ = α * (-Real.log σ) * (m : ℝ) := by
      rw [rpowLayerSlope_def]; field_simp [hlogρ.ne']
    linarith
  have hpow_add : (σ ^ α) ^ j.1 * (σ ^ α) ^ m = (σ ^ α) ^ M := by
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  calc Polynomial.bestUniformError (σ ^ (j.1 + 1)) (σ ^ j.1) d
        (rpowOnIcc α (σ ^ (j.1 + 1)) (σ ^ j.1) hα (by positivity))
      = (σ ^ α) ^ j.1 *
          Polynomial.bestUniformError σ 1 d (rpowOnIcc α σ 1 hα hσ0.le) :=
        bestUniformError_rpow_geom_layer hα hσ0 j.1 d
    _ ≤ (σ ^ α) ^ j.1 * (K * ρ ^ (-(d : ℤ))) := by
        gcongr; exact hstep3 d
    _ ≤ (σ ^ α) ^ j.1 * (K * (σ ^ α) ^ m) := by
        gcongr
    _ = K * ((σ ^ α) ^ j.1 * (σ ^ α) ^ m) := by ring
    _ = K * (σ ^ α) ^ M := by rw [hpow_add]

end OptimalGradingAndGeneralHp

end Papers.arxiv_2303_01967
