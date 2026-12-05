module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoe Shapcott, "Approximating the
   distribution of the $L_q$-norm of a random point in a $d$-dimensional cube",
   arXiv:2312.05932, https://arxiv.org/abs/2312.05932. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_05932.Basic
public import Papers.arxiv_2312_05932.EdgeworthApprox

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2312_05932.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Regime Analyses, Negativity of the Edgeworth Approximation, and Source Discrepancies

This module formalizes Sections 3 and 4 of the source preprint together with explicit disproofs
and verified repairs for the two compiled typographical/algebraic discrepancies in Section 2.2.2
of `main.tex`.

## Main declarations

* `Papers.arxiv_2312_05932.volume_cubeBallIntersection_eq_cubeBallFraction`,
  `Papers.arxiv_2312_05932.normalApproxFormula_two_sqrt_div_three`,
  `Papers.arxiv_2312_05932.tendsto_cubeBallFraction_two_sqrt_div_three`,
  `Papers.arxiv_2312_05932.tendsto_chatgptCltFormula_sqrt_div_three`,
  `Papers.arxiv_2312_05932.tendsto_cubeBallFraction_two_const`,
  `Papers.arxiv_2312_05932.tendsto_chatgptCltFormula_const`: exact intersection volume in terms
  of `cubeBallFraction` and divergence between `chatgptCltFormula` (which converges to `1`) and the
  true cube–ball fraction at the Euclidean median scale $r = \sqrt{d/3}$ (converging to $1/2$) and
  at every fixed radius $r > 0$ (converging to $0$).
* `Papers.arxiv_2312_05932.improvedNormalApprox_neg_of_lower_tail`,
  `Papers.arxiv_2312_05932.exists_pos_improvedNormalApprox_neg_five_25`,
  `Papers.arxiv_2312_05932.exists_pos_improvedNormalApprox_neg_five_50`,
  `Papers.arxiv_2312_05932.exists_pos_improvedNormalApprox_neg_ten_50`,
  `Papers.arxiv_2312_05932.exists_pos_improvedNormalApprox_neg_ten_100`,
  `Papers.arxiv_2312_05932.eventually_exists_pos_improvedNormalApprox_neg`: lower-tail
  negativity criterion for `improvedNormalApprox`, concrete positive-radius witnesses for all four
  tail parameter pairs $(q, d) \in \{(5, 25), (5, 50), (10, 50), (10, 100)\}$, and asymptotic
  existence for every $q > 1$.
* `Papers.arxiv_2312_05932.abs_sub_max_zero_le_of_nonneg`,
  `abs_sub_max_zero_lt_of_nonneg`, `abs_sub_abs_le_abs_sub_of_nonneg`,
  `tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_max_improvedNormalApprox`,
  `tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_abs_improvedNormalApprox`:
  accuracy improvements and preserved $o(d^{-1/2})$ uniform Edgeworth convergence under non-negative
  clamping ($\max(\cdot, 0)$) and absolute-value rectification ($|\cdot|$).
* `Papers.arxiv_2312_05932.cubeBallFraction_at_zero`,
  `Papers.arxiv_2312_05932.cubeBallFraction_eq_one_iff`,
  `Papers.arxiv_2312_05932.cubeBallFraction_one_half_lt_one_of_le_dim`,
  `Papers.arxiv_2312_05932.improvedApproxArg_one_half_ten_lt`: exact zero and saturation
  threshold $r \ge d^{1/q}$ for $C_{d,q,r}$, non-saturation of $q = 1/2$ on $r \in [0, d]$, and
  extreme left-tail shift for $q = 1/2, d = 10$.
* `Papers.arxiv_2312_05932.paperPhiLine309`,
  `Papers.arxiv_2312_05932.integral_paperPhiLine309_ne_one`,
  `Papers.arxiv_2312_05932.paperPhiLine309_lt_gaussianPDFReal`,
  `Papers.arxiv_2312_05932.not_tendsto_sqrt_mul_abs_paperPhiLine309`,
  `Papers.arxiv_2312_05932.paperEdgeworthStepRhs`,
  `Papers.arxiv_2312_05932.paperEdgeworthStepRhs_gaussianPDFReal_ne_line321`,
  `Papers.arxiv_2312_05932.not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_gaussianPDFReal`,
  `Papers.arxiv_2312_05932.not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_paperPhiLine309`,
  `Papers.arxiv_2312_05932.repairedEdgeworthStepRhs`,
  `Papers.arxiv_2312_05932.repairedEdgeworthStepRhs_eq_line321`,
  `Papers.arxiv_2312_05932.tendsto_sqrt_mul_abs_repairedEdgeworthStepRhs`: formal disproofs and
  repaired Edgeworth convergence theorems for lines 309 and 314 of the source preprint.

## Source correspondence

* ChatGPT asymptotic failure (§3): `volume_cubeBallIntersection_eq_cubeBallFraction`,
  `normalApproxFormula_two_sqrt_div_three`, `tendsto_cubeBallFraction_two_sqrt_div_three`,
  `tendsto_chatgptCltFormula_sqrt_div_three`, `tendsto_cubeBallFraction_two_const`,
  `tendsto_chatgptCltFormula_const`.
* Tail negativity & rectification (§4.1–§4.2): `improvedNormalApprox_neg_of_lower_tail`,
  `exists_pos_improvedNormalApprox_neg_five_25`,
  `exists_pos_improvedNormalApprox_neg_five_50`,
  `exists_pos_improvedNormalApprox_neg_ten_50`,
  `exists_pos_improvedNormalApprox_neg_ten_100`,
  `eventually_exists_pos_improvedNormalApprox_neg`, `abs_sub_max_zero_le_of_nonneg`,
  `abs_sub_max_zero_lt_of_nonneg`, `abs_sub_abs_le_abs_sub_of_nonneg`,
  `tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_max_improvedNormalApprox`,
  `tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_abs_improvedNormalApprox`.
* Saturation and $q = 1/2$ (§4.4): `cubeBallFraction_at_zero`, `cubeBallFraction_eq_one_iff`,
  `cubeBallFraction_one_half_lt_one_of_le_dim`, `improvedApproxArg_one_half_ten_lt`.
* Errata (§2.2.2 lines 309 and 314): `paperPhiLine309`, `integral_paperPhiLine309_ne_one`,
  `paperPhiLine309_lt_gaussianPDFReal`, `not_tendsto_sqrt_mul_abs_paperPhiLine309`,
  `paperEdgeworthStepRhs`, `paperEdgeworthStepRhs_gaussianPDFReal_ne_line321`,
  `not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_gaussianPDFReal`,
  `not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_paperPhiLine309`, `repairedEdgeworthStepRhs`,
  `repairedEdgeworthStepRhs_eq_line321`, `tendsto_sqrt_mul_abs_repairedEdgeworthStepRhs`.

## Formalization Notes

Disproves the unamended formulas at lines 309 and 314 (`eq:EdgeworthStep`) of
`main.tex` and verifies the repaired statements.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_05932

/-! ### §3 Intersection volume and ChatGPT asymptotic comparison -/

/-- Exact relation `vol([-1, 1]^d ∩ B_{d,q}(r)) = ENNReal.ofReal (2 ^ d * cubeBallFraction d q r)`.
-/
theorem volume_cubeBallIntersection_eq_cubeBallFraction (d : ℕ) (q r : ℝ) :
    volume (unitCube d ∩ lqBall d q r) =
      ENNReal.ofReal ((2 : ℝ) ^ d * cubeBallFraction d q r) := by
  have hfin : volume (unitCube d ∩ lqBall d q r) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_eq (volume_unitCube d)).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [cubeBallFraction_def, mul_div_cancel₀ _ h2d, ENNReal.ofReal_toReal hfin]

/-- At the Euclidean median radius `r = √(d / 3)`, `normalApproxFormula d 2 r = 1 / 2` for every
`d ≥ 1`. -/
theorem normalApproxFormula_two_sqrt_div_three {d : ℕ} (hd : 1 ≤ d) :
    normalApproxFormula d 2 (√((d : ℝ) / 3)) = 1 / 2 := by
  have hsq : (√((d : ℝ) / 3)) ^ (2 : ℝ) = (d : ℝ) / 3 := by
    rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
  rw [normalApproxFormula_def, hsq]
  have hzero : (2 + 1) * ((d : ℝ) / 3) - (d : ℝ) = 0 := by ring
  rw [hzero, mul_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- At the Euclidean median scale `r_d = √(d / 3)`, the true cube fraction `C_{d,2,r_d}`
converges to `1 / 2` as `d → ∞`. -/
theorem tendsto_cubeBallFraction_two_sqrt_div_three :
    Tendsto (fun d : ℕ ↦ cubeBallFraction d 2 (√((d : ℝ) / 3))) atTop (𝓝 (1 / 2)) := by
  have hdiff : Tendsto (fun d : ℕ ↦
      cubeBallFraction d 2 (√((d : ℝ) / 3)) - normalApproxFormula d 2 (√((d : ℝ) / 3)))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs] using
        tendsto_abs_cubeBallFraction_sub_normalApproxFormula (by norm_num)
          (fun d ↦ √((d : ℝ) / 3)) (fun d ↦ Real.sqrt_nonneg _)
  have hnorm : Tendsto (fun d : ℕ ↦ normalApproxFormula d 2 (√((d : ℝ) / 3))) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun d hd ↦
      (normalApproxFormula_two_sqrt_div_three hd).symm)
  simpa using hdiff.add hnorm

/-- At the Euclidean median scale `r_d = √(d / 3)`, ChatGPT's heuristic formula converges to `1`
(missing the true limit `1 / 2`). -/
theorem tendsto_chatgptCltFormula_sqrt_div_three :
    Tendsto (fun d : ℕ ↦ chatgptCltFormula d (√((d : ℝ) / 3))) atTop (𝓝 1) := by
  have harg : Tendsto (fun d : ℕ ↦ √((d : ℝ) / 3) * √(d : ℝ) / √2) atTop atTop := by
    have hrew : ∀ d : ℕ, √((d : ℝ) / 3) * √(d : ℝ) / √2 = (d : ℝ) / √6 := fun d ↦ by
      rw [Real.sqrt_div (Nat.cast_nonneg d), div_mul_eq_mul_div,
        Real.mul_self_sqrt (Nat.cast_nonneg d), div_div,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    simp_rw [hrew]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (Real.sqrt_pos.mpr (by norm_num))
  exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp harg

/-- For any fixed radius `r : ℝ` with `0 ≤ r`, `cubeBallFraction d 2 r → 0` as `d → ∞`. -/
theorem tendsto_cubeBallFraction_two_const {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun d : ℕ ↦ cubeBallFraction d 2 r) atTop (𝓝 0) := by
  have harg : Tendsto (fun d : ℕ ↦
      √(2 * 2 + 1) * ((2 + 1) * r ^ (2 : ℝ) - (d : ℝ)) / (2 * √(d : ℝ))) atTop atBot := by
    have hsplit : ∀ᶠ d : ℕ in atTop,
        √(2 * 2 + 1) * ((2 + 1) * r ^ (2 : ℝ) - (d : ℝ)) / (2 * √(d : ℝ)) =
          -(√5 / 2) * √(d : ℝ) + (√5 * (3 * r ^ (2 : ℝ)) / 2) * (√(d : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hsqd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
      have h5 : (2 * 2 + 1 : ℝ) = 5 := by norm_num
      have h21 : (2 + 1 : ℝ) = 3 := by norm_num
      rw [h5, h21]
      field_simp [hsqd_ne]
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      ring
    have hsqrt_top : Tendsto (fun d : ℕ ↦ √(d : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun d : ℕ ↦ -(√5 / 2) * √(d : ℝ)) atTop atBot :=
      hsqrt_top.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)) |>.congr fun _ ↦ rfl
    have h2 : Tendsto (fun d : ℕ ↦ (√5 * (3 * r ^ (2 : ℝ)) / 2) * (√(d : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (√5 * (3 * r ^ (2 : ℝ)) / 2)
    exact (h1.atBot_add h2).congr' (hsplit.mono fun _ h ↦ h.symm)
  have hnorm : Tendsto (fun d : ℕ ↦ normalApproxFormula d 2 r) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp harg
  have hdiff : Tendsto (fun d : ℕ ↦ cubeBallFraction d 2 r - normalApproxFormula d 2 r)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs] using
        tendsto_abs_cubeBallFraction_sub_normalApproxFormula (by norm_num) (fun _ ↦ r) (fun _ ↦ hr)
  simpa using hdiff.add hnorm

/-- For any fixed radius `r > 0`, ChatGPT's heuristic CLT formula converges to `1` as `d → ∞`
(while `cubeBallFraction d 2 r → 0`). -/
theorem tendsto_chatgptCltFormula_const {r : ℝ} (hr : 0 < r) :
    Tendsto (fun d : ℕ ↦ chatgptCltFormula d r) atTop (𝓝 1) := by
  have harg : Tendsto (fun d : ℕ ↦ r * √(d : ℝ) / √2) atTop atTop :=
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hr).atTop_div_const
      (Real.sqrt_pos.mpr (by norm_num))
  exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp harg

/-! ### §4.2 Lower-tail negativity and rectification of `improvedNormalApprox` -/

/-- Sufficient lower-tail condition forcing `improvedNormalApprox d q r < 0` with `0 < r`:
if `improvedApproxArg d q r = -x` for `x > 1`, `x * q < √(2 * q + 1) * √d`, and
`3 * (3 * q + 1) * √d ≤ (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1)`, then
`improvedNormalApprox d q r < 0`. -/
theorem improvedNormalApprox_neg_of_lower_tail {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q)
    {r x : ℝ} (hx1 : 1 < x) (harg : improvedApproxArg d q r = -x)
    (hineq : 3 * (3 * q + 1) * √(d : ℝ) ≤ (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1)) :
    improvedNormalApprox d q r < 0 := by
  have hx0 : 0 < x := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have h2q1_pos : 0 < 2 * q + 1 := by linarith
  have h3q1_pos : 0 < 3 * q + 1 := by linarith
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hcdf_eq : cdf (gaussianReal 0 1) (-x) = gaussianQ x := (gaussianQ_eq_cdf_neg x).symm
  have hpdf_eq : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x :=
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 x
  have hmill : gaussianQ x < gaussianPDFReal 0 1 x / x :=
    (lt_div_iff₀ hx0).mpr (by rw [mul_comm]; exact mul_gaussianQ_lt_gaussianPDFReal x)
  have hcoeff :
      (gaussianPDFReal 0 1 x) / x ≤
        ((x ^ 2 - 1) * gaussianPDFReal 0 1 x / (6 * √(d : ℝ))) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
    have hrew :
        ((x ^ 2 - 1) * gaussianPDFReal 0 1 x / (6 * √(d : ℝ))) *
            (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) =
          gaussianPDFReal 0 1 x *
            (((q - 1) * √(2 * q + 1) * (x ^ 2 - 1)) / (3 * (3 * q + 1) * √(d : ℝ))) := by
      field_simp [hsqd_pos.ne', h3q1_pos.ne']
      ring
    rw [hrew, div_eq_mul_inv (gaussianPDFReal 0 1 x) x]
    refine mul_le_mul_of_nonneg_left ?_ hφ_pos.le
    rw [inv_eq_one_div, div_le_div_iff₀ hx0 (by positivity)]
    linarith
  rw [improvedNormalApprox_def, harg, hcdf_eq, hpdf_eq]
  have hneg_sq :
      (1 - (-x) ^ 2) * gaussianPDFReal 0 1 x / (6 * √(d : ℝ)) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) =
        -(((x ^ 2 - 1) * gaussianPDFReal 0 1 x / (6 * √(d : ℝ))) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))) := by
    ring
  rw [hneg_sq]
  linarith

private lemma exists_pos_radius_of_arg_eq_neg {d : ℕ} (hd : 1 ≤ d) {q x : ℝ} (hq : 0 < q)
    (hx_lt : x * q < √(2 * q + 1) * √(d : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ improvedApproxArg d q r = -x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have h2q1_pos : 0 < 2 * q + 1 := by linarith
  have hsq2q1_pos : 0 < √(2 * q + 1) := Real.sqrt_pos.mpr h2q1_pos
  have hnum_pos : 0 < (d : ℝ) - x * (q * √(d : ℝ)) / √(2 * q + 1) := by
    rw [sub_pos, div_lt_iff₀ hsq2q1_pos]
    have hmul := mul_lt_mul_of_pos_right hx_lt hsqd_pos
    have hsqd_sq : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  have hval_pos : 0 < ((d : ℝ) - x * (q * √(d : ℝ)) / √(2 * q + 1)) / (q + 1) :=
    div_pos hnum_pos (by linarith)
  let r : ℝ := (((d : ℝ) - x * (q * √(d : ℝ)) / √(2 * q + 1)) / (q + 1)) ^ (1 / q)
  refine ⟨r, Real.rpow_pos_of_pos hval_pos _, ?_⟩
  have hr_pow : r ^ q = ((d : ℝ) - x * (q * √(d : ℝ)) / √(2 * q + 1)) / (q + 1) := by
    dsimp only [r]
    rw [← Real.rpow_mul hval_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  rw [improvedApproxArg_def, hr_pow, mul_div_cancel₀ _ (by linarith : q + 1 ≠ 0)]
  field_simp [hq.ne', hsqd_pos.ne', hsq2q1_pos.ne']
  ring

private lemma neg_tail_witness_of_sq {d : ℕ} (hd : 1 ≤ d) {q x : ℝ} (hq : 1 < q) (hx1 : 1 < x)
    (hx_sq : (x * q) ^ 2 < (2 * q + 1) * (d : ℝ))
    (hineq_sq : (3 * (3 * q + 1)) ^ 2 * (d : ℝ) ≤
      ((q - 1) * x * (x ^ 2 - 1)) ^ 2 * (2 * q + 1)) :
    ∃ r : ℝ, 0 < r ∧ improvedNormalApprox d q r < 0 := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2q1_nn : (0 : ℝ) ≤ 2 * q + 1 := by linarith
  have hx_lt : x * q < √(2 * q + 1) * √(d : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hx_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul h2q1_nn] at hlt
    exact hlt
  have hineq : 3 * (3 * q + 1) * √(d : ℝ) ≤ (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1) := by
    have h1 : (3 * (3 * q + 1) * √(d : ℝ)) ^ 2 ≤
        ((q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1)) ^ 2 := by
      have hL : (3 * (3 * q + 1) * √(d : ℝ)) ^ 2 = (3 * (3 * q + 1)) ^ 2 * (d : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hd_nn]
      have hR : ((q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1)) ^ 2 =
          ((q - 1) * x * (x ^ 2 - 1)) ^ 2 * (2 * q + 1) := by
        have hrew : (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1) =
            ((q - 1) * x * (x ^ 2 - 1)) * √(2 * q + 1) := by ring
        rw [hrew, mul_pow, Real.sq_sqrt h2q1_nn]
      rw [hL, hR]
      exact hineq_sq
    have hx_sub : 0 ≤ x ^ 2 - 1 := by nlinarith [hx1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  obtain ⟨r, hr_pos, harg⟩ := exists_pos_radius_of_arg_eq_neg hd (by linarith : 0 < q) hx_lt
  exact ⟨r, hr_pos, improvedNormalApprox_neg_of_lower_tail hd hq hx1 harg hineq⟩

/-- Positive-radius negativity witness for `q = 5`, `d = 25`. -/
theorem exists_pos_improvedNormalApprox_neg_five_25 :
    ∃ r : ℝ, 0 < r ∧ improvedNormalApprox 25 5 r < 0 :=
  neg_tail_witness_of_sq (d := 25) (q := 5) (x := 3)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Positive-radius negativity witness for `q = 5`, `d = 50`. -/
theorem exists_pos_improvedNormalApprox_neg_five_50 :
    ∃ r : ℝ, 0 < r ∧ improvedNormalApprox 50 5 r < 0 :=
  neg_tail_witness_of_sq (d := 50) (q := 5) (x := 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Positive-radius negativity witness for `q = 10`, `d = 50`. -/
theorem exists_pos_improvedNormalApprox_neg_ten_50 :
    ∃ r : ℝ, 0 < r ∧ improvedNormalApprox 50 10 r < 0 :=
  neg_tail_witness_of_sq (d := 50) (q := 10) (x := 3)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Positive-radius negativity witness for `q = 10`, `d = 100`. -/
theorem exists_pos_improvedNormalApprox_neg_ten_100 :
    ∃ r : ℝ, 0 < r ∧ improvedNormalApprox 100 10 r < 0 :=
  neg_tail_witness_of_sq (d := 100) (q := 10) (x := 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For every `q > 1` and all sufficiently large dimensions `d`, there exists `r > 0` where
`improvedNormalApprox d q r < 0`. -/
theorem eventually_exists_pos_improvedNormalApprox_neg {q : ℝ} (hq : 1 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ improvedNormalApprox d q r < 0 := by
  have h2q1 : 0 < 2 * q + 1 := by linarith
  have hq0 : 0 < q := by linarith
  let c : ℝ := √(2 * q + 1) / (2 * q)
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = (2 * q + 1) / (4 * q ^ 2) := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt h2q1.le]; ring
  let D : ℝ := max (4 / c ^ 2 + 1)
    ((3 * (3 * q + 1) / ((q - 1) * √(2 * q + 1) * c) + 1) / c ^ 2 + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt D
  refine eventually_atTop.mpr ⟨max N 1, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right N 1) hd
  have hdN : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hd
  have hd_gt : D < (d : ℝ) := lt_of_lt_of_le hN hdN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let x : ℝ := c * √(d : ℝ)
  have hx_lt : x * q < √(2 * q + 1) * √(d : ℝ) := by
    dsimp only [x, c]
    have h1 : √(2 * q + 1) / (2 * q) * √(d : ℝ) * q = (√(2 * q + 1) * √(d : ℝ)) / 2 := by
      field_simp [hq0.ne']
    rw [h1]
    linarith [mul_pos (Real.sqrt_pos.mpr h2q1) hsqd_pos]
  have hx_sq_ge : 4 ≤ x ^ 2 := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
    have h1 : 4 / c ^ 2 < (d : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_left _ _)) hd_gt
    have h2 := (div_lt_iff₀ (pow_pos hc_pos 2)).mp h1
    linarith
  have hx1 : 1 < x := by
    have : 0 < x := mul_pos hc_pos hsqd_pos
    nlinarith
  have hc3_ge : 3 * (3 * q + 1) / ((q - 1) * √(2 * q + 1) * c) ≤ x ^ 2 - 1 := by
    have hx2 : x ^ 2 = c ^ 2 * (d : ℝ) := by
      dsimp only [x]; rw [mul_pow, Real.sq_sqrt hd_pos.le, mul_comm]
    have h2 : (3 * (3 * q + 1) / ((q - 1) * √(2 * q + 1) * c) + 1) / c ^ 2 < (d : ℝ) :=
      lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hd_gt
    rw [hx2]
    have h3 := (div_lt_iff₀ (pow_pos hc_pos 2)).mp h2
    linarith
  have hineq : 3 * (3 * q + 1) * √(d : ℝ) ≤ (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1) := by
    have hden_pos : 0 < (q - 1) * √(2 * q + 1) * c := by
      have : 0 < q - 1 := sub_pos.mpr hq
      have : 0 < √(2 * q + 1) := Real.sqrt_pos.mpr h2q1
      positivity
    have hmul := mul_le_mul_of_nonneg_left hc3_ge hden_pos.le
    rw [mul_div_cancel₀ _ hden_pos.ne'] at hmul
    have hsqrt_mul := mul_le_mul_of_nonneg_right hmul hsqd_pos.le
    calc
      3 * (3 * q + 1) * √(d : ℝ)
          ≤ (q - 1) * √(2 * q + 1) * c * (x ^ 2 - 1) * √(d : ℝ) := hsqrt_mul
      _ = (q - 1) * √(2 * q + 1) * x * (x ^ 2 - 1) := by
          dsimp only [x]; ring
  obtain ⟨r, hr_pos, harg⟩ := exists_pos_radius_of_arg_eq_neg hd1 hq0 hx_lt
  exact ⟨r, hr_pos, improvedNormalApprox_neg_of_lower_tail hd1 hq hx1 harg hineq⟩

/-- Non-negative clamping `max b 0` never increases error relative to any `a ≥ 0`. -/
theorem abs_sub_max_zero_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |a - max b 0| ≤ |a - b| := by
  rcases le_or_gt 0 b with hb | hb
  · rw [max_eq_left hb]
  · rw [max_eq_right hb.le, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith

/-- Non-negative clamping strictly reduces error when `b < 0` and `a ≥ 0`. -/
theorem abs_sub_max_zero_lt_of_nonneg {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : b < 0) :
    |a - max b 0| < |a - b| := by
  rw [max_eq_right hb.le, sub_zero, abs_of_nonneg ha, abs_of_pos (by linarith)]
  linarith

/-- Taking `|b|` never increases error relative to any `a ≥ 0`. -/
theorem abs_sub_abs_le_abs_sub_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |a - (|b|)| ≤ |a - b| := by
  simpa only [abs_of_nonneg ha] using abs_abs_sub_abs_le_abs_sub a b

/-- Uniform `o(d^{-1/2})` Edgeworth convergence is preserved under clamping `max · 0`. -/
theorem tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_max_improvedNormalApprox {q : ℝ}
    (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ √(d : ℝ) * sSup (Set.range fun r : Set.Ici (0 : ℝ) ↦
        |cubeBallFraction d q r - max (improvedNormalApprox d q r) 0|))
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox hq
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _)) ?_ hsup
  refine Eventually.of_forall fun d ↦ mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  dsimp only
  have hpt : |cubeBallFraction d q r.1 - max (improvedNormalApprox d q r.1) 0| ≤
      |cubeBallFraction d q r.1 - improvedNormalApprox d q r.1| :=
    abs_sub_max_zero_le_of_nonneg (cubeBallFraction_nonneg d q r.1) _
  refine hpt.trans (le_csSup ?_ ⟨r, rfl⟩)
  refine ⟨1 + |(2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))|, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact abs_sub_improvedNormalApprox_le (cubeBallFraction_nonneg d q s.1)
    (cubeBallFraction_le_one d q s.1) d q s.1

/-- Uniform `o(d^{-1/2})` Edgeworth convergence is preserved under taking `|·|`. -/
theorem tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_abs_improvedNormalApprox {q : ℝ}
    (hq : 0 < q) :
    Tendsto (fun d : ℕ ↦ √(d : ℝ) * sSup (Set.range fun r : Set.Ici (0 : ℝ) ↦
        |cubeBallFraction d q r - (|improvedNormalApprox d q r|)|))
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_sSup_abs_cubeBallFraction_sub_improvedNormalApprox hq
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _)) ?_ hsup
  refine Eventually.of_forall fun d ↦ mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  dsimp only
  have hpt : |cubeBallFraction d q r.1 - (|improvedNormalApprox d q r.1|)| ≤
      |cubeBallFraction d q r.1 - improvedNormalApprox d q r.1| :=
    abs_sub_abs_le_abs_sub_of_nonneg (cubeBallFraction_nonneg d q r.1) _
  refine hpt.trans (le_csSup ?_ ⟨r, rfl⟩)
  refine ⟨1 + |(2 * (q - 1) * √(2 * q + 1)) / (6 * √(d : ℝ) * (3 * q + 1))|, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact abs_sub_improvedNormalApprox_le (cubeBallFraction_nonneg d q s.1)
    (cubeBallFraction_le_one d q s.1) d q s.1

/-! ### §4.4 Boundary values, saturation threshold, and $q = 1/2$ -/

/-- For `1 ≤ d` and `0 < q`, `cubeBallFraction d q 0 = 0`. -/
theorem cubeBallFraction_at_zero {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) :
    cubeBallFraction d q 0 = 0 := by
  have hsub : unitCube d ∩ lqBall d q 0 ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 0 := by
    intro x hx i _
    have hnorm := (mem_lqBall_iff d q 0 x).mp hx.2
    rw [lqNorm_le_iff_lqNormPow_le hq le_rfl, Real.zero_rpow hq.ne'] at hnorm
    have hterm : |x i| ^ q ≤ 0 := by
      calc |x i| ^ q ≤ ∑ j : Fin d, |x j| ^ q :=
            Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) q)
              (Finset.mem_univ i)
        _ = lqNormPow d q x := rfl
        _ ≤ 0 := hnorm
    have h0 : |x i| ^ q = 0 := le_antisymm hterm (Real.rpow_nonneg (abs_nonneg _) q)
    have hx_i : x i = 0 := by
      by_contra hne
      have hpos : 0 < |x i| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hne) q
      linarith
    simp [hx_i]
  have hvol0 : volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 0) = 0 := by
    rw [volume_pi_pi]
    have h0 : volume (Set.Icc (0 : ℝ) 0) = 0 := by
      rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
    simp only [h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact zero_pow (by omega)
  have hvol : volume (unitCube d ∩ lqBall d q 0) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq hvol0) bot_le
  rw [cubeBallFraction_def, hvol, ENNReal.toReal_zero, zero_div]

/-- Exact saturation criterion: for `1 ≤ d`, `0 < q`, and `0 ≤ r`, `cubeBallFraction d q r = 1`
if and only if `d ^ (1 / q) ≤ r`. -/
theorem cubeBallFraction_eq_one_iff {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    {r : ℝ} (hr : 0 ≤ r) :
    cubeBallFraction d q r = 1 ↔ (d : ℝ) ^ (1 / q) ≤ r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · intro h1
    by_contra! hlt
    have hr_pow_lt : r ^ q < (d : ℝ) := by
      have h := Real.rpow_lt_rpow hr hlt hq
      rwa [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at h
    let y : ℝ := (r ^ q + (d : ℝ)) / 2
    have hy_gt : r ^ q < y := by dsimp only [y]; linarith
    have hy_lt : y < (d : ℝ) := by dsimp only [y]; linarith
    have hy_pos : 0 < y := by
      have : 0 ≤ r ^ q := Real.rpow_nonneg hr q
      dsimp only [y]; linarith
    let a : ℝ := (y / (d : ℝ)) ^ (1 / q)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hy_pos hd_pos) _
    have ha_lt_one : a < 1 :=
      Real.rpow_lt_one (div_nonneg hy_pos.le hd_pos.le) ((div_lt_one hd_pos).mpr hy_lt)
        (div_pos one_pos hq)
    let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo a 1
    have hB_cube : B ⊆ unitCube d := fun x hx ↦ (mem_unitCube_iff d x).mpr fun i ↦
      ⟨by linarith [(hx i (Set.mem_univ i)).1], (hx i (Set.mem_univ i)).2.le⟩
    have hB_disj : Disjoint B (lqBall d q r) := by
      refine Set.disjoint_left.mpr fun x hxB hxBall ↦ ?_
      have hnorm := (lqNorm_le_iff_lqNormPow_le hq hr x).mp ((mem_lqBall_iff d q r x).mp hxBall)
      have ha_pow : a ^ q = y / (d : ℝ) := by
        dsimp only [a]
        rw [← Real.rpow_mul (div_nonneg hy_pos.le hd_pos.le), one_div_mul_cancel hq.ne',
          Real.rpow_one]
      have hsum_gt : y < lqNormPow d q x := by
        have hterm : ∀ i : Fin d, a ^ q < |x i| ^ q := fun i ↦ by
          have hxi := hxB i (Set.mem_univ i)
          have hax : a < |x i| := hxi.1.trans_le (le_abs_self _)
          exact Real.rpow_lt_rpow ha_pos.le hax hq
        have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
        have hlt_sum : ∑ _i : Fin d, a ^ q < ∑ i : Fin d, |x i| ^ q :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ha_pow, mul_div_cancel₀ y hd_pos.ne'] at hlt_sum
        exact hlt_sum
      linarith
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hB_vol : volume B = ENNReal.ofReal ((1 - a) ^ d) := by
      rw [volume_pi_pi, Real.volume_Ioo]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr ha_lt_one.le)]
    have hcube_split : volume (unitCube d ∩ lqBall d q r) + volume B ≤ volume (unitCube d) := by
      have hsub : (unitCube d ∩ lqBall d q r) ∪ B ⊆ unitCube d :=
        Set.union_subset Set.inter_subset_left hB_cube
      have hdisj : Disjoint (unitCube d ∩ lqBall d q r) B :=
        Disjoint.symm (hB_disj.mono_right Set.inter_subset_right)
      rw [← measure_union hdisj hB_meas]
      exact measure_mono hsub
    have hB_pos : 0 < (1 - a) ^ d := pow_pos (sub_pos.mpr ha_lt_one) d
    have hfin1 : volume (unitCube d ∩ lqBall d q r) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_eq (volume_unitCube d)).trans_lt
        ENNReal.ofReal_lt_top |>.ne
    have hfinB : volume B ≠ ⊤ := hB_vol ▸ ENNReal.ofReal_ne_top
    have htoReal : (volume (unitCube d ∩ lqBall d q r)).toReal + (1 - a) ^ d ≤ (2 : ℝ) ^ d := by
      have hto := ENNReal.toReal_mono (volume_unitCube d ▸ ENNReal.ofReal_ne_top) hcube_split
      rw [ENNReal.toReal_add hfin1 hfinB, hB_vol, volume_unitCube d,
        ENNReal.toReal_ofReal hB_pos.le, ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    have hfrac_lt : cubeBallFraction d q r < 1 := by
      rw [cubeBallFraction_def, div_lt_one (by positivity)]
      linarith
    linarith
  · intro hdr
    have hdr_pow : (d : ℝ) ≤ r ^ q := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hdr hq.le
      rwa [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at h
    have hinter : unitCube d ∩ lqBall d q r = unitCube d := by
      refine Set.inter_eq_left.mpr fun x hx ↦ ?_
      rw [mem_lqBall_iff, lqNorm_le_iff_lqNormPow_le hq hr]
      have hcoord : ∀ i : Fin d, |x i| ^ q ≤ 1 := fun i ↦
        Real.rpow_le_one (abs_nonneg _) (abs_le.mpr ((mem_unitCube_iff d x).mp hx i)) hq.le
      calc lqNormPow d q x = ∑ i : Fin d, |x i| ^ q := rfl
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) := by simp
        _ ≤ r ^ q := hdr_pow
    rw [cubeBallFraction_def, hinter, volume_unitCube d,
      ENNReal.toReal_ofReal (by positivity), div_self (by positivity)]

/-- For `q = 1 / 2` and `d ≥ 2`, `cubeBallFraction d (1 / 2) r < 1` on the entire interval
`0 ≤ r ≤ d` (saturation only occurs at `r ≥ d ^ 2`). -/
theorem cubeBallFraction_one_half_lt_one_of_le_dim {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr0 : 0 ≤ r) (hrd : r ≤ (d : ℝ)) :
    cubeBallFraction d (1 / 2) r < 1 := by
  have hne : cubeBallFraction d (1 / 2) r ≠ 1 := by
    rw [ne_eq, cubeBallFraction_eq_one_iff (by omega) (by norm_num) hr0]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow : (d : ℝ) ^ (1 / (1 / 2 : ℝ)) = (d : ℝ) ^ 2 := by
      rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [hpow]
    nlinarith
  exact lt_of_le_of_ne (cubeBallFraction_le_one d (1 / 2) r) hne

/-- For `q = 1 / 2` and `d = 10`, on `0 ≤ r ≤ 10`, the standardized argument
`improvedApproxArg 10 (1 / 2) r` stays strictly below `-4`. -/
theorem improvedApproxArg_one_half_ten_lt {r : ℝ} (hr0 : 0 ≤ r) (hr10 : r ≤ 10) :
    improvedApproxArg 10 (1 / 2) r < -4 := by
  have hr_sqrt : r ^ (1 / 2 : ℝ) ≤ √10 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hr0 hr10 (by positivity)
  have h10_lt : √10 < (32 / 10 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_gt : (14 / 10 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrew :
      improvedApproxArg 10 (1 / 2) r =
        √2 * ((3 / 2) * r ^ (1 / 2 : ℝ) - 10) / ((1 / 2) * √10) := by
    rw [improvedApproxArg_def]
    norm_num
  rw [hrew, div_lt_iff₀ (by positivity)]
  have hnum : √2 * ((3 / 2) * r ^ (1 / 2 : ℝ) - 10) ≤ √2 * ((3 / 2) * √10 - 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
  have hneg : (3 / 2 : ℝ) * √10 - 10 < 0 := by linarith
  have hnum_lt : √2 * ((3 / 2) * √10 - 10) < -4 * ((1 / 2) * √10) := by
    have hmul : √2 * ((3 / 2) * √10 - 10) < (14 / 10) * ((3 / 2) * √10 - 10) :=
      mul_lt_mul_of_neg_right h2_gt hneg
    linarith [hmul, h10_lt]
  exact hnum.trans_lt hnum_lt

/-! ### §2.2.2 Source Discrepancies: Disproofs and Verified Repairs (lines 309 and 314) -/

/-- Unamended standard normal PDF expression written at line 309 of
`main.tex` (missing the square root around `2 * π`). -/
def paperPhiLine309 (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(t ^ 2 / 2))

theorem paperPhiLine309_def (t : ℝ) :
    paperPhiLine309 t = (2 * Real.pi)⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
  rfl

/-- Total integral of `paperPhiLine309` equals `(√(2 * π))⁻¹ ≠ 1`. -/
theorem integral_paperPhiLine309_eq :
    ∫ t : ℝ, paperPhiLine309 t = (√(2 * Real.pi))⁻¹ := by
  have hfun : (fun t : ℝ ↦ paperPhiLine309 t) =
      fun t : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
    ext t
    rw [paperPhiLine309_def]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian (1 / 2),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hsq : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  field_simp [hsq, Real.two_pi_pos.ne']
  rw [Real.sq_sqrt Real.two_pi_pos.le]

/-- `paperPhiLine309` does not integrate to `1`, hence is not a probability density. -/
theorem integral_paperPhiLine309_ne_one : ∫ t : ℝ, paperPhiLine309 t ≠ 1 := by
  rw [integral_paperPhiLine309_eq]
  have h2pi_gt : (1 : ℝ) < √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  exact (inv_lt_one_of_one_lt₀ h2pi_gt).ne

/-- Everywhere on `ℝ`, `paperPhiLine309 t < gaussianPDFReal 0 1 t`. -/
theorem paperPhiLine309_lt_gaussianPDFReal (t : ℝ) :
    paperPhiLine309 t < gaussianPDFReal 0 1 t := by
  rw [paperPhiLine309_def, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
  have h2pi_gt : (1 : ℝ) < √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  have hinv_lt : (2 * Real.pi)⁻¹ < (√(2 * Real.pi))⁻¹ := by
    have hsq : √(2 * Real.pi) < 2 * Real.pi := by
      have hpos : 0 < √(2 * Real.pi) := by positivity
      calc √(2 * Real.pi) = √(2 * Real.pi) * 1 := (mul_one _).symm
        _ < √(2 * Real.pi) * √(2 * Real.pi) := mul_lt_mul_of_pos_left h2pi_gt hpos
        _ = 2 * Real.pi := Real.mul_self_sqrt Real.two_pi_pos.le
    exact (inv_lt_inv₀ Real.two_pi_pos (Real.sqrt_pos.mpr Real.two_pi_pos)).mpr hsq
  exact mul_lt_mul_of_pos_right hinv_lt hexp_pos

private lemma tendsto_sqrt_mul_standardized_prob_sub_cdf {q : ℝ} (hq : 0 < q) (t : ℝ) :
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    let cTrue : ℝ := (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
      (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))
    Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        (unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          cdf (gaussianReal 0 1) t))
      atTop (𝓝 cTrue) := by
  intro σ cTrue
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
  set κ₃ : ℝ := 2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)
  have hsqrt_v : σ = q / (√(2 * q + 1) * (q + 1)) := by
    dsimp only [σ]
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  have hκ3_eq : κ₃ / σ ^ 3 = 2 * (q - 1) * √(2 * q + 1) / (3 * q + 1) := by
    dsimp only [κ₃]
    rw [hsqrt_v, div_pow, mul_pow,
      show √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1.le]]
    field_simp [hq.ne', hq1.ne', h2q1.ne', h3q1.ne', hsq2q1]
  have hsup := tendsto_sqrt_mul_sSup_abs_unitInfiniteMeasure_sum_rpow_sub_edgeworth hq
  dsimp only at hsup
  have hpt_abs : Tendsto (fun d : ℕ ↦ √(d : ℝ) *
      |unitInfiniteMeasure.real {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
        (cdf (gaussianReal 0 1) t +
          (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))|)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (fun d ↦ mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_range_unitInfiniteMeasure_sub_edgeworth d q κ₃ σ) ⟨t, rfl⟩)
        (Real.sqrt_nonneg _)) hsup
  have hpt : Tendsto (fun d : ℕ ↦ √(d : ℝ) *
      (unitInfiniteMeasure.real {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
        (cdf (gaussianReal 0 1) t +
          (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine hpt_abs.congr fun d ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlim_sub : Tendsto (fun d : ℕ ↦ √(d : ℝ) *
      (unitInfiniteMeasure.real {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
        cdf (gaussianReal 0 1) t) - cTrue)
      atTop (𝓝 0) := by
    refine hpt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hsqd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    generalize unitInfiniteMeasure.real {z : ℕ → ℝ |
      (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} = p
    dsimp only [cTrue]
    rw [hκ3_eq]
    field_simp [hsqd_ne]
    ring
  simpa using hlim_sub.add_const cTrue

private lemma not_tendsto_sqrt_mul_abs_sub_of_wrong_coeff {q : ℝ} (hq : 0 < q) (t : ℝ)
    {cWrong : ℝ}
    (hne : cWrong ≠ (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
      (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))) :
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    ¬ Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t + cWrong / √(d : ℝ))|)
      atTop (𝓝 0) := by
  intro σ hlim
  set cTrue : ℝ := (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
    (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))
  have h1 := ((tendsto_sqrt_mul_standardized_prob_sub_cdf hq t).sub_const cWrong).abs
  have hrew : Tendsto (fun d : ℕ ↦ √(d : ℝ) *
      |unitInfiniteMeasure.real {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
        (cdf (gaussianReal 0 1) t + cWrong / √(d : ℝ))|)
      atTop (𝓝 |cTrue - cWrong|) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    calc
      |√(d : ℝ) * (unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          cdf (gaussianReal 0 1) t) - cWrong|
        = |√(d : ℝ) * (unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t + cWrong / √(d : ℝ)))| := by
            congr 1
            generalize unitInfiniteMeasure.real {z : ℕ → ℝ |
              (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} = p
            field_simp [hsqd_pos.ne']
            ring
      _ = √(d : ℝ) * |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t + cWrong / √(d : ℝ))| := by
            rw [abs_mul, abs_of_pos hsqd_pos]
  have hzero : |cTrue - cWrong| = 0 := tendsto_nhds_unique hrew hlim
  exact hne (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm

/-- Disproof of the `o(d^{-1/2})` Edgeworth statement when `gaussianPDFReal 0 1` is replaced by
`paperPhiLine309`, for every `q > 0` (`q ≠ 1`) and `t` (`|t| ≠ 1`). -/
theorem not_tendsto_sqrt_mul_abs_paperPhiLine309 {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {t : ℝ} (ht : |t| ≠ 1) :
    let κ₃ : ℝ := 2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    ¬ Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          (cdf (gaussianReal 0 1) t +
            (1 - t ^ 2) * paperPhiLine309 t / (6 * √(d : ℝ)) * (κ₃ / σ ^ 3))|)
      atTop (𝓝 0) := by
  intro κ₃ σ hlim
  have hq1_pos : (0 : ℝ) < q + 1 := by linarith
  have h2q1_pos : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1_pos : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1_pos).ne'
  have hsqrt_v : σ = q / (√(2 * q + 1) * (q + 1)) := by
    dsimp only [σ]
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1_pos.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1_pos.le]
  have hκ3_eq : κ₃ / σ ^ 3 = 2 * (q - 1) * √(2 * q + 1) / (3 * q + 1) := by
    dsimp only [κ₃]
    rw [hsqrt_v, div_pow, mul_pow,
      show √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1_pos.le]]
    field_simp [hq.ne', hq1_pos.ne', h2q1_pos.ne', h3q1_pos.ne', hsq2q1]
  let cWrong : ℝ := (1 - t ^ 2) * paperPhiLine309 t / 6 *
    (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))
  have ht2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0
    apply ht
    have hsq : t ^ 2 = 1 := by linarith
    exact abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp hsq)
  have hne :
      cWrong ≠ (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
        (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
    have hphi := (paperPhiLine309_lt_gaussianPDFReal t).ne
    have hcoeff_ne : 2 * (q - 1) * √(2 * q + 1) / (3 * q + 1) ≠ 0 := by
      have : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero this) hsq2q1)
        h3q1_pos.ne'
    intro heq
    apply hphi
    dsimp only [cWrong] at heq
    have h1 := mul_right_cancel₀ hcoeff_ne heq
    have h2 : (1 - t ^ 2) * paperPhiLine309 t = (1 - t ^ 2) * gaussianPDFReal 0 1 t := by
      linarith
    exact mul_left_cancel₀ ht2_ne h2
  refine not_tendsto_sqrt_mul_abs_sub_of_wrong_coeff hq t hne ?_
  refine hlim.congr fun d ↦ ?_
  congr 2
  rw [hκ3_eq]
  dsimp only [cWrong]
  ring

/-- Unamended right-hand side of equation `eq:EdgeworthStep` (line 314 of
`main.tex`), which writes `2 * q ^ 2 * (q - 1)` instead of
`2 * q ^ 3 * (q - 1)` in the numerator of the third cumulant. -/
def paperEdgeworthStepRhs (φ : ℝ → ℝ) (d : ℕ) (q t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t +
    ((1 - t ^ 2) * φ t / (6 * √(d : ℝ))) *
      (2 * q ^ 2 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)) *
      (√((2 * q + 1) * (q + 1) ^ 2 / q ^ 2)) ^ 3

theorem paperEdgeworthStepRhs_def (φ : ℝ → ℝ) (d : ℕ) (q t : ℝ) :
    paperEdgeworthStepRhs φ d q t =
      cdf (gaussianReal 0 1) t +
        ((1 - t ^ 2) * φ t / (6 * √(d : ℝ))) *
          (2 * q ^ 2 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)) *
          (√((2 * q + 1) * (q + 1) ^ 2 / q ^ 2)) ^ 3 :=
  rfl

/-- Repaired right-hand side of equation `eq:EdgeworthStep` using the correct third-cumulant
numerator `2 * q ^ 3 * (q - 1)` and the standard normal density `gaussianPDFReal 0 1`. -/
def repairedEdgeworthStepRhs (d : ℕ) (q t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t +
    ((1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ))) *
      (2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)) *
      (√((2 * q + 1) * (q + 1) ^ 2 / q ^ 2)) ^ 3

theorem repairedEdgeworthStepRhs_def (d : ℕ) (q t : ℝ) :
    repairedEdgeworthStepRhs d q t =
      cdf (gaussianReal 0 1) t +
        ((1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ))) *
          (2 * q ^ 3 * (q - 1) / ((3 * q + 1) * (2 * q + 1) * (q + 1) ^ 3)) *
          (√((2 * q + 1) * (q + 1) ^ 2 / q ^ 2)) ^ 3 :=
  rfl

private lemma paperEdgeworthStepRhs_eq (φ : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    (t : ℝ) :
    paperEdgeworthStepRhs φ d q t =
      cdf (gaussianReal 0 1) t +
        ((1 - t ^ 2) * φ t / 6 * (2 * (q - 1) * √(2 * q + 1) / (q * (3 * q + 1)))) /
          √(d : ℝ) := by
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
  have hrad : √((2 * q + 1) * (q + 1) ^ 2 / q ^ 2) = √(2 * q + 1) * (q + 1) / q := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq1.le,
      Real.sqrt_sq hq.le]
  have hpow3 : √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1.le]
  rw [paperEdgeworthStepRhs_def, hrad, div_pow, mul_pow, hpow3]
  congr 1
  field_simp [hq.ne', hq1.ne', h2q1.ne', h3q1.ne', hsqd, hsq2q1]

/-- For every `d ≥ 1`, `q > 0` (`q ≠ 1`), and `|t| ≠ 1`, the unamended `eq:EdgeworthStep`
formula (even using `gaussianPDFReal 0 1`) disagrees with the simplified line-321 expression by the
missing factor `q`. -/
theorem paperEdgeworthStepRhs_gaussianPDFReal_ne_line321 {d : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≠ 1) {t : ℝ} (ht : |t| ≠ 1) :
    paperEdgeworthStepRhs (gaussianPDFReal 0 1) d q t ≠
      cdf (gaussianReal 0 1) t +
        (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
  rw [paperEdgeworthStepRhs_eq (gaussianPDFReal 0 1) hd hq t]
  have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have ht2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0
    apply ht
    exact abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp (by linarith))
  have hφ_ne : gaussianPDFReal 0 1 t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hsub_ne : 2 * (q - 1) * √(2 * q + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hq1)) (Real.sqrt_pos.mpr h2q1).ne'
  intro heq
  have heq' :
      ((1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
            (2 * (q - 1) * √(2 * q + 1) / (q * (3 * q + 1)))) / √(d : ℝ) =
        ((1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
            (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1))) / √(d : ℝ) := by
    rw [add_left_cancel heq]
    ring
  have h1 := (div_left_inj₀ hsqd).mp heq'
  have h2 := mul_left_cancel₀ (div_ne_zero (mul_ne_zero ht2_ne hφ_ne) (by norm_num : (6 : ℝ) ≠ 0))
    h1
  rw [div_eq_div_iff (mul_ne_zero hq.ne' h3q1.ne') h3q1.ne'] at h2
  have h3 : (2 * (q - 1) * √(2 * q + 1) * (3 * q + 1)) * 1 =
      (2 * (q - 1) * √(2 * q + 1) * (3 * q + 1)) * q := by
    linarith
  exact hq1 (mul_left_cancel₀ (mul_ne_zero hsub_ne h3q1.ne') h3).symm

/-- Disproof of the `o(d^{-1/2})` Edgeworth limit for the unamended `eq:EdgeworthStep`
(`2 * q ^ 2 * (q - 1)`) using `gaussianPDFReal 0 1`, for every `q > 0` (`q ≠ 1`) and `|t| ≠ 1`. -/
theorem not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_gaussianPDFReal {q : ℝ} (hq : 0 < q)
    (hq1 : q ≠ 1) {t : ℝ} (ht : |t| ≠ 1) :
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    ¬ Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          paperEdgeworthStepRhs (gaussianPDFReal 0 1) d q t|)
      atTop (𝓝 0) := by
  intro σ hlim
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have ht2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0; exact ht (abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp (by linarith)))
  have hφ_ne : gaussianPDFReal 0 1 t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  let cWrong : ℝ := (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
    (2 * (q - 1) * √(2 * q + 1) / (q * (3 * q + 1)))
  have hne :
      cWrong ≠ (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
        (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
    dsimp only [cWrong]
    intro heq
    have h1 := mul_left_cancel₀
      (div_ne_zero (mul_ne_zero ht2_ne hφ_ne) (by norm_num : (6 : ℝ) ≠ 0)) heq
    rw [div_eq_div_iff (mul_ne_zero hq.ne' h3q1.ne') h3q1.ne'] at h1
    have hsub_ne : 2 * (q - 1) * √(2 * q + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hq1)) (Real.sqrt_pos.mpr h2q1).ne'
    have h2 : (2 * (q - 1) * √(2 * q + 1) * (3 * q + 1)) * 1 =
        (2 * (q - 1) * √(2 * q + 1) * (3 * q + 1)) * q := by
      linarith
    exact hq1 (mul_left_cancel₀ (mul_ne_zero hsub_ne h3q1.ne') h2).symm
  refine not_tendsto_sqrt_mul_abs_sub_of_wrong_coeff hq t hne ?_
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [paperEdgeworthStepRhs_eq (gaussianPDFReal 0 1) hd hq t]

/-- Disproof of the `o(d^{-1/2})` Edgeworth limit for the literal combined line-314 formula
(both `paperPhiLine309` and `2 * q ^ 2 * (q - 1)`) whenever `q > 0`, `q ≠ 1`, `|t| ≠ 1`, and
`q * √(2 * π) ≠ 1` (in particular for all `q > 1`, or `q = 2, t = 0`). -/
theorem not_tendsto_sqrt_mul_abs_paperEdgeworthStepRhs_paperPhiLine309 {q : ℝ} (hq : 0 < q)
    (hq1 : q ≠ 1) (hq_pi : q * √(2 * Real.pi) ≠ 1) {t : ℝ} (ht : |t| ≠ 1) :
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    ¬ Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          paperEdgeworthStepRhs paperPhiLine309 d q t|)
      atTop (𝓝 0) := by
  intro σ hlim
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have ht2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0; exact ht (abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp (by linarith)))
  let cWrong : ℝ := (1 - t ^ 2) * paperPhiLine309 t / 6 *
    (2 * (q - 1) * √(2 * q + 1) / (q * (3 * q + 1)))
  have hne :
      cWrong ≠ (1 - t ^ 2) * gaussianPDFReal 0 1 t / 6 *
        (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
    dsimp only [cWrong]
    intro heq
    have hcoeff_ne : 2 * (q - 1) * √(2 * q + 1) / (3 * q + 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hq1))
        (Real.sqrt_pos.mpr h2q1).ne') h3q1.ne'
    have hrew : (1 - t ^ 2) * paperPhiLine309 t / 6 *
          (2 * (q - 1) * √(2 * q + 1) / (q * (3 * q + 1))) =
        ((1 - t ^ 2) * paperPhiLine309 t / 6 / q) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
      field_simp [hq.ne', h3q1.ne']
    rw [hrew] at heq
    have h1 := mul_right_cancel₀ hcoeff_ne heq
    have h2 : (1 - t ^ 2) * (paperPhiLine309 t / q) = (1 - t ^ 2) * gaussianPDFReal 0 1 t := by
      linear_combination 6 * h1
    have h3 := mul_left_cancel₀ ht2_ne h2
    rw [paperPhiLine309_def, TauCeti.Probability.gaussianPDFReal_zero_one] at h3
    have hexp_ne : Real.exp (-(t ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have h4 : (2 * Real.pi)⁻¹ / q = (√(2 * Real.pi))⁻¹ := by
      have h3' : ((2 * Real.pi)⁻¹ / q) * Real.exp (-(t ^ 2 / 2)) =
          (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
        calc ((2 * Real.pi)⁻¹ / q) * Real.exp (-(t ^ 2 / 2))
            = (2 * Real.pi)⁻¹ * Real.exp (-(t ^ 2 / 2)) / q := by ring
          _ = _ := h3
      exact mul_right_cancel₀ hexp_ne h3'
    have h5 : √(2 * Real.pi) = q * (2 * Real.pi) := by
      have hsq2pi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      field_simp [hq.ne', Real.two_pi_pos.ne', hsq2pi_ne] at h4
      linarith
    have h6 : √(2 * Real.pi) * 1 = √(2 * Real.pi) * (q * √(2 * Real.pi)) := by
      calc √(2 * Real.pi) * 1 = √(2 * Real.pi) := mul_one _
        _ = q * (2 * Real.pi) := h5
        _ = q * (√(2 * Real.pi) * √(2 * Real.pi)) := by rw [Real.mul_self_sqrt Real.two_pi_pos.le]
        _ = √(2 * Real.pi) * (q * √(2 * Real.pi)) := by ring
    exact hq_pi (mul_left_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne' h6).symm
  refine not_tendsto_sqrt_mul_abs_sub_of_wrong_coeff hq t hne ?_
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [paperEdgeworthStepRhs_eq paperPhiLine309 hd hq t]

/-- Repaired `eq:EdgeworthStep` reduces identically to the line-321 normalized Edgeworth expansion
for every `d ≥ 1`, `q > 0`, and `t : ℝ`. -/
theorem repairedEdgeworthStepRhs_eq_line321 {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    repairedEdgeworthStepRhs d q t =
      cdf (gaussianReal 0 1) t +
        (1 - t ^ 2) * gaussianPDFReal 0 1 t / (6 * √(d : ℝ)) *
          (2 * (q - 1) * √(2 * q + 1) / (3 * q + 1)) := by
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have h3q1 : (0 : ℝ) < 3 * q + 1 := by linarith
  have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hsq2q1 : √(2 * q + 1) ≠ 0 := (Real.sqrt_pos.mpr h2q1).ne'
  have hrad : √((2 * q + 1) * (q + 1) ^ 2 / q ^ 2) = √(2 * q + 1) * (q + 1) / q := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq1.le,
      Real.sqrt_sq hq.le]
  have hpow3 : √(2 * q + 1) ^ 3 = (2 * q + 1) * √(2 * q + 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt h2q1.le]
  rw [repairedEdgeworthStepRhs_def, hrad, div_pow, mul_pow, hpow3]
  congr 1
  field_simp [hq.ne', hq1.ne', h2q1.ne', h3q1.ne', hsqd, hsq2q1]

/-- Repaired `eq:EdgeworthStep` satisfies the `o(d^{-1/2})` Edgeworth limit for every `q > 0`
and `t : ℝ`. -/
theorem tendsto_sqrt_mul_abs_repairedEdgeworthStepRhs {q : ℝ} (hq : 0 < q) (t : ℝ) :
    let σ : ℝ := √(q ^ 2 / ((2 * q + 1) * (q + 1) ^ 2))
    Tendsto (fun d : ℕ ↦ √(d : ℝ) *
        |unitInfiniteMeasure.real {z : ℕ → ℝ |
            (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} -
          repairedEdgeworthStepRhs d q t|)
      atTop (𝓝 0) := by
  intro σ
  have hlim := tendsto_sqrt_mul_abs_prob_sum_le_line321 hq t
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  have h2q1 : (0 : ℝ) < 2 * q + 1 := by linarith
  have hsqrt_v : σ = q / (√(2 * q + 1) * (q + 1)) := by
    dsimp only [σ]
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_mul h2q1.le, Real.sqrt_sq hq.le,
      Real.sqrt_sq hq1.le]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hσ_pos : 0 < σ := by rw [hsqrt_v]; positivity
  have hset :
      {z : ℕ → ℝ |
          ∑ i ∈ Finset.range d, (z i) ^ q ≤
            t * √(d : ℝ) * q / ((q + 1) * √(2 * q + 1)) + (d : ℝ) / (q + 1)} =
        {z : ℕ → ℝ |
          (∑ i ∈ Finset.range d, (z i) ^ q - (d : ℝ) / (q + 1)) / (σ * √(d : ℝ)) ≤ t} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ (mul_pos hσ_pos hsqd_pos), hsqrt_v]
    have hrhs : t * (q / (√(2 * q + 1) * (q + 1)) * √(d : ℝ)) =
        t * √(d : ℝ) * q / ((q + 1) * √(2 * q + 1)) := by ring
    rw [hrhs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, repairedEdgeworthStepRhs_eq_line321 hd hq t]

end Papers.arxiv_2312_05932
