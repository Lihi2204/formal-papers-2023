module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Analytic Foundations: Hoeffding, Empirical-Bernstein, and Control Variates

This module formalizes the self-contained analytic, convex-optimization, and moment-generating
inequalities underlying the non-negative supermartingales and variance-reduced control-variate
estimators of `arXiv:2305.06884v1` ("Risk-limiting Financial Audits via Weighted Sampling without
Replacement"):

1. **Hoeffding CGF and finite-distribution Hoeffding MGF bound**:
   the Hoeffding cumulant-like function `psiH c lam = lam ^ 2 * c ^ 2 / 8` and the finite-support
   centered exponential moment inequality for bounded random variables on `[a, b]`.
2. **Empirical-Bernstein CGF and Fan's exponential inequality**:
   the empirical-Bernstein cumulant-like function
   `psiE c lam = (-Real.log (1 - c * lam) - c * lam) / c ^ 2`, monotonicity of the helper function
   `fanHelperH x = (Real.log (1 + x) - x) / (x ^ 2 / 2)` on `(-1, ∞)`, the normalized and
   unnormalized forms of Fan's pointwise exponential inequality, a counterexample showing that the
   unnormalized printed formula without `/ c ^ 2` fails when `c = 1 / 2 < 1`, and the one-step
   finite-distribution empirical-Bernstein supermartingale increment inequality.
3. **Classical control variates, hindsight/predictable denominator minimizers, and OLS risk vs.
   correlation**:
   the linear control-variate estimator `controlVariateEst`, its unbiasedness and quadratic
   second-moment expansion `varianceControlVariateQuad`, variance minimization at
   `optControlVariateBeta`, the empirical denominator sum `cvDenomSum` with unconstrained,
   `[-1, 1]`-clamped, and predictable minimizers, and the ordinary-least-squares identity
   `ρ ^ 2 = 1 - MSE / S_y`.

## Main declarations

* `Papers.arxiv_2305_06884.psiH`, `Papers.arxiv_2305_06884.finite_hoeffding_mgf_le`,
  `Papers.arxiv_2305_06884.finite_hoeffding_mgf_sub_psiH_le_one`
* `Papers.arxiv_2305_06884.psiE`, `Papers.arxiv_2305_06884.fanHelperH`,
  `Papers.arxiv_2305_06884.monotoneOn_fanHelperH`, `Papers.arxiv_2305_06884.lemma_Fan`,
  `lemma_Fan_log_form`, `lemma_Fan_unnormalized_of_one_le`,
  `Papers.arxiv_2305_06884.counterexample_lemma_Fan_unnormalized`,
  `Papers.arxiv_2305_06884.finite_eb_mgf_le_one`
* `controlVariateEst`, `integral_controlVariateEst`,
  `varianceControlVariateQuad`, `optControlVariateBeta`,
  `Papers.arxiv_2305_06884.integral_sub_controlVariateEst_sq_eq`,
  `Papers.arxiv_2305_06884.varianceControlVariateQuad_opt_eq`,
  `Papers.arxiv_2305_06884.varianceControlVariateQuad_opt_le`,
  `Papers.arxiv_2305_06884.varianceControlVariateQuad_opt_le_self`
* `Papers.arxiv_2305_06884.cvDenomSum`, `Papers.arxiv_2305_06884.unconstrainedOptBeta`,
  `Papers.arxiv_2305_06884.clampedOptBeta`, `Papers.arxiv_2305_06884.predictableOptBeta`,
  `Papers.arxiv_2305_06884.cvDenomSum_unconstrainedOptBeta_le`,
  `Papers.arxiv_2305_06884.clampedOptBeta_mem_Icc`,
  `Papers.arxiv_2305_06884.cvDenomSum_clampedOptBeta_le`,
  `Papers.arxiv_2305_06884.predictableOptBeta_mem_Icc`
* `Papers.arxiv_2305_06884.olsCorrelationSq`, `Papers.arxiv_2305_06884.olsMinMSE`,
  `Papers.arxiv_2305_06884.olsEmpiricalMSE_at_optSlope_eq`,
  `Papers.arxiv_2305_06884.olsMinMSE_le_empiricalMSE`,
  `Papers.arxiv_2305_06884.olsCorrelationSq_eq_one_sub_mse_div`

## Source correspondence

* `tex/appendix.tex`, Section D.1 (`\label{subsec:hoeffding-cs}`, lines 100–117): `psiH`,
  `finite_hoeffding_mgf_le`,
  `finite_hoeffding_mgf_sub_psiH_le_one`.
* `tex/appendix.tex`, Section D.2 (`\label{prop:EBNSM}`, lines 125–182): `psiE`, `fanHelperH`,
  `monotoneOn_fanHelperH`, `lemma_Fan`, `lemma_Fan_log_form`,
  `lemma_Fan_unnormalized_of_one_le`, `counterexample_lemma_Fan_unnormalized`,
  `finite_eb_mgf_le_one`.
* `tex/main_arxiv.tex`, Section 4 (`\label{sec:side information}`, lines 374–375 and 410–424):
  `controlVariateEst`,
  `integral_controlVariateEst`, `varianceControlVariateQuad`, `optControlVariateBeta`,
  `integral_sub_controlVariateEst_sq_eq`, `varianceControlVariateQuad_opt_eq`,
  `varianceControlVariateQuad_opt_le`, `varianceControlVariateQuad_opt_le_self`,
  `cvDenomSum`, `unconstrainedOptBeta`, `clampedOptBeta`, `predictableOptBeta`,
  `cvDenomSum_unconstrainedOptBeta_le`, `cvDenomSum_clampedOptBeta_le`, `olsCorrelationSq`,
  `olsMinMSE`, `olsEmpiricalMSE_at_optSlope_eq`, `olsCorrelationSq_eq_one_sub_mse_div`.

## Formalization Notes

* In `\label{lemma:Fan}` (`appendix.tex`, Equation (53), line 150), the displayed formula writes
  `1 + \lambda \xi \ge \exp(\lambda \xi + \xi^2(\log(1 - c\lambda) + c\lambda))`, omitting the
  `1 / c^2` normalization factor present in the definition of `\psi_E^c` (line 129) and in the
  proof's last displayed equivalence `(\log(1 + \lambda \xi) - \lambda \xi)/\xi^2 \ge
  (\log(1 - c\lambda) + c\lambda)/c^2` (line 160). We formalize the exact `c`-normalized inequality
  used downstream (`lemma_Fan` and `lemma_Fan_log_form`), show that the unnormalized displayed
  inequality holds whenever `1 \le c` (`lemma_Fan_unnormalized_of_one_le`), and exhibit a
  concrete counterexample at `c = 1 / 2`, `\lambda = 1`, `\xi = -1 / 2` when `0 < c < 1`
  (`counterexample_lemma_Fan_unnormalized`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_06884

/-! ### 1. Hoeffding CGF and finite-distribution Hoeffding MGF bound -/

section Hoeffding

/-- Hoeffding cumulant-like function `psiH c lam = lam ^ 2 * c ^ 2 / 8` for scale parameter `c`
and tilt parameter `lam`. -/
def psiH (c lam : ℝ) : ℝ :=
  lam ^ 2 * c ^ 2 / 8

/-- Definitional unfolding of `Papers.arxiv_2305_06884.psiH`. -/
theorem psiH_def (c lam : ℝ) : psiH c lam = lam ^ 2 * c ^ 2 / 8 :=
  rfl

@[simp, grind =]
theorem psiH_zero_left (lam : ℝ) : psiH 0 lam = 0 := by
  simp [psiH_def]

@[simp, grind =]
theorem psiH_zero_right (c : ℝ) : psiH c 0 = 0 := by
  simp [psiH_def]

@[simp, grind =]
theorem psiH_neg (c lam : ℝ) : psiH c (-lam) = psiH c lam := by
  simp [psiH_def]

/-- Nonnegativity of `Papers.arxiv_2305_06884.psiH c lam` for all `c, lam : ℝ`. -/
theorem psiH_nonneg (c lam : ℝ) : 0 ≤ psiH c lam := by
  rw [psiH_def]
  positivity

/-- Monotonicity of `psiH c lam` with respect to the scale parameter `c ≥ 0`. -/
theorem psiH_mono_c {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (lam : ℝ) :
    psiH c₁ lam ≤ psiH c₂ lam := by
  rw [psiH_def, psiH_def]
  gcongr

private lemma chord_eval_le_exp_add_psiH {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b)
    (lam : ℝ) :
    (b * Real.exp (lam * a) - a * Real.exp (lam * b)) / (b - a) +
        (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a) * y ≤
      Real.exp (lam * y + psiH (b - a) lam) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hchord := TauCeti.Probability.chord_le_exp (sub_nonpos.mpr hy.1) (sub_nonneg.mpr hy.2)
    (sub_lt_sub_right hab y) lam
  rw [show (b - y) - (a - y) = b - a by ring] at hchord
  rw [show ((‖b - a‖₊ / 2) ^ 2 : ℝ) * lam ^ 2 / 2 = psiH (b - a) lam by
    rw [psiH_def, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hba]; ring] at hchord
  have h1 : Real.exp (lam * y) * Real.exp (lam * (a - y)) = Real.exp (lam * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (lam * y) * Real.exp (lam * (b - y)) = Real.exp (lam * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (b * Real.exp (lam * a) - a * Real.exp (lam * b)) / (b - a) +
      (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a) * y =
      Real.exp (lam * y) *
        (((b - y) * Real.exp (lam * (a - y)) -
          (a - y) * Real.exp (lam * (b - y))) / (b - a)) := by
    rw [← h1, ← h2]; field_simp [hba.ne']; ring
  rw [hfac, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hchord (Real.exp_pos _).le

/-- **Finite-distribution Hoeffding MGF bound**: for any finite index set `S`, probability weights
`q` on `S` (`q i ≥ 0`, `∑ i ∈ S, q i = 1`), values `X i ∈ [a, b]` (`a ≤ b`), and tilt `lam : ℝ`,
`∑ i ∈ S, q i * exp (lam * (X i - ∑ j ∈ S, q j * X j)) ≤ exp (psiH (b - a) lam)`. -/
theorem finite_hoeffding_mgf_le {ι : Type*} (S : Finset ι) (q X : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hq_nn : ∀ i ∈ S, 0 ≤ q i) (hq_sum : ∑ i ∈ S, q i = 1)
    (hX_mem : ∀ i ∈ S, X i ∈ Set.Icc a b) (lam : ℝ) :
    (∑ i ∈ S, q i * Real.exp (lam * (X i - ∑ j ∈ S, q j * X j))) ≤
      Real.exp (psiH (b - a) lam) := by
  let μ : ℝ := ∑ j ∈ S, q j * X j
  have hμ_lo : a ≤ μ := by
    calc
      a = ∑ i ∈ S, q i * a := by rw [← Finset.sum_mul, hq_sum, one_mul]
      _ ≤ ∑ i ∈ S, q i * X i :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX_mem i hi).1 (hq_nn i hi)
  have hμ_hi : μ ≤ b := by
    calc
      ∑ i ∈ S, q i * X i ≤ ∑ i ∈ S, q i * b :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX_mem i hi).2 (hq_nn i hi)
      _ = b := by rw [← Finset.sum_mul, hq_sum, one_mul]
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hμ_eq : μ = a := le_antisymm hμ_hi hμ_lo
    have hsum_eq : (∑ i ∈ S, q i * Real.exp (lam * (X i - μ))) = 1 := by
      calc
        (∑ i ∈ S, q i * Real.exp (lam * (X i - μ))) = ∑ i ∈ S, q i * 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hXi : X i = a := le_antisymm (hX_mem i hi).2 (hX_mem i hi).1
          simp [hXi, hμ_eq]
        _ = 1 := by simp [hq_sum]
    simp [μ, hsum_eq]
  · let c₀ : ℝ := (b * Real.exp (lam * a) - a * Real.exp (lam * b)) / (b - a)
    let c₁ : ℝ := (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a)
    have hsum_exp : (∑ i ∈ S, q i * Real.exp (lam * X i)) ≤ c₀ + c₁ * μ := by
      calc
        (∑ i ∈ S, q i * Real.exp (lam * X i)) ≤ ∑ i ∈ S, q i * (c₀ + c₁ * X i) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (Real.exp_mul_le_add_mul hab_lt (hX_mem i hi) lam)
              (hq_nn i hi)
        _ = (∑ i ∈ S, q i) * c₀ + c₁ * (∑ i ∈ S, q i * X i) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = c₀ + c₁ * μ := by rw [hq_sum, one_mul]
    have hchord := chord_eval_le_exp_add_psiH hab_lt ⟨hμ_lo, hμ_hi⟩ lam
    have hbound : (∑ i ∈ S, q i * Real.exp (lam * X i)) ≤
        Real.exp (lam * μ + psiH (b - a) lam) := hsum_exp.trans hchord
    have hfac : (∑ i ∈ S, q i * Real.exp (lam * (X i - μ))) =
        (∑ i ∈ S, q i * Real.exp (lam * X i)) * Real.exp (-lam * μ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfac]
    calc
      (∑ i ∈ S, q i * Real.exp (lam * X i)) * Real.exp (-lam * μ) ≤
          Real.exp (lam * μ + psiH (b - a) lam) * Real.exp (-lam * μ) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = Real.exp (psiH (b - a) lam) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **One-step Hoeffding supermartingale increment inequality**: for any finite index set `S`,
probability weights `q` on `S`, values `X i ∈ [a, b]` with `a ≤ b` and `b - a ≤ c`, and tilt
`lam : ℝ`,
`∑ i ∈ S, q i * exp (lam * (X i - ∑ j ∈ S, q j * X j) - psiH c lam) ≤ 1`. -/
theorem finite_hoeffding_mgf_sub_psiH_le_one {ι : Type*} (S : Finset ι) (q X : ι → ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b - a ≤ c)
    (hq_nn : ∀ i ∈ S, 0 ≤ q i) (hq_sum : ∑ i ∈ S, q i = 1)
    (hX_mem : ∀ i ∈ S, X i ∈ Set.Icc a b) (lam : ℝ) :
    (∑ i ∈ S, q i * Real.exp (lam * (X i - ∑ j ∈ S, q j * X j) - psiH c lam)) ≤ 1 := by
  let μ : ℝ := ∑ j ∈ S, q j * X j
  have hfac : (∑ i ∈ S, q i * Real.exp (lam * (X i - μ) - psiH c lam)) =
      (∑ i ∈ S, q i * Real.exp (lam * (X i - μ))) * Real.exp (-psiH c lam) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  rw [hfac]
  have hmgf := finite_hoeffding_mgf_le S q X hab hq_nn hq_sum hX_mem lam
  have hmono := psiH_mono_c (sub_nonneg.mpr hab) hbc lam
  calc
    (∑ i ∈ S, q i * Real.exp (lam * (X i - μ))) * Real.exp (-psiH c lam) ≤
        Real.exp (psiH (b - a) lam) * Real.exp (-psiH c lam) :=
      mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (psiH c lam) * Real.exp (-psiH c lam) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmono) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end Hoeffding

/-! ### 2. Empirical-Bernstein CGF, Fan's inequality, and finite-distribution EB bound -/

section EmpiricalBernstein

/-- Empirical-Bernstein cumulant-like function
`psiE c lam = (-Real.log (1 - c * lam) - c * lam) / c ^ 2`. -/
def psiE (c lam : ℝ) : ℝ :=
  (-Real.log (1 - c * lam) - c * lam) / c ^ 2

/-- Definitional unfolding of `Papers.arxiv_2305_06884.psiE`. -/
theorem psiE_def (c lam : ℝ) : psiE c lam = (-Real.log (1 - c * lam) - c * lam) / c ^ 2 :=
  rfl

@[simp, grind =]
theorem psiE_zero_right (c : ℝ) : psiE c 0 = 0 := by
  simp [psiE_def]

/-- Nonnegativity of `Papers.arxiv_2305_06884.psiE c lam` for `0 < c` and `lam ∈ [0, 1 / c)`. -/
theorem psiE_nonneg {c lam : ℝ} (hc : 0 < c) (hlam : lam ∈ Set.Ico 0 (1 / c)) :
    0 ≤ psiE c lam := by
  rw [psiE_def]
  have hclam : c * lam < 1 := by
    calc
      c * lam < c * (1 / c) := mul_lt_mul_of_pos_left hlam.2 hc
      _ = 1 := mul_one_div_cancel hc.ne'
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hclam)
  exact div_nonneg (by linarith) (sq_nonneg c)

/-- Helper function `fanHelperH x = (Real.log (1 + x) - x) / (x ^ 2 / 2)` for `x ≠ 0`, with
continuous value `-1` at `x = 0`. -/
def fanHelperH (x : ℝ) : ℝ :=
  if x = 0 then -1 else (Real.log (1 + x) - x) / (x ^ 2 / 2)

/-- Definitional unfolding of `Papers.arxiv_2305_06884.fanHelperH`. -/
theorem fanHelperH_def (x : ℝ) :
    fanHelperH x = if x = 0 then -1 else (Real.log (1 + x) - x) / (x ^ 2 / 2) :=
  rfl

@[simp, grind =]
theorem fanHelperH_zero : fanHelperH 0 = -1 := by
  simp [fanHelperH_def]

/-- Evaluation of `Papers.arxiv_2305_06884.fanHelperH` away from `0`. -/
theorem fanHelperH_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    fanHelperH x = (Real.log (1 + x) - x) / (x ^ 2 / 2) := by
  simp [fanHelperH_def, hx]

private lemma monotoneOn_log_sub_add_sq_div_two :
    MonotoneOn (fun x : ℝ ↦ Real.log (1 + x) - x + x ^ 2 / 2) (Set.Ioi (-1)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 2
  have hg_deriv : ∀ x ∈ Set.Ioi (-1 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hsub : HasDerivAt g (1 / (1 + x) - 1 + x) x :=
      (hlog.sub (hasDerivAt_id x)).add hsq
    convert hsub using 1
    field_simp [h1x.ne']; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (-1))
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; exact fun x hx ↦
      (hg_deriv x hx).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioi]; intro x hx
  rw [(hg_deriv x hx).deriv]
  exact div_nonneg (sq_nonneg x) (by linarith [Set.mem_Ioi.mp hx])

private lemma fanHelperH_le_neg_one_of_neg {x : ℝ} (hx1 : -1 < x) (hx0 : x < 0) :
    fanHelperH x ≤ -1 := by
  rw [fanHelperH_of_ne_zero hx0.ne]
  have hpos : 0 < x ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hx0.ne) zero_lt_two
  rw [div_le_iff₀ hpos]
  have hle := monotoneOn_log_sub_add_sq_div_two hx1 (by norm_num : (-1 : ℝ) < 0) hx0.le
  simp only [add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma neg_one_le_fanHelperH_of_pos {x : ℝ} (hx0 : 0 < x) :
    -1 ≤ fanHelperH x := by
  rw [fanHelperH_of_ne_zero hx0.ne']
  have hpos : 0 < x ^ 2 / 2 := div_pos (sq_pos_of_pos hx0) zero_lt_two
  rw [le_div_iff₀ hpos]
  have hle := monotoneOn_log_sub_add_sq_div_two (by norm_num : (-1 : ℝ) < 0)
    (by linarith : -1 < x) hx0.le
  simp only [add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma mul_auxNum_nonneg_of_gt_neg_one {x : ℝ} (hx : -1 < x) :
    0 ≤ x * ((1 + x) / 2 - 1 / (2 * (1 + x)) - Real.log (1 + x)) := by
  let k : ℝ → ℝ := fun t ↦ (1 + t) / 2 - 1 / (2 * (1 + t)) - Real.log (1 + t)
  have hk_deriv : ∀ t ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt k (t ^ 2 / (2 * (1 + t) ^ 2)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 + y) / 2) (1 / 2) t := h1.div_const 2
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * (1 + y))) (-1 / (2 * (1 + t) ^ 2)) t := by
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y)) 2 t := by
        simpa using h1.const_mul 2
      have hdiv := (hasDerivAt_const t (1 : ℝ)).div h2 (by linarith)
      convert hdiv using 1
      field_simp [h1t.ne']; ring
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa using h1.log h1t.ne'
    have hsub : HasDerivAt k (1 / 2 - -1 / (2 * (1 + t) ^ 2) - 1 / (1 + t)) t :=
      (hlin.sub hinv).sub hlog
    convert hsub using 1
    field_simp [h1t.ne']; ring
  have hk_mono : MonotoneOn k (Set.Ioi (-1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (-1))
      (fun t ht ↦ (hk_deriv t ht).continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun t ht ↦
        (hk_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioi]; intro t ht
    rw [(hk_deriv t ht).deriv]
    positivity
  have hk0 : k 0 = 0 := by dsimp only [k]; simp
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hle := hk_mono hx (by norm_num : (-1 : ℝ) < 0) hlt.le
    rw [hk0] at hle
    exact mul_nonneg_of_nonpos_of_nonpos hlt.le hle
  · simp
  · have hge := hk_mono (by norm_num : (-1 : ℝ) < 0) hx hgt.le
    rw [hk0] at hge
    exact mul_nonneg hgt.le hge

private lemma hasDerivAt_fanHelperH_of_ne_zero {x : ℝ} (hx1 : -1 < x) (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (Real.log (1 + t) - t) / (t ^ 2 / 2))
      ((x * ((1 + x) / 2 - 1 / (2 * (1 + x)) - Real.log (1 + x))) / (x ^ 2 / 2) ^ 2) x := by
  have h1x : 0 < 1 + x := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - t) (1 / (1 + x) - 1) x := by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    exact hlog.sub (hasDerivAt_id x)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  have hden_ne : x ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hx0) two_ne_zero
  convert hnum.div hden hden_ne using 1
  congr 1
  field_simp [h1x.ne']; ring

/-- `Papers.arxiv_2305_06884.fanHelperH` is monotone nondecreasing on `(-1, ∞)`. -/
theorem monotoneOn_fanHelperH : MonotoneOn fanHelperH (Set.Ioi (-1)) := by
  have h_neg : MonotoneOn (fun t : ℝ ↦ (Real.log (1 + t) - t) / (t ^ 2 / 2))
      (Set.Ioo (-1) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 0)
      (fun t ht ↦ (hasDerivAt_fanHelperH_of_ne_zero ht.1 ht.2.ne).continuousAt.continuousWithinAt)
      (by rw [interior_Ioo]; exact fun t ht ↦
        (hasDerivAt_fanHelperH_of_ne_zero ht.1 ht.2.ne).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioo]; intro t ht
    rw [(hasDerivAt_fanHelperH_of_ne_zero ht.1 ht.2.ne).deriv]
    exact div_nonneg (mul_auxNum_nonneg_of_gt_neg_one ht.1) (sq_nonneg _)
  have h_pos : MonotoneOn (fun t : ℝ ↦ (Real.log (1 + t) - t) / (t ^ 2 / 2))
      (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_fanHelperH_of_ne_zero
        (by linarith [Set.mem_Ioi.mp ht]) (Set.mem_Ioi.mp ht).ne').continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun t ht ↦
        (hasDerivAt_fanHelperH_of_ne_zero (by linarith [Set.mem_Ioi.mp ht])
          (Set.mem_Ioi.mp ht).ne').differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioi]; intro t ht
    have ht1 : -1 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [(hasDerivAt_fanHelperH_of_ne_zero ht1 (Set.mem_Ioi.mp ht).ne').deriv]
    exact div_nonneg (mul_auxNum_nonneg_of_gt_neg_one ht1) (sq_nonneg _)
  intro x hx y hy hxy
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hx_neg : x < 0 := lt_of_le_of_lt hxy hy_neg
    rw [fanHelperH_of_ne_zero hx_neg.ne, fanHelperH_of_ne_zero hy_neg.ne]
    exact h_neg ⟨hx, hx_neg⟩ ⟨hy, hy_neg⟩ hxy
  · rcases eq_or_lt_of_le hxy with rfl | hx_neg
    · exact le_rfl
    · simpa using fanHelperH_le_neg_one_of_neg hx hx_neg
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · exact (fanHelperH_le_neg_one_of_neg hx hx_neg).trans (neg_one_le_fanHelperH_of_pos hy_pos)
    · simpa using neg_one_le_fanHelperH_of_pos hy_pos
    · rw [fanHelperH_of_ne_zero hx_pos.ne', fanHelperH_of_ne_zero hy_pos.ne']
      exact h_pos hx_pos hy_pos hxy

/-- **Fan's pointwise exponential inequality (logarithmic form)**: for `0 < c`,
`0 ≤ lam < 1 / c`, and `-c ≤ ξ`,
`exp (lam * ξ + (ξ ^ 2 / c ^ 2) * (log (1 - c * lam) + c * lam)) ≤ 1 + lam * ξ`. -/
theorem lemma_Fan_log_form {c lam ξ : ℝ} (hc : 0 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / c)
    (hξ : -c ≤ ξ) :
    Real.exp (lam * ξ + (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam)) ≤
      1 + lam * ξ := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp
  · by_cases hξ0 : ξ = 0
    · subst hξ0; simp
    · have hclam : c * lam < 1 := by
        calc
          c * lam < c * (1 / c) := mul_lt_mul_of_pos_left hlam1 hc
          _ = 1 := mul_one_div_cancel hc.ne'
      have h_neg_clam : -1 < -(c * lam) := by linarith
      have h_le : -(c * lam) ≤ lam * ξ := by nlinarith
      have h_lam_xi : -1 < lam * ξ := lt_of_lt_of_le h_neg_clam h_le
      have hmono := monotoneOn_fanHelperH h_neg_clam h_lam_xi h_le
      have hne1 : -(c * lam) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc.ne' hlam_pos.ne')
      have hne2 : lam * ξ ≠ 0 := mul_ne_zero hlam_pos.ne' hξ0
      rw [fanHelperH_of_ne_zero hne1, fanHelperH_of_ne_zero hne2] at hmono
      have hpos1 : 0 < (-(c * lam)) ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hne1) zero_lt_two
      have hpos2 : 0 < (lam * ξ) ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hne2) zero_lt_two
      rw [div_le_div_iff₀ hpos1 hpos2] at hmono
      have hlog_le : (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam) ≤
          Real.log (1 + lam * ξ) - lam * ξ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc)]
        have hlam_sq : 0 < lam ^ 2 / 2 := div_pos (sq_pos_of_pos hlam_pos) zero_lt_two
        apply le_of_mul_le_mul_right _ hlam_sq
        have h1 : ξ ^ 2 * (Real.log (1 - c * lam) + c * lam) * (lam ^ 2 / 2) =
            (Real.log (1 + -(c * lam)) - -(c * lam)) * ((lam * ξ) ^ 2 / 2) := by
          rw [← sub_eq_add_neg]; ring
        have h2 : (Real.log (1 + lam * ξ) - lam * ξ) * c ^ 2 * (lam ^ 2 / 2) =
            (Real.log (1 + lam * ξ) - lam * ξ) * ((-(c * lam)) ^ 2 / 2) := by ring
        linarith
      have hexp_le : lam * ξ + (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam) ≤
          Real.log (1 + lam * ξ) := by linarith
      calc
        Real.exp (lam * ξ + (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam)) ≤
            Real.exp (Real.log (1 + lam * ξ)) := Real.exp_le_exp.mpr hexp_le
        _ = 1 + lam * ξ := Real.exp_log (by linarith)

/-- **Fan's pointwise exponential inequality (`psiE` form)**: for `0 < c`, `0 ≤ lam < 1 / c`,
and `-c ≤ ξ`,
`exp (lam * ξ - ξ ^ 2 * psiE c lam) ≤ 1 + lam * ξ`. -/
theorem lemma_Fan {c lam ξ : ℝ} (hc : 0 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / c)
    (hξ : -c ≤ ξ) :
    Real.exp (lam * ξ - ξ ^ 2 * psiE c lam) ≤ 1 + lam * ξ := by
  have hrew : lam * ξ - ξ ^ 2 * psiE c lam =
      lam * ξ + (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam) := by
    rw [psiE_def]; ring
  rw [hrew]
  exact lemma_Fan_log_form hc hlam0 hlam1 hξ

/-- **Unnormalized Fan exponential inequality for `1 ≤ c`**: when `1 ≤ c`, `0 ≤ lam < 1 / c`,
and `-c ≤ ξ`, the unnormalized inequality
`exp (lam * ξ + ξ ^ 2 * (log (1 - c * lam) + c * lam)) ≤ 1 + lam * ξ` holds because
`log (1 - c * lam) + c * lam ≤ 0` and `ξ ^ 2 / c ^ 2 ≤ ξ ^ 2`. -/
theorem lemma_Fan_unnormalized_of_one_le {c lam ξ : ℝ} (hc : 1 ≤ c) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1 / c) (hξ : -c ≤ ξ) :
    Real.exp (lam * ξ + ξ ^ 2 * (Real.log (1 - c * lam) + c * lam)) ≤ 1 + lam * ξ := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hclam : c * lam < 1 := by
    calc
      c * lam < c * (1 / c) := mul_lt_mul_of_pos_left hlam1 hc_pos
      _ = 1 := mul_one_div_cancel hc_pos.ne'
  have hlog : Real.log (1 - c * lam) + c * lam ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hclam)]
  have hc_sq : 1 ≤ c ^ 2 := by nlinarith
  have hdiv : ξ ^ 2 / c ^ 2 ≤ ξ ^ 2 := div_le_self (sq_nonneg ξ) hc_sq
  have hmul : ξ ^ 2 * (Real.log (1 - c * lam) + c * lam) ≤
      (ξ ^ 2 / c ^ 2) * (Real.log (1 - c * lam) + c * lam) :=
    mul_le_mul_of_nonpos_right hdiv hlog
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (lemma_Fan_log_form hc_pos hlam0 hlam1 hξ)

/-- **Counterexample to the unnormalized Fan inequality when `0 < c < 1`**: at `c = 1 / 2`,
`lam = 1`, `ξ = -1 / 2`, all hypotheses `0 < c`, `0 ≤ lam < 1 / c`, and `-c ≤ ξ` hold, but
`1 + lam * ξ < exp (lam * ξ + ξ ^ 2 * (log (1 - c * lam) + c * lam))`. -/
theorem counterexample_lemma_Fan_unnormalized :
    ∃ (c lam ξ : ℝ), 0 < c ∧ 0 ≤ lam ∧ lam < 1 / c ∧ -c ≤ ξ ∧
      1 + lam * ξ < Real.exp (lam * ξ + ξ ^ 2 * (Real.log (1 - c * lam) + c * lam)) := by
  refine ⟨1 / 2, 1, -1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog_half : Real.log (1 - (1 / 2 : ℝ) * 1) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 * 1 = 2⁻¹ by norm_num, Real.log_inv]
  have hlhs : (1 : ℝ) + 1 * (-1 / 2) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]
    norm_num
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt := Real.log_lt_log (by norm_num) hexp_half
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, Real.log_exp] at hlt
    linarith
  rw [hlhs, hlog_half, Real.exp_lt_exp]
  linarith

/-- **One-step finite-distribution empirical-Bernstein supermartingale increment inequality**:
for any finite index set `S`, probability weights `q` on `S` (`q i ≥ 0`, `∑ i ∈ S, q i = 1`),
nonnegative values `Z i ≥ 0`, center `mu_hat ≤ c` with `0 < c`, and tilt `0 ≤ lam < 1 / c`,
`∑ i ∈ S, q i * exp (lam * (Z i - ∑ j ∈ S, q j * Z j) - (Z i - mu_hat) ^ 2 * psiE c lam) ≤ 1`. -/
theorem finite_eb_mgf_le_one {ι : Type*} (S : Finset ι) (q Z : ι → ℝ) {mu_hat c lam : ℝ}
    (hc : 0 < c) (hmu_hat : mu_hat ≤ c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / c)
    (hq_nn : ∀ i ∈ S, 0 ≤ q i) (hq_sum : ∑ i ∈ S, q i = 1) (hZ_nn : ∀ i ∈ S, 0 ≤ Z i) :
    (∑ i ∈ S, q i * Real.exp (lam * (Z i - ∑ j ∈ S, q j * Z j) -
      (Z i - mu_hat) ^ 2 * psiE c lam)) ≤ 1 := by
  let μ : ℝ := ∑ j ∈ S, q j * Z j
  let δ : ℝ := mu_hat - μ
  have hsplit : (∑ i ∈ S, q i * Real.exp (lam * (Z i - μ) - (Z i - mu_hat) ^ 2 * psiE c lam)) =
      (∑ i ∈ S, q i * Real.exp (lam * (Z i - mu_hat) - (Z i - mu_hat) ^ 2 * psiE c lam)) *
        Real.exp (lam * δ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [δ]
    ring
  have hfan_sum :
      (∑ i ∈ S, q i * Real.exp (lam * (Z i - mu_hat) - (Z i - mu_hat) ^ 2 * psiE c lam)) ≤
        1 - lam * δ := by
    calc
      (∑ i ∈ S, q i * Real.exp (lam * (Z i - mu_hat) - (Z i - mu_hat) ^ 2 * psiE c lam)) ≤
          ∑ i ∈ S, q i * (1 + lam * (Z i - mu_hat)) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hq_nn i hi)
        exact lemma_Fan hc hlam0 hlam1 (by linarith [hZ_nn i hi, hmu_hat])
      _ = (∑ i ∈ S, q i) * (1 - lam * mu_hat) + lam * (∑ i ∈ S, q i * Z i) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 - lam * δ := by
        rw [hq_sum, one_mul]
        dsimp only [μ, δ]
        ring
  rw [hsplit]
  calc
    (∑ i ∈ S, q i * Real.exp (lam * (Z i - mu_hat) - (Z i - mu_hat) ^ 2 * psiE c lam)) *
        Real.exp (lam * δ) ≤ (1 - lam * δ) * Real.exp (lam * δ) :=
      mul_le_mul_of_nonneg_right hfan_sum (Real.exp_pos _).le
    _ ≤ Real.exp (-(lam * δ)) * Real.exp (lam * δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-(lam * δ))]
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end EmpiricalBernstein

/-! ### 3. Control variates, hindsight denominator minimizer, and OLS risk vs. correlation -/

section ControlVariates

/-- Linear control-variate estimator `controlVariateEst m_hat v_hat β ω = m_hat ω + β * v_hat ω`
combining a baseline estimator `m_hat` with a mean-zero control variate `v_hat` weighted by `β`. -/
def controlVariateEst {Ω : Type*} (m_hat v_hat : Ω → ℝ) (β : ℝ) (ω : Ω) : ℝ :=
  m_hat ω + β * v_hat ω

/-- Definitional unfolding of `Papers.arxiv_2305_06884.controlVariateEst`. -/
theorem controlVariateEst_def {Ω : Type*} (m_hat v_hat : Ω → ℝ) (β : ℝ) (ω : Ω) :
    controlVariateEst m_hat v_hat β ω = m_hat ω + β * v_hat ω :=
  rfl

@[simp, grind =]
theorem controlVariateEst_zero {Ω : Type*} (m_hat v_hat : Ω → ℝ) (ω : Ω) :
    controlVariateEst m_hat v_hat 0 ω = m_hat ω := by
  simp [controlVariateEst_def]

/-- **Unbiasedness of the control-variate estimator**: if `∫ ω, m_hat ω ∂P = m` and
`∫ ω, v_hat ω ∂P = 0`, then `∫ ω, controlVariateEst m_hat v_hat β ω ∂P = m` for all `β : ℝ`. -/
theorem integral_controlVariateEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_hat v_hat : Ω → ℝ} {m : ℝ} (hm : Integrable m_hat P) (hv : Integrable v_hat P)
    (hm_int : ∫ ω, m_hat ω ∂P = m) (hv_int : ∫ ω, v_hat ω ∂P = 0) (β : ℝ) :
    ∫ ω, controlVariateEst m_hat v_hat β ω ∂P = m := by
  simp only [controlVariateEst_def]
  rw [integral_add hm (hv.const_mul β), integral_const_mul, hm_int, hv_int, mul_zero, add_zero]

/-- Quadratic variance functional
`varianceControlVariateQuad var_m var_v cov_mv β = var_m + β ^ 2 * var_v + 2 * β * cov_mv`
of a linear control-variate estimator. -/
def varianceControlVariateQuad (var_m var_v cov_mv β : ℝ) : ℝ :=
  var_m + β ^ 2 * var_v + 2 * β * cov_mv

/-- Definitional unfolding of `Papers.arxiv_2305_06884.varianceControlVariateQuad`. -/
theorem varianceControlVariateQuad_def (var_m var_v cov_mv β : ℝ) :
    varianceControlVariateQuad var_m var_v cov_mv β =
      var_m + β ^ 2 * var_v + 2 * β * cov_mv :=
  rfl

@[simp, grind =]
theorem varianceControlVariateQuad_zero (var_m var_v cov_mv : ℝ) :
    varianceControlVariateQuad var_m var_v cov_mv 0 = var_m := by
  simp [varianceControlVariateQuad_def]

/-- Optimal control-variate coefficient `optControlVariateBeta cov_mv var_v = -(cov_mv / var_v)`
minimizing `Papers.arxiv_2305_06884.varianceControlVariateQuad`. -/
def optControlVariateBeta (cov_mv var_v : ℝ) : ℝ :=
  -(cov_mv / var_v)

/-- Definitional unfolding of `Papers.arxiv_2305_06884.optControlVariateBeta`. -/
theorem optControlVariateBeta_def (cov_mv var_v : ℝ) :
    optControlVariateBeta cov_mv var_v = -(cov_mv / var_v) :=
  rfl

@[simp, grind =]
theorem optControlVariateBeta_zero_left (var_v : ℝ) :
    optControlVariateBeta 0 var_v = 0 := by
  simp [optControlVariateBeta_def]

@[simp, grind =]
theorem optControlVariateBeta_zero_right (cov_mv : ℝ) :
    optControlVariateBeta cov_mv 0 = 0 := by
  simp [optControlVariateBeta_def]

/-- **Second-moment expansion of `controlVariateEst`**: for square-integrable `m_hat - m` and
`v_hat`, the centered second moment of `controlVariateEst m_hat v_hat β` equals
`varianceControlVariateQuad` applied to the individual second moments and cross-moment. -/
theorem integral_sub_controlVariateEst_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_hat v_hat : Ω → ℝ} {m : ℝ}
    (hm : MemLp (fun ω ↦ m_hat ω - m) 2 P) (hv : MemLp v_hat 2 P) (β : ℝ) :
    ∫ ω, (controlVariateEst m_hat v_hat β ω - m) ^ 2 ∂P =
      varianceControlVariateQuad (∫ ω, (m_hat ω - m) ^ 2 ∂P) (∫ ω, (v_hat ω) ^ 2 ∂P)
        (∫ ω, (m_hat ω - m) * v_hat ω ∂P) β := by
  have hpt : (fun ω ↦ (controlVariateEst m_hat v_hat β ω - m) ^ 2) =
      fun ω ↦ ((m_hat ω - m) ^ 2 + β ^ 2 * (v_hat ω) ^ 2) +
        (2 * β) * ((m_hat ω - m) * v_hat ω) := by
    ext ω
    rw [controlVariateEst_def]
    ring
  have hm_sq : Integrable (fun ω ↦ (m_hat ω - m) ^ 2) P := hm.integrable_sq
  have hv_sq : Integrable (fun ω ↦ (v_hat ω) ^ 2) P := hv.integrable_sq
  have hmv : Integrable (fun ω ↦ (m_hat ω - m) * v_hat ω) P := hm.integrable_mul hv
  have h1 := integral_add (hm_sq.add (hv_sq.const_mul (β ^ 2))) (hmv.const_mul (2 * β))
  have h2 := integral_add hm_sq (hv_sq.const_mul (β ^ 2))
  dsimp only [Pi.add_apply] at h1 h2
  rw [hpt, h1, h2, integral_const_mul, integral_const_mul, varianceControlVariateQuad_def]

/-- Value of `Papers.arxiv_2305_06884.varianceControlVariateQuad` at the optimal coefficient
`Papers.arxiv_2305_06884.optControlVariateBeta`: when `var_v ≠ 0`,
`varianceControlVariateQuad var_m var_v cov_mv (optControlVariateBeta cov_mv var_v) =
var_m - cov_mv ^ 2 / var_v`. -/
theorem varianceControlVariateQuad_opt_eq {var_m var_v cov_mv : ℝ} (hvar_v : var_v ≠ 0) :
    varianceControlVariateQuad var_m var_v cov_mv (optControlVariateBeta cov_mv var_v) =
      var_m - cov_mv ^ 2 / var_v := by
  rw [varianceControlVariateQuad_def, optControlVariateBeta_def]
  field_simp [hvar_v]
  ring

/-- **Optimality of `optControlVariateBeta`**: when `0 < var_v`,
`optControlVariateBeta cov_mv var_v` minimizes `varianceControlVariateQuad var_m var_v cov_mv β`
over all `β : ℝ`. -/
theorem varianceControlVariateQuad_opt_le {var_m var_v cov_mv : ℝ} (hvar_v : 0 < var_v) (β : ℝ) :
    varianceControlVariateQuad var_m var_v cov_mv (optControlVariateBeta cov_mv var_v) ≤
      varianceControlVariateQuad var_m var_v cov_mv β := by
  have hdiff : varianceControlVariateQuad var_m var_v cov_mv β -
      varianceControlVariateQuad var_m var_v cov_mv (optControlVariateBeta cov_mv var_v) =
      var_v * (β - optControlVariateBeta cov_mv var_v) ^ 2 := by
    rw [varianceControlVariateQuad_opt_eq hvar_v.ne', varianceControlVariateQuad_def,
      optControlVariateBeta_def]
    field_simp [hvar_v.ne']
    ring
  have hnn : 0 ≤ var_v * (β - optControlVariateBeta cov_mv var_v) ^ 2 :=
    mul_nonneg hvar_v.le (sq_nonneg _)
  linarith

/-- **Variance reduction via optimal control variates**: when `0 < var_v`, the optimal
control-variate variance is at most the unmodified variance `var_m`. -/
theorem varianceControlVariateQuad_opt_le_self {var_m var_v cov_mv : ℝ} (hvar_v : 0 < var_v) :
    varianceControlVariateQuad var_m var_v cov_mv (optControlVariateBeta cov_mv var_v) ≤
      var_m := by
  simpa using varianceControlVariateQuad_opt_le (var_m := var_m) (cov_mv := cov_mv) hvar_v 0

/-- Empirical second-order denominator sum
`cvDenomSum d U n β = ∑ t ∈ Finset.Icc 1 n, (d t + β * U t) ^ 2` for centered observations
`d t = Z_t - μ_t(m)` and control variates `U t`. -/
def cvDenomSum (d U : ℕ → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 n, (d t + β * U t) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2305_06884.cvDenomSum`. -/
theorem cvDenomSum_def (d U : ℕ → ℝ) (n : ℕ) (β : ℝ) :
    cvDenomSum d U n β = ∑ t ∈ Finset.Icc 1 n, (d t + β * U t) ^ 2 :=
  rfl

@[simp, grind =]
theorem cvDenomSum_zero (d U : ℕ → ℝ) (β : ℝ) : cvDenomSum d U 0 β = 0 := by
  simp [cvDenomSum_def]

/-- Nonnegativity of `Papers.arxiv_2305_06884.cvDenomSum d U n β`. -/
theorem cvDenomSum_nonneg (d U : ℕ → ℝ) (n : ℕ) (β : ℝ) : 0 ≤ cvDenomSum d U n β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic decomposition of `Papers.arxiv_2305_06884.cvDenomSum` via
`Papers.arxiv_2305_06884.varianceControlVariateQuad`. -/
theorem cvDenomSum_eq_varianceControlVariateQuad (d U : ℕ → ℝ) (n : ℕ) (β : ℝ) :
    cvDenomSum d U n β =
      varianceControlVariateQuad (∑ t ∈ Finset.Icc 1 n, (d t) ^ 2)
        (∑ t ∈ Finset.Icc 1 n, (U t) ^ 2) (∑ t ∈ Finset.Icc 1 n, d t * U t) β := by
  rw [cvDenomSum_def, varianceControlVariateQuad_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Unconstrained hindsight minimizer
`unconstrainedOptBeta d U n =
  -(∑ t ∈ Finset.Icc 1 n, d t * U t) / (∑ t ∈ Finset.Icc 1 n, (U t) ^ 2)`
of `Papers.arxiv_2305_06884.cvDenomSum d U n`. -/
def unconstrainedOptBeta (d U : ℕ → ℝ) (n : ℕ) : ℝ :=
  -(∑ t ∈ Finset.Icc 1 n, d t * U t) / (∑ t ∈ Finset.Icc 1 n, (U t) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2305_06884.unconstrainedOptBeta`. -/
theorem unconstrainedOptBeta_def (d U : ℕ → ℝ) (n : ℕ) :
    unconstrainedOptBeta d U n =
      -(∑ t ∈ Finset.Icc 1 n, d t * U t) / (∑ t ∈ Finset.Icc 1 n, (U t) ^ 2) :=
  rfl

@[simp, grind =]
theorem unconstrainedOptBeta_zero (d U : ℕ → ℝ) : unconstrainedOptBeta d U 0 = 0 := by
  simp [unconstrainedOptBeta_def]

/-- Hindsight minimizer `clampedOptBeta d U n = max (-1) (min 1 (unconstrainedOptBeta d U n))`
of `Papers.arxiv_2305_06884.cvDenomSum d U n` constrained to `[-1, 1]`. -/
def clampedOptBeta (d U : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (-1) (min 1 (unconstrainedOptBeta d U n))

/-- Definitional unfolding of `Papers.arxiv_2305_06884.clampedOptBeta`. -/
theorem clampedOptBeta_def (d U : ℕ → ℝ) (n : ℕ) :
    clampedOptBeta d U n = max (-1) (min 1 (unconstrainedOptBeta d U n)) :=
  rfl

@[simp, grind =]
theorem clampedOptBeta_zero (d U : ℕ → ℝ) : clampedOptBeta d U 0 = 0 := by
  simp [clampedOptBeta_def]

/-- Predictable control-variate coefficient sequence `predictableOptBeta c d U n`: equals `0` for
`n ≤ 1`, and for `n ≥ 2` clamps the scaled `(n - 1)`-step least-squares coefficient
`c n * unconstrainedOptBeta d U (n - 1)` to `[-1, 1]`. -/
def predictableOptBeta (c d U : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else max (-1) (min 1 (c n * unconstrainedOptBeta d U (n - 1)))

/-- Definitional unfolding of `Papers.arxiv_2305_06884.predictableOptBeta`. -/
theorem predictableOptBeta_def (c d U : ℕ → ℝ) (n : ℕ) :
    predictableOptBeta c d U n =
      if n ≤ 1 then 0 else max (-1) (min 1 (c n * unconstrainedOptBeta d U (n - 1))) :=
  rfl

@[simp, grind =]
theorem predictableOptBeta_zero (c d U : ℕ → ℝ) : predictableOptBeta c d U 0 = 0 := by
  simp [predictableOptBeta_def]

@[simp, grind =]
theorem predictableOptBeta_one (c d U : ℕ → ℝ) : predictableOptBeta c d U 1 = 0 := by
  simp [predictableOptBeta_def]

/-- **Unconstrained optimality of `unconstrainedOptBeta`**: when
`0 < ∑ t ∈ Finset.Icc 1 n, (U t) ^ 2`, `unconstrainedOptBeta d U n` minimizes
`cvDenomSum d U n β` over all `β : ℝ`. -/
theorem cvDenomSum_unconstrainedOptBeta_le (d U : ℕ → ℝ) (n : ℕ)
    (hU : 0 < ∑ t ∈ Finset.Icc 1 n, (U t) ^ 2) (β : ℝ) :
    cvDenomSum d U n (unconstrainedOptBeta d U n) ≤ cvDenomSum d U n β := by
  rw [cvDenomSum_eq_varianceControlVariateQuad, cvDenomSum_eq_varianceControlVariateQuad]
  have heq : unconstrainedOptBeta d U n =
      optControlVariateBeta (∑ t ∈ Finset.Icc 1 n, d t * U t)
        (∑ t ∈ Finset.Icc 1 n, (U t) ^ 2) := by
    rw [unconstrainedOptBeta_def, optControlVariateBeta_def, neg_div]
  rw [heq]
  exact varianceControlVariateQuad_opt_le hU β

/-- `Papers.arxiv_2305_06884.clampedOptBeta d U n` always lies in `[-1, 1]`. -/
theorem clampedOptBeta_mem_Icc (d U : ℕ → ℝ) (n : ℕ) :
    clampedOptBeta d U n ∈ Set.Icc (-1) 1 := by
  rw [clampedOptBeta_def]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **Constrained optimality of `clampedOptBeta` on `[-1, 1]`**: when
`0 < ∑ t ∈ Finset.Icc 1 n, (U t) ^ 2`, `clampedOptBeta d U n` minimizes `cvDenomSum d U n β`
over all `β ∈ [-1, 1]`. -/
theorem cvDenomSum_clampedOptBeta_le (d U : ℕ → ℝ) (n : ℕ)
    (hU : 0 < ∑ t ∈ Finset.Icc 1 n, (U t) ^ 2) {β : ℝ} (hβ : β ∈ Set.Icc (-1) 1) :
    cvDenomSum d U n (clampedOptBeta d U n) ≤ cvDenomSum d U n β := by
  let S_d : ℝ := ∑ t ∈ Finset.Icc 1 n, (d t) ^ 2
  let S_U : ℝ := ∑ t ∈ Finset.Icc 1 n, (U t) ^ 2
  let S_dU : ℝ := ∑ t ∈ Finset.Icc 1 n, d t * U t
  let b_star : ℝ := unconstrainedOptBeta d U n
  have hb_eq : b_star = optControlVariateBeta S_dU S_U := by
    dsimp only [b_star, S_dU, S_U]
    rw [unconstrainedOptBeta_def, optControlVariateBeta_def, neg_div]
  have hquad (x : ℝ) : cvDenomSum d U n x =
      cvDenomSum d U n b_star + S_U * (x - b_star) ^ 2 := by
    rw [cvDenomSum_eq_varianceControlVariateQuad, cvDenomSum_eq_varianceControlVariateQuad,
      hb_eq, varianceControlVariateQuad_opt_eq hU.ne', varianceControlVariateQuad_def,
      optControlVariateBeta_def]
    dsimp only [S_d, S_U, S_dU]
    field_simp [hU.ne']
    ring
  rw [hquad (clampedOptBeta d U n), hquad β]
  have hsq : (clampedOptBeta d U n - b_star) ^ 2 ≤ (β - b_star) ^ 2 := by
    rw [clampedOptBeta_def]
    change (max (-1) (min 1 b_star) - b_star) ^ 2 ≤ (β - b_star) ^ 2
    rcases le_or_gt b_star (-1) with hle | hgt
    · rw [min_eq_right (by linarith), max_eq_left hle]
      nlinarith [hβ.1]
    · rcases le_or_gt b_star 1 with hle1 | hgt1
      · rw [min_eq_right hle1, max_eq_right hgt.le, sub_self]
        nlinarith [sq_nonneg (β - b_star)]
      · rw [min_eq_left hgt1.le, max_eq_right (by norm_num)]
        nlinarith [hβ.2]
  have hmul : S_U * (clampedOptBeta d U n - b_star) ^ 2 ≤ S_U * (β - b_star) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hU.le
  linarith

/-- `Papers.arxiv_2305_06884.predictableOptBeta c d U n` always lies in `[-1, 1]`. -/
theorem predictableOptBeta_mem_Icc (c d U : ℕ → ℝ) (n : ℕ) :
    predictableOptBeta c d U n ∈ Set.Icc (-1) 1 := by
  rw [predictableOptBeta_def]
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Squared empirical correlation coefficient
`olsCorrelationSq S_x S_y S_xy = S_xy ^ 2 / (S_x * S_y)` for centered second moments
`S_x, S_y` and cross-moment `S_xy`. -/
def olsCorrelationSq (S_x S_y S_xy : ℝ) : ℝ :=
  S_xy ^ 2 / (S_x * S_y)

/-- Definitional unfolding of `Papers.arxiv_2305_06884.olsCorrelationSq`. -/
theorem olsCorrelationSq_def (S_x S_y S_xy : ℝ) :
    olsCorrelationSq S_x S_y S_xy = S_xy ^ 2 / (S_x * S_y) :=
  rfl

@[simp, grind =]
theorem olsCorrelationSq_zero_right (S_x S_y : ℝ) : olsCorrelationSq S_x S_y 0 = 0 := by
  simp [olsCorrelationSq_def]

/-- Minimum ordinary-least-squares mean squared error
`olsMinMSE S_x S_y S_xy = S_y - S_xy ^ 2 / S_x` for centered second moments `S_x, S_y` and
cross-moment `S_xy`. -/
def olsMinMSE (S_x S_y S_xy : ℝ) : ℝ :=
  S_y - S_xy ^ 2 / S_x

/-- Definitional unfolding of `Papers.arxiv_2305_06884.olsMinMSE`. -/
theorem olsMinMSE_def (S_x S_y S_xy : ℝ) :
    olsMinMSE S_x S_y S_xy = S_y - S_xy ^ 2 / S_x :=
  rfl

@[simp, grind =]
theorem olsMinMSE_zero_right (S_x S_y : ℝ) : olsMinMSE S_x S_y 0 = S_y := by
  simp [olsMinMSE_def]

/-- For weighted observations `(x i, y i)` on a finite set `S` with nonvanishing predictor second
moment `S_x = ∑ i ∈ S, w i * (x i) ^ 2 ≠ 0`, the weighted empirical mean squared error
`∑ i ∈ S, w i * (y i - b * x i) ^ 2` evaluated at the ordinary-least-squares slope
`b = S_xy / S_x` equals `olsMinMSE S_x S_y S_xy`. -/
theorem olsEmpiricalMSE_at_optSlope_eq {ι : Type*} (S : Finset ι) (w x y : ι → ℝ)
    (hSx : ∑ i ∈ S, w i * (x i) ^ 2 ≠ 0) :
    (∑ i ∈ S, w i * (y i - ((∑ j ∈ S, w j * (x j * y j)) /
      (∑ j ∈ S, w j * (x j) ^ 2)) * x i) ^ 2) =
      olsMinMSE (∑ i ∈ S, w i * (x i) ^ 2) (∑ i ∈ S, w i * (y i) ^ 2)
        (∑ i ∈ S, w i * (x i * y i)) := by
  let S_x : ℝ := ∑ i ∈ S, w i * (x i) ^ 2
  let S_y : ℝ := ∑ i ∈ S, w i * (y i) ^ 2
  let S_xy : ℝ := ∑ i ∈ S, w i * (x i * y i)
  have hexpand (b : ℝ) : (∑ i ∈ S, w i * (y i - b * x i) ^ 2) =
      S_y + b ^ 2 * S_x - 2 * b * S_xy := by
    dsimp only [S_x, S_y, S_xy]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand (S_xy / S_x), olsMinMSE_def]
  dsimp only [S_x, S_y, S_xy] at hSx ⊢
  field_simp [hSx]
  ring

/-- When `0 < ∑ i ∈ S, w i * (x i) ^ 2`, `olsMinMSE` is a lower bound on the empirical mean squared
error `∑ i ∈ S, w i * (y i - b * x i) ^ 2` for every slope `b : ℝ`. -/
theorem olsMinMSE_le_empiricalMSE {ι : Type*} (S : Finset ι) (w x y : ι → ℝ)
    (hSx : 0 < ∑ i ∈ S, w i * (x i) ^ 2) (b : ℝ) :
    olsMinMSE (∑ i ∈ S, w i * (x i) ^ 2) (∑ i ∈ S, w i * (y i) ^ 2)
      (∑ i ∈ S, w i * (x i * y i)) ≤
      ∑ i ∈ S, w i * (y i - b * x i) ^ 2 := by
  let S_x : ℝ := ∑ i ∈ S, w i * (x i) ^ 2
  let S_y : ℝ := ∑ i ∈ S, w i * (y i) ^ 2
  let S_xy : ℝ := ∑ i ∈ S, w i * (x i * y i)
  have hexpand : (∑ i ∈ S, w i * (y i - b * x i) ^ 2) =
      S_y + b ^ 2 * S_x - 2 * b * S_xy := by
    dsimp only [S_x, S_y, S_xy]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, olsMinMSE_def]
  have hdiff : (S_y + b ^ 2 * S_x - 2 * b * S_xy) - (S_y - S_xy ^ 2 / S_x) =
      S_x * (b - S_xy / S_x) ^ 2 := by
    dsimp only [S_x, S_y, S_xy] at hSx ⊢
    field_simp [hSx.ne']
    ring
  have hnn : 0 ≤ S_x * (b - S_xy / S_x) ^ 2 := mul_nonneg hSx.le (sq_nonneg _)
  linarith

/-- **OLS correlation-versus-risk identity**: for nonvanishing second moments `S_x ≠ 0` and
`S_y ≠ 0`, the squared correlation `ρ ^ 2 = olsCorrelationSq S_x S_y S_xy` and minimum mean squared
error `MSE = olsMinMSE S_x S_y S_xy` satisfy `ρ ^ 2 = 1 - MSE / S_y`. -/
theorem olsCorrelationSq_eq_one_sub_mse_div {S_x S_y S_xy : ℝ} (hSx : S_x ≠ 0) (hSy : S_y ≠ 0) :
    olsCorrelationSq S_x S_y S_xy = 1 - olsMinMSE S_x S_y S_xy / S_y := by
  rw [olsCorrelationSq_def, olsMinMSE_def]
  field_simp [hSx, hSy]
  ring

end ControlVariates

end Papers.arxiv_2305_06884

end
