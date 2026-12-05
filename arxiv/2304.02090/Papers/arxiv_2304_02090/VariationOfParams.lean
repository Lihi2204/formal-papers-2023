module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.OperatorDefs
public import Papers.arxiv_2304_02090.CharFunDefs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Sturm–Liouville Operators with Frozen Argument: Variation of Parameters and Boundary Matrix

Fundamental ODE kernels `cosH2` and `sincH2`, variation-of-parameters kernel `inhomKernel`,
Gronwall uniqueness, and $2 \times 2$ analytic boundary matrix characterization
$\det M(\mu) = (-1)^\alpha \Delta(\mu)$ in Lean with standard Lean axioms for Maria Kuznetsova,
*Uniform stability of recovering the Sturm-Liouville operators with frozen argument*
(`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **ODE kernels**: `Papers.arxiv_2304_02090.hasDerivAt_cosSqrt`,
  `Papers.arxiv_2304_02090.hasDerivAt_sincSqrt`,
  `Papers.arxiv_2304_02090.cosSqrt_sq_add_mul_sincSqrt_sq`,
  `Papers.arxiv_2304_02090.sincSqrt_sub_eq`, `Papers.arxiv_2304_02090.cosSqrt_sub_eq`,
  `Papers.arxiv_2304_02090.cosH2`, `Papers.arxiv_2304_02090.sincH2`.
* **Inhomogeneous solver & uniqueness**: `Papers.arxiv_2304_02090.inhomKernel`,
  `Papers.arxiv_2304_02090.eq_zero_of_neg_deriv2_sub_smul_eq_zero`,
  `Papers.arxiv_2304_02090.eq_inhomKernel_add_comb`.
* **Boundary matrix & spectrum**: `Papers.arxiv_2304_02090.baseFundSol`,
  `Papers.arxiv_2304_02090.bvpMatrix`, `Papers.arxiv_2304_02090.det_bvpMatrix`,
  `Papers.arxiv_2304_02090.differentiable_bvpMatrix`,
  `Papers.arxiv_2304_02090.bvp_solve_iff_matrix`,
  `Papers.arxiv_2304_02090.isEigenvalue_iff_charFun_eq_zero`,
  `Papers.arxiv_2304_02090.tendsto_charFun_div_unperturbed_neg_sq`,
  `Papers.arxiv_2304_02090.charFun_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{SL-equation}` and `\eqref{bc}` (`lines 54–62`): `cosH2`, `sincH2`,
    `inhomKernel`, `bvpMatrix`, `bvp_solve_iff_matrix`.
  - Section 2, characteristic function and eigenvalue equivalence (`lines 135–145`):
    `det_bvpMatrix`, `isEigenvalue_iff_charFun_eq_zero`, `charFun_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Fundamental ODE identities and kernels `cosH2` and `sincH2` -/

private lemma exists_complex_sqrt (μ : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = μ := by
  by_cases hμ : μ = 0
  · exact ⟨0, by simp [hμ]⟩
  · refine ⟨Complex.exp (Complex.log μ / 2), ?_⟩
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by ring,
      Complex.exp_log hμ]

/-- Value of `cosSqrt c 0` is `1`. -/
@[simp] theorem cosSqrt_at_zero (c : ℝ) : cosSqrt c 0 = 1 := by simpa using cosSqrt_sq c 0

/-- Value of `sincSqrt c 0` is `c`. -/
@[simp] theorem sincSqrt_at_zero (c : ℝ) : sincSqrt c 0 = (c : ℂ) := by
  simpa using sincSqrt_sq c 0

/-- Value of `cosSqrt 0 μ` is `1`. -/
@[simp] theorem cosSqrt_zero (μ : ℂ) : cosSqrt 0 μ = 1 := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ; simp

/-- Value of `sincSqrt 0 μ` is `0`. -/
@[simp] theorem sincSqrt_zero (μ : ℂ) : sincSqrt 0 μ = 0 := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ; simp

/-- Continuity of `t ↦ cosSqrt t μ` on `ℝ`. -/
@[fun_prop] theorem continuous_cosSqrt_arg (μ : ℂ) : Continuous (fun t : ℝ ↦ cosSqrt t μ) :=
  continuous_uncurry_cosSqrt.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `t ↦ sincSqrt t μ` on `ℝ`. -/
@[fun_prop] theorem continuous_sincSqrt_arg (μ : ℂ) : Continuous (fun t : ℝ ↦ sincSqrt t μ) :=
  continuous_uncurry_sincSqrt.comp (continuous_id.prodMk continuous_const)

/-- Spatial derivative of `t ↦ cosSqrt t μ` is `-μ * sincSqrt x μ`. -/
theorem hasDerivAt_cosSqrt (x : ℝ) (μ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ cosSqrt t μ) (-μ * sincSqrt x μ) x := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul]
    have hfun : (fun t : ℝ ↦ cosSqrt t 0) = fun _ ↦ (1 : ℂ) := funext fun t ↦ cosSqrt_at_zero t
    rw [hfun]; exact hasDerivAt_const x (1 : ℂ)
  · have hfun : (fun t : ℝ ↦ cosSqrt t (ρ ^ 2)) = fun t : ℝ ↦ Complex.cos ((t : ℂ) * ρ) :=
      funext fun t ↦ cosSqrt_sq t ρ
    rw [hfun, sincSqrt_sq_of_ne_zero hρ]
    have hd := ((Complex.hasDerivAt_cos ((x : ℂ) * ρ)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const ρ)).comp_ofReal
    have heq : -(Complex.sin ((x : ℂ) * ρ) * ρ) =
        -(ρ ^ 2) * (Complex.sin ((x : ℂ) * ρ) / ρ) := by field_simp [hρ]
    simpa [Function.comp_def, heq] using hd

/-- Spatial derivative of `t ↦ sincSqrt t μ` is `cosSqrt x μ`. -/
theorem hasDerivAt_sincSqrt (x : ℝ) (μ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ sincSqrt t μ) (cosSqrt x μ) x := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
  by_cases hρ : ρ = 0
  · subst hρ
    have hfun : (fun t : ℝ ↦ sincSqrt t 0) = fun t : ℝ ↦ (t : ℂ) :=
      funext fun t ↦ sincSqrt_at_zero t
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cosSqrt_at_zero]
    rw [hfun]; simpa using (hasDerivAt_id x).ofReal_comp
  · have hfun : (fun t : ℝ ↦ sincSqrt t (ρ ^ 2)) =
        fun t : ℝ ↦ Complex.sin ((t : ℂ) * ρ) / ρ :=
      funext fun t ↦ sincSqrt_sq_of_ne_zero hρ t
    rw [hfun, cosSqrt_sq]
    have hd := (((Complex.hasDerivAt_sin ((x : ℂ) * ρ)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const ρ)).comp_ofReal).div_const ρ
    have heq : Complex.cos ((x : ℂ) * ρ) * ρ / ρ = Complex.cos ((x : ℂ) * ρ) := by
      field_simp [hρ]
    simpa [Function.comp_def, heq] using hd

/-- Pythagorean / Wronskian identity `cosSqrt x μ ^ 2 + μ * sincSqrt x μ ^ 2 = 1`. -/
theorem cosSqrt_sq_add_mul_sincSqrt_sq (x : ℝ) (μ : ℂ) :
    cosSqrt x μ ^ 2 + μ * sincSqrt x μ ^ 2 = 1 := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · rw [cosSqrt_sq, sincSqrt_sq_of_ne_zero hρ]
    have htrig := Complex.cos_sq_add_sin_sq ((x : ℂ) * ρ)
    calc Complex.cos ((x : ℂ) * ρ) ^ 2 + ρ ^ 2 * (Complex.sin ((x : ℂ) * ρ) / ρ) ^ 2
        = Complex.cos ((x : ℂ) * ρ) ^ 2 + Complex.sin ((x : ℂ) * ρ) ^ 2 := by
          congr 1; field_simp [hρ]
      _ = 1 := htrig

/-- Sine addition formula for `sincSqrt (x - t) μ`. -/
theorem sincSqrt_sub_eq (x t : ℝ) (μ : ℂ) :
    sincSqrt (x - t) μ = sincSqrt x μ * cosSqrt t μ - cosSqrt x μ * sincSqrt t μ := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · rw [sincSqrt_sq_of_ne_zero hρ, sincSqrt_sq_of_ne_zero hρ, sincSqrt_sq_of_ne_zero hρ,
      cosSqrt_sq, cosSqrt_sq, Complex.ofReal_sub, sub_mul, Complex.sin_sub]; ring

/-- Cosine addition formula for `cosSqrt (x - t) μ`. -/
theorem cosSqrt_sub_eq (x t : ℝ) (μ : ℂ) :
    cosSqrt (x - t) μ = cosSqrt x μ * cosSqrt t μ + μ * sincSqrt x μ * sincSqrt t μ := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · rw [cosSqrt_sq, cosSqrt_sq, cosSqrt_sq, sincSqrt_sq_of_ne_zero hρ,
      sincSqrt_sq_of_ne_zero hρ, Complex.ofReal_sub, sub_mul, Complex.cos_sub]
    have hmul : ρ ^ 2 * (Complex.sin ((x : ℂ) * ρ) / ρ) * (Complex.sin ((t : ℂ) * ρ) / ρ) =
        Complex.sin ((x : ℂ) * ρ) * Complex.sin ((t : ℂ) * ρ) := by field_simp [hρ]
    rw [hmul]

private lemma deriv2_eq_neg_smul_toL2 (y : IntervalH2Pi) (μ : ℂ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi)) (hdef : y.deriv2 = potentialL2OfContinuousOn f hf)
    (hpt : ∀ t (ht : t ∈ Ioo (0 : ℝ) Real.pi), f t = -μ * y.val ⟨t, Ioo_subset_Icc_self ht⟩) :
    y.deriv2 = -μ • y.toL2 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_potentialL2OfContinuousOn_ae f hf,
    IntervalH2Pi.coeFn_toL2_ae y, Lp.coeFn_smul (-μ) y.toL2] with t hmem ht1 ht2 hts
  rw [hdef, ht1, hpt t hmem, hts, Pi.smul_apply, smul_eq_mul, ht2,
    projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hmem)]

/-- Cosine-mode fundamental solution $C_\mu \in W^{2,2}(0, \pi; \mathbb{C})$ satisfying
$-y'' - \mu y = 0$ with $C_\mu(0) = 1$, $C_\mu'(0) = 0$. -/
noncomputable def cosH2 (μ : ℂ) : IntervalH2Pi where
  val := ⟨fun x ↦ cosSqrt x.1 μ, (continuous_cosSqrt_arg μ).comp continuous_subtype_val⟩
  deriv1 := ⟨fun x ↦ -μ * sincSqrt x.1 μ,
    continuous_const.mul ((continuous_sincSqrt_arg μ).comp continuous_subtype_val)⟩
  deriv2 := potentialL2OfContinuousOn (fun t ↦ -μ * cosSqrt t μ)
    (by fun_prop : Continuous fun t : ℝ ↦ -μ * cosSqrt t μ).continuousOn
  val_eq_integral x := by
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hcongr : (∫ t in (0 : ℝ)..x.1,
        -μ * sincSqrt (projIcc 0 Real.pi Real.pi_pos.le t).1 μ) =
        ∫ t in (0 : ℝ)..x.1, -μ * sincSqrt t μ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [projIcc_of_mem Real.pi_pos.le (uIcc_subset_Icc h0 x.2 ht)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_cosSqrt t μ)
      ((by fun_prop : Continuous fun t : ℝ ↦ -μ * sincSqrt t μ).intervalIntegrable 0 x.1)
    simp only [ContinuousMap.coe_mk, cosSqrt_zero] at hcongr hftc ⊢; rw [hcongr, hftc]; ring
  deriv1_eq_integral x := by
    have hint := integral_potentialL2OfContinuousOn_mul (fun t ↦ -μ * cosSqrt t μ)
      (by fun_prop : Continuous fun t : ℝ ↦ -μ * cosSqrt t μ).continuousOn
      (left_mem_Icc.mpr Real.pi_pos.le) x.2 (fun _ ↦ 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_sincSqrt t μ).const_mul (-μ))
      ((by fun_prop : Continuous fun t : ℝ ↦ -μ * cosSqrt t μ).intervalIntegrable 0 x.1)
    simp only [mul_one, ContinuousMap.coe_mk, sincSqrt_zero, mul_zero, zero_add] at hint hftc ⊢
    rw [hint, hftc]; ring

@[simp, grind =] theorem cosH2_val (μ : ℂ) (x : Icc (0 : ℝ) Real.pi) :
    (cosH2 μ).val x = cosSqrt x.1 μ := by rfl

@[simp, grind =] theorem cosH2_deriv1 (μ : ℂ) (x : Icc (0 : ℝ) Real.pi) :
    (cosH2 μ).deriv1 x = -μ * sincSqrt x.1 μ := by rfl

@[simp, grind =] theorem cosH2_deriv2 (μ : ℂ) : (cosH2 μ).deriv2 = -μ • (cosH2 μ).toL2 :=
  deriv2_eq_neg_smul_toL2 (cosH2 μ) μ _ _ rfl fun _ _ ↦ rfl

/-- Differential equation `-(cosH2 μ).deriv2 - μ • (cosH2 μ).toL2 = 0`. -/
theorem neg_deriv2_sub_smul_cosH2 (μ : ℂ) : -(cosH2 μ).deriv2 - μ • (cosH2 μ).toL2 = 0 := by
  rw [cosH2_deriv2, neg_smul, neg_neg, sub_self]

/-- Point evaluation of `cosH2 μ` on `[0, π]`. -/
theorem cosH2_evalAt (μ : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    IntervalH2Pi.evalAt x (cosH2 μ) = cosSqrt x μ := by
  rw [IntervalH2Pi.evalAt_apply, projIcc_of_mem Real.pi_pos.le hx, cosH2_val]

/-- Left value `cosH2 μ (0) = 1`. -/
theorem cosH2_traceOrder_zero (μ : ℂ) : IntervalH2Pi.traceOrder 0 0 (cosH2 μ) = 1 := by
  rw [IntervalH2Pi.traceOrder_zero, cosH2_evalAt μ (left_mem_Icc.mpr Real.pi_pos.le), cosSqrt_zero]

/-- Left derivative `(cosH2 μ)'(0) = 0`. -/
theorem cosH2_traceOrder_one (μ : ℂ) : IntervalH2Pi.traceOrder 1 0 (cosH2 μ) = 0 := by
  rw [IntervalH2Pi.traceOrder_one, projIcc_left, cosH2_deriv1]; simp

/-- Trace of order `β` of `cosH2 μ` on `[0, π]`. -/
theorem cosH2_traceOrder (μ : ℂ) (β : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    IntervalH2Pi.traceOrder β x (cosH2 μ) =
      if β = 0 then cosSqrt x μ else -μ * sincSqrt x μ := by
  fin_cases β
  · simp [cosH2_evalAt μ hx]
  · simp [projIcc_of_mem Real.pi_pos.le hx]

/-- Sine-mode fundamental solution $S_\mu \in W^{2,2}(0, \pi; \mathbb{C})$ satisfying
$-y'' - \mu y = 0$ with $S_\mu(0) = 0$, $S_\mu'(0) = 1$. -/
noncomputable def sincH2 (μ : ℂ) : IntervalH2Pi where
  val := ⟨fun x ↦ sincSqrt x.1 μ, (continuous_sincSqrt_arg μ).comp continuous_subtype_val⟩
  deriv1 := ⟨fun x ↦ cosSqrt x.1 μ, (continuous_cosSqrt_arg μ).comp continuous_subtype_val⟩
  deriv2 := potentialL2OfContinuousOn (fun t ↦ -μ * sincSqrt t μ)
    (by fun_prop : Continuous fun t : ℝ ↦ -μ * sincSqrt t μ).continuousOn
  val_eq_integral x := by
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hcongr : (∫ t in (0 : ℝ)..x.1,
        cosSqrt (projIcc 0 Real.pi Real.pi_pos.le t).1 μ) =
        ∫ t in (0 : ℝ)..x.1, cosSqrt t μ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [projIcc_of_mem Real.pi_pos.le (uIcc_subset_Icc h0 x.2 ht)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_sincSqrt t μ)
      ((continuous_cosSqrt_arg μ).intervalIntegrable 0 x.1)
    simp only [ContinuousMap.coe_mk, sincSqrt_zero, zero_add] at hcongr hftc ⊢
    rw [hcongr, hftc]; ring
  deriv1_eq_integral x := by
    have hint := integral_potentialL2OfContinuousOn_mul (fun t ↦ -μ * sincSqrt t μ)
      (by fun_prop : Continuous fun t : ℝ ↦ -μ * sincSqrt t μ).continuousOn
      (left_mem_Icc.mpr Real.pi_pos.le) x.2 (fun _ ↦ 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_cosSqrt t μ)
      ((by fun_prop : Continuous fun t : ℝ ↦ -μ * sincSqrt t μ).intervalIntegrable 0 x.1)
    simp only [mul_one, ContinuousMap.coe_mk, cosSqrt_zero] at hint hftc ⊢; rw [hint, hftc]; ring

@[simp, grind =] theorem sincH2_val (μ : ℂ) (x : Icc (0 : ℝ) Real.pi) :
    (sincH2 μ).val x = sincSqrt x.1 μ := by rfl

@[simp, grind =] theorem sincH2_deriv1 (μ : ℂ) (x : Icc (0 : ℝ) Real.pi) :
    (sincH2 μ).deriv1 x = cosSqrt x.1 μ := by rfl

@[simp, grind =] theorem sincH2_deriv2 (μ : ℂ) : (sincH2 μ).deriv2 = -μ • (sincH2 μ).toL2 :=
  deriv2_eq_neg_smul_toL2 (sincH2 μ) μ _ _ rfl fun _ _ ↦ rfl

/-- Differential equation `-(sincH2 μ).deriv2 - μ • (sincH2 μ).toL2 = 0`. -/
theorem neg_deriv2_sub_smul_sincH2 (μ : ℂ) : -(sincH2 μ).deriv2 - μ • (sincH2 μ).toL2 = 0 := by
  rw [sincH2_deriv2, neg_smul, neg_neg, sub_self]

/-- Point evaluation of `sincH2 μ` on `[0, π]`. -/
theorem sincH2_evalAt (μ : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    IntervalH2Pi.evalAt x (sincH2 μ) = sincSqrt x μ := by
  rw [IntervalH2Pi.evalAt_apply, projIcc_of_mem Real.pi_pos.le hx, sincH2_val]

/-- Left value `sincH2 μ (0) = 0`. -/
theorem sincH2_traceOrder_zero (μ : ℂ) : IntervalH2Pi.traceOrder 0 0 (sincH2 μ) = 0 := by
  rw [IntervalH2Pi.traceOrder_zero, sincH2_evalAt μ (left_mem_Icc.mpr Real.pi_pos.le),
    sincSqrt_zero]

/-- Left derivative `(sincH2 μ)'(0) = 1`. -/
theorem sincH2_traceOrder_one (μ : ℂ) : IntervalH2Pi.traceOrder 1 0 (sincH2 μ) = 1 := by
  rw [IntervalH2Pi.traceOrder_one, projIcc_left, sincH2_deriv1]; simp

/-- Trace of order `β` of `sincH2 μ` on `[0, π]`. -/
theorem sincH2_traceOrder (μ : ℂ) (β : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    IntervalH2Pi.traceOrder β x (sincH2 μ) =
      if β = 0 then sincSqrt x μ else cosSqrt x μ := by
  fin_cases β
  · simp [sincH2_evalAt μ hx]
  · simp [projIcc_of_mem Real.pi_pos.le hx]

/-! ### 2. Variation-of-parameters inhomogeneous solver `inhomKernel` -/

private lemma integral_mul_intervalIntegral_eq {x : ℝ} (hx : 0 ≤ x) {u v : ℝ → ℂ}
    (hu : IntervalIntegrable u volume 0 x) (hv : IntervalIntegrable v volume 0 x) :
    (∫ s in (0 : ℝ)..x, u s * ∫ t in (0 : ℝ)..s, v t) =
      ∫ t in (0 : ℝ)..x, (∫ s in t..x, u s) * v t := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let K : ℝ → ℝ → ℂ := fun s t ↦ if t ≤ s then u s * v t else 0
  have hu_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hu
  have hv_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hv
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ι 0 x)).prod (volume.restrict (Ioc 0 x))) := by
    rw [uIoc_of_le hx]
    have heq : Function.uncurry K = S.indicator (fun p : ℝ × ℝ ↦ u p.1 * v p.2) := by
      funext ⟨s, t⟩; simp [K, S, Set.indicator_apply]
    rw [heq]
    exact (hu_int.mul_prod hv_int).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := MeasureTheory.intervalIntegral_integral_swap hK_int
  have hLHS : (∫ s in (0 : ℝ)..x, ∫ t, K s t ∂(volume.restrict (Ioc 0 x))) =
      ∫ s in (0 : ℝ)..x, u s * ∫ t in (0 : ℝ)..s, v t := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx] at hs
    have hind : K s = (Iic s).indicator (fun t ↦ u s * v t) := by
      ext t; simp [K, Set.indicator_apply]
    have hset : Ioc 0 x ∩ Iic s = Ioc 0 s := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨ht0, _⟩, hts⟩ ↦ ⟨ht0, hts⟩, fun ⟨ht0, hts⟩ ↦ ⟨⟨ht0, hts.trans hs.2⟩, hts⟩⟩
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic, hset,
      ← intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_const_mul]
  have hRHS : (∫ t, (∫ s in (0 : ℝ)..x, K s t) ∂(volume.restrict (Ioc 0 x))) =
      ∫ t in (0 : ℝ)..x, (∫ s in t..x, u s) * v t := by
    rw [intervalIntegral.integral_of_le hx]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hind : (fun s ↦ K s t) = (Ici t).indicator (fun s ↦ u s * v t) := by
      ext s; simp [K, Set.indicator_apply]
    have hset : Ioc 0 x ∩ Ici t = Icc t x := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hsx⟩, hts⟩ ↦ ⟨hts, hsx⟩,
        fun ⟨hts, hsx⟩ ↦ ⟨⟨ht.1.trans_le hts, hsx⟩, hts⟩⟩
    rw [intervalIntegral.integral_of_le hx, hind,
      MeasureTheory.setIntegral_indicator measurableSet_Ici, hset,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_mul_const]
  rw [← hLHS, hswap, hRHS]

private lemma continuousOn_inhomPrimitive (f : PotentialL2) {g : ℝ → ℂ} (hg : Continuous g) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t * g t) (Icc (0 : ℝ) Real.pi) := by
  have hint := intervalIntegrable_potentialL2_mul_continuousOn f (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) hg.continuousOn
  have hIcc : IntegrableOn (fun t ↦ (f : ℝ → ℂ) t * g t) (uIcc 0 Real.pi) volume := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  rw [← uIcc_of_le Real.pi_pos.le]; exact intervalIntegral.continuousOn_primitive_interval hIcc

private lemma continuous_inhomPrimitive (f : PotentialL2) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous fun x : Icc (0 : ℝ) Real.pi ↦ ∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * g t :=
  continuousOn_iff_continuous_domRestrict.mp (continuousOn_inhomPrimitive f hg)

private lemma inhom_swap_aux (f : PotentialL2) {u v U : ℝ → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hU : ∀ s, HasDerivAt U (u s) s)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    (∫ s in (0 : ℝ)..x, u s * ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * v t) =
      U x * (∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t * v t) -
        ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t * (U t * v t) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hfv := intervalIntegrable_potentialL2_mul_continuousOn f h0 hx hv.continuousOn
  have hswap := integral_mul_intervalIntegral_eq hx.1 (hu.intervalIntegrable 0 x) hfv
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun s ↦ (hU s).continuousAt
  have hsub : ∀ t, (∫ s in t..x, u s) * ((f : ℝ → ℂ) t * v t) =
      (U x * ((f : ℝ → ℂ) t * v t)) - ((f : ℝ → ℂ) t * (U t * v t)) := fun t ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hU s) (hu.intervalIntegrable t x)]
    ring
  have hUfv : IntervalIntegrable (fun t ↦ (f : ℝ → ℂ) t * (U t * v t)) volume 0 x :=
    intervalIntegrable_potentialL2_mul_continuousOn f h0 hx
      (hU_cont.continuousOn.mul hv.continuousOn)
  rw [hswap]; simp_rw [hsub]
  rw [intervalIntegral.integral_sub (hfv.const_mul (U x)) hUfv, intervalIntegral.integral_const_mul]

private noncomputable def inhomVal (μ : ℂ) (f : PotentialL2) : C(Icc (0 : ℝ) Real.pi, ℂ) where
  toFun x :=
    sincSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * cosSqrt t μ) -
      cosSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * sincSqrt t μ)
  continuous_toFun :=
    (((continuous_sincSqrt_arg μ).comp continuous_subtype_val).mul
      (continuous_inhomPrimitive f (continuous_cosSqrt_arg μ))).sub
      (((continuous_cosSqrt_arg μ).comp continuous_subtype_val).mul
        (continuous_inhomPrimitive f (continuous_sincSqrt_arg μ)))

private noncomputable def inhomDeriv1 (μ : ℂ) (f : PotentialL2) : C(Icc (0 : ℝ) Real.pi, ℂ) where
  toFun x :=
    cosSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * cosSqrt t μ) +
      μ * sincSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * sincSqrt t μ)
  continuous_toFun :=
    (((continuous_cosSqrt_arg μ).comp continuous_subtype_val).mul
      (continuous_inhomPrimitive f (continuous_cosSqrt_arg μ))).add
      ((continuous_const.mul ((continuous_sincSqrt_arg μ).comp continuous_subtype_val)).mul
        (continuous_inhomPrimitive f (continuous_sincSqrt_arg μ)))

private lemma inhomKernel_val_eq_int (μ : ℂ) (f : PotentialL2) (x : Icc (0 : ℝ) Real.pi) :
    inhomVal μ f x =
      inhomVal μ f ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ +
        ∫ s in (0 : ℝ)..x.1, inhomDeriv1 μ f (projIcc 0 Real.pi Real.pi_pos.le s) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hp1_int : IntervalIntegrable (fun s ↦ cosSqrt s μ *
      ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * cosSqrt t μ) volume 0 x.1 :=
    (((continuous_cosSqrt_arg μ).continuousOn.mul
      (continuousOn_inhomPrimitive f (continuous_cosSqrt_arg μ))).mono
      (uIcc_subset_Icc h0 x.2)).intervalIntegrable
  have hp2_int : IntervalIntegrable (fun s ↦ (μ * sincSqrt s μ) *
      ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * sincSqrt t μ) volume 0 x.1 :=
    (((continuousOn_const.mul (continuous_sincSqrt_arg μ).continuousOn).mul
      (continuousOn_inhomPrimitive f (continuous_sincSqrt_arg μ))).mono
      (uIcc_subset_Icc h0 x.2)).intervalIntegrable
  have hcongr : (∫ s in (0 : ℝ)..x.1, inhomDeriv1 μ f (projIcc 0 Real.pi Real.pi_pos.le s)) =
      (∫ s in (0 : ℝ)..x.1, cosSqrt s μ * ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * cosSqrt t μ) +
        ∫ s in (0 : ℝ)..x.1,
          (μ * sincSqrt s μ) * ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * sincSqrt t μ := by
    rw [← intervalIntegral.integral_add hp1_int hp2_int]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [projIcc_of_mem Real.pi_pos.le (uIcc_subset_Icc h0 x.2 hs)]; rfl
  have h1 := inhom_swap_aux f (continuous_cosSqrt_arg μ) (continuous_cosSqrt_arg μ)
    (U := fun s ↦ sincSqrt s μ) (fun s ↦ hasDerivAt_sincSqrt s μ) x.2
  have h2 := inhom_swap_aux f (by fun_prop : Continuous fun s ↦ μ * sincSqrt s μ)
    (continuous_sincSqrt_arg μ) (U := fun s ↦ -cosSqrt s μ)
    (fun s ↦ ((hasDerivAt_cosSqrt s μ).neg).congr_deriv (by ring)) x.2
  have hcancel : (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * (sincSqrt t μ * cosSqrt t μ)) +
      ∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * ((-cosSqrt t μ) * sincSqrt t μ) = 0 := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_potentialL2_mul_continuousOn f h0 x.2 (by fun_prop))
      (intervalIntegrable_potentialL2_mul_continuousOn f h0 x.2 (by fun_prop))]
    exact (intervalIntegral.integral_congr fun t _ ↦ by ring).trans intervalIntegral.integral_zero
  have hzero : inhomVal μ f ⟨0, h0⟩ = 0 := by simp [inhomVal]
  rw [hzero, zero_add, hcongr, h1, h2]
  change inhomVal μ f x = _
  simp only [inhomVal, ContinuousMap.coe_mk]
  linear_combination hcancel

private lemma inhomKernel_deriv1_eq_int (μ : ℂ) (f : PotentialL2) (x : Icc (0 : ℝ) Real.pi) :
    inhomDeriv1 μ f x =
      inhomDeriv1 μ f ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ +
        ∫ t in (0 : ℝ)..x.1, ((f - μ • potentialL2OfContinuousOn
          (fun s ↦ inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s))
          ((inhomVal μ f).continuous.comp continuous_projIcc).continuousOn : PotentialL2) :
          ℝ → ℂ) t := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  let uL2 : PotentialL2 := potentialL2OfContinuousOn
    (fun s ↦ inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s))
    ((inhomVal μ f).continuous.comp continuous_projIcc).continuousOn
  have hae : ((f - μ • uL2 : PotentialL2) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun s ↦ (f : ℝ → ℂ) s - μ * inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s) := by
    filter_upwards [Lp.coeFn_sub f (μ • uL2), Lp.coeFn_smul μ uL2,
      coeFn_potentialL2OfContinuousOn_ae
        (fun s ↦ inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s))
        ((inhomVal μ f).continuous.comp continuous_projIcc).continuousOn] with s hs1 hs2 hs3
    rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, smul_eq_mul, hs3]
  have hint_eq : (∫ t in (0 : ℝ)..x.1, ((f - μ • uL2 : PotentialL2) : ℝ → ℂ) t) =
      (∫ s in (0 : ℝ)..x.1, (f : ℝ → ℂ) s) -
        μ * ∫ s in (0 : ℝ)..x.1, inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s) := by
    have hcongr1 : (∫ t in (0 : ℝ)..x.1, ((f - μ • uL2 : PotentialL2) : ℝ → ℂ) t) =
        ∫ s in (0 : ℝ)..x.1,
          ((f : ℝ → ℂ) s - μ * inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s)) :=
      intervalIntegral.integral_congr_ae <| by
        filter_upwards [ae_uIoc_of_ae_Ioo hae h0 x.2] with s hs hm; exact hs hm
    rw [hcongr1, intervalIntegral.integral_sub (intervalIntegrable_potentialL2 f h0 x.2)
      ((by fun_prop : Continuous _).intervalIntegrable 0 x.1), intervalIntegral.integral_const_mul]
  have hp1_int : IntervalIntegrable (fun s ↦ (-μ * sincSqrt s μ) *
      ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * cosSqrt t μ) volume 0 x.1 :=
    (((by fun_prop : Continuous fun s : ℝ ↦ -μ * sincSqrt s μ).continuousOn.mul
      (continuousOn_inhomPrimitive f (continuous_cosSqrt_arg μ))).mono
      (uIcc_subset_Icc h0 x.2)).intervalIntegrable
  have hp2_int : IntervalIntegrable (fun s ↦ (μ * cosSqrt s μ) *
      ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * sincSqrt t μ) volume 0 x.1 :=
    (((by fun_prop : Continuous fun s : ℝ ↦ μ * cosSqrt s μ).continuousOn.mul
      (continuousOn_inhomPrimitive f (continuous_sincSqrt_arg μ))).mono
      (uIcc_subset_Icc h0 x.2)).intervalIntegrable
  have hneg_mul : -μ * (∫ s in (0 : ℝ)..x.1, inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s)) =
      (∫ s in (0 : ℝ)..x.1, (-μ * sincSqrt s μ) *
        ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * cosSqrt t μ) +
      ∫ s in (0 : ℝ)..x.1, (μ * cosSqrt s μ) *
        ∫ t in (0 : ℝ)..s, (f : ℝ → ℂ) t * sincSqrt t μ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hp1_int hp2_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [projIcc_of_mem Real.pi_pos.le (uIcc_subset_Icc h0 x.2 hs)]
    change (-μ) * (sincSqrt s μ * _ - cosSqrt s μ * _) = _; ring
  have h1 := inhom_swap_aux f (by fun_prop : Continuous fun s ↦ -μ * sincSqrt s μ)
    (continuous_cosSqrt_arg μ) (fun s ↦ hasDerivAt_cosSqrt s μ) x.2
  have h2 := inhom_swap_aux f (by fun_prop : Continuous fun s ↦ μ * cosSqrt s μ)
    (continuous_sincSqrt_arg μ) (fun s ↦ (hasDerivAt_sincSqrt s μ).const_mul μ) x.2
  have hpyth : (∫ s in (0 : ℝ)..x.1, (f : ℝ → ℂ) s) -
      ((∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * (cosSqrt t μ * cosSqrt t μ)) +
        ∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * (μ * sincSqrt t μ * sincSqrt t μ)) = 0 := by
    have hi1 := intervalIntegrable_potentialL2_mul_continuousOn f h0 x.2
      (by fun_prop : Continuous fun s : ℝ ↦ cosSqrt s μ * cosSqrt s μ).continuousOn
    have hi2 := intervalIntegrable_potentialL2_mul_continuousOn f h0 x.2
      (by fun_prop : Continuous fun s : ℝ ↦ μ * sincSqrt s μ * sincSqrt s μ).continuousOn
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_sub (intervalIntegrable_potentialL2 f h0 x.2) (hi1.add hi2)]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    linear_combination -((f : ℝ → ℂ) t) * (cosSqrt_sq_add_mul_sincSqrt_sq t μ)
  have hzero : inhomDeriv1 μ f ⟨0, h0⟩ = 0 := by simp [inhomDeriv1]
  rw [hzero, zero_add, hint_eq, sub_eq_add_neg, ← neg_mul, hneg_mul, h1, h2]
  change inhomDeriv1 μ f x = _
  simp only [inhomDeriv1, ContinuousMap.coe_mk]
  linear_combination -hpyth

private noncomputable def inhomKernelFun (μ : ℂ) (f : PotentialL2) : IntervalH2Pi where
  val := inhomVal μ f
  deriv1 := inhomDeriv1 μ f
  deriv2 := f - μ • potentialL2OfContinuousOn
    (fun s ↦ inhomVal μ f (projIcc 0 Real.pi Real.pi_pos.le s))
    ((inhomVal μ f).continuous.comp continuous_projIcc).continuousOn
  val_eq_integral := inhomKernel_val_eq_int μ f
  deriv1_eq_integral := inhomKernel_deriv1_eq_int μ f

/-- Variation-of-parameters inhomogeneous ODE solver $K_\mu : L_2(0,\pi;\mathbb{C}) \to
W^{2,2}(0,\pi;\mathbb{C})$ satisfying $u'' + \mu u = f$ with $u(0) = u'(0) = 0$. -/
noncomputable def inhomKernel (μ : ℂ) : PotentialL2 →ₗ[ℂ] IntervalH2Pi where
  toFun := inhomKernelFun μ
  map_add' f₁ f₂ := by
    refine IntervalH2Pi.ext_val fun x ↦ ?_
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    simp only [inhomKernelFun, IntervalH2Pi.val_add, ContinuousMap.add_apply]
    change inhomVal μ (f₁ + f₂) x = inhomVal μ f₁ x + inhomVal μ f₂ x
    simp only [inhomVal, ContinuousMap.coe_mk]
    rw [integral_potentialL2_add_mul f₁ f₂ h0 x.2 (continuous_cosSqrt_arg μ).continuousOn,
      integral_potentialL2_add_mul f₁ f₂ h0 x.2 (continuous_sincSqrt_arg μ).continuousOn]; ring
  map_smul' c f := by
    refine IntervalH2Pi.ext_val fun x ↦ ?_
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    simp only [inhomKernelFun, RingHom.id_apply, IntervalH2Pi.val_smul, ContinuousMap.smul_apply,
      smul_eq_mul]
    change inhomVal μ (c • f) x = c * inhomVal μ f x
    simp only [inhomVal, ContinuousMap.coe_mk]
    rw [integral_potentialL2_smul_mul c f h0 x.2, integral_potentialL2_smul_mul c f h0 x.2]; ring

@[simp] theorem inhomKernel_val_apply (μ : ℂ) (f : PotentialL2) (x : Icc (0 : ℝ) Real.pi) :
    (inhomKernel μ f).val x =
      sincSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * cosSqrt t μ) -
        cosSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * sincSqrt t μ) := by rfl

@[simp] theorem inhomKernel_deriv1_apply (μ : ℂ) (f : PotentialL2) (x : Icc (0 : ℝ) Real.pi) :
    (inhomKernel μ f).deriv1 x =
      cosSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * cosSqrt t μ) +
        μ * sincSqrt x.1 μ * (∫ t in (0 : ℝ)..x.1, (f : ℝ → ℂ) t * sincSqrt t μ) := by rfl

@[simp] theorem inhomKernel_deriv2 (μ : ℂ) (f : PotentialL2) :
    (inhomKernel μ f).deriv2 = f - μ • (inhomKernel μ f).toL2 := by
  change f - μ • potentialL2OfContinuousOn _ _ = f - μ • (inhomKernel μ f).toL2
  rw [IntervalH2Pi.toL2_def]; rfl

/-- Differential equation `(inhomKernel μ f).deriv2 + μ • (inhomKernel μ f).toL2 = f`. -/
theorem deriv2_add_smul_inhomKernel (μ : ℂ) (f : PotentialL2) :
    (inhomKernel μ f).deriv2 + μ • (inhomKernel μ f).toL2 = f := by
  rw [inhomKernel_deriv2, sub_add_cancel]

/-- Signed differential equation `-(inhomKernel μ f).deriv2 - μ • (inhomKernel μ f).toL2 = -f`. -/
theorem neg_deriv2_sub_smul_inhomKernel (μ : ℂ) (f : PotentialL2) :
    -(inhomKernel μ f).deriv2 - μ • (inhomKernel μ f).toL2 = -f := by
  rw [inhomKernel_deriv2]; abel

/-- Left value `inhomKernel μ f (0) = 0`. -/
theorem inhomKernel_evalAt_zero (μ : ℂ) (f : PotentialL2) :
    IntervalH2Pi.evalAt 0 (inhomKernel μ f) = 0 := by
  rw [IntervalH2Pi.evalAt_apply, projIcc_left, inhomKernel_val_apply]; simp

@[simp] theorem inhomKernel_traceOrder_zero (α : Fin 2) (μ : ℂ) (f : PotentialL2) :
    IntervalH2Pi.traceOrder α 0 (inhomKernel μ f) = 0 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · simp
  · simp [IntervalH2Pi.traceOrder_one, projIcc_left]

/-- Point-evaluation formula `(inhomKernel μ f)(x) = ∫_0^x f(t) S_μ(x - t) dt` on `[0, π]`. -/
theorem inhomKernel_evalAt_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) (μ : ℂ) (f : PotentialL2) :
    IntervalH2Pi.evalAt x (inhomKernel μ f) =
      ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t * sincSqrt (x - t) μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  rw [IntervalH2Pi.evalAt_apply, projIcc_of_mem Real.pi_pos.le hx, inhomKernel_val_apply]
  have hc_int := (intervalIntegrable_potentialL2_mul_continuousOn f h0 hx
    (continuous_cosSqrt_arg μ).continuousOn).const_mul (sincSqrt x μ)
  have hs_int := (intervalIntegrable_potentialL2_mul_continuousOn f h0 hx
    (continuous_sincSqrt_arg μ).continuousOn).const_mul (cosSqrt x μ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hc_int hs_int]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [sincSqrt_sub_eq]; ring

/-- First-derivative trace formula `(inhomKernel μ f)'(x) = ∫_0^x f(t) C_μ(x - t) dt` on
`[0, π]`. -/
theorem inhomKernel_traceOrder_one_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) (μ : ℂ)
    (f : PotentialL2) :
    IntervalH2Pi.traceOrder 1 x (inhomKernel μ f) =
      ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t * cosSqrt (x - t) μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  rw [IntervalH2Pi.traceOrder_one, projIcc_of_mem Real.pi_pos.le hx, inhomKernel_deriv1_apply]
  have hc_int := (intervalIntegrable_potentialL2_mul_continuousOn f h0 hx
    (continuous_cosSqrt_arg μ).continuousOn).const_mul (cosSqrt x μ)
  have hs_int := (intervalIntegrable_potentialL2_mul_continuousOn f h0 hx
    (continuous_sincSqrt_arg μ).continuousOn).const_mul (μ * sincSqrt x μ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hc_int hs_int]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [cosSqrt_sub_eq]; ring

/-! ### 3. Gronwall ODE uniqueness and variation-of-parameters decomposition -/

/-- Uniqueness for the homogeneous initial-value problem $y'' + \mu y = 0$ with
$y(0) = y'(0) = 0$. -/
theorem eq_zero_of_deriv2_add_smul_eq_zero {μ : ℂ} {y : IntervalH2Pi}
    (h0 : y.val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0)
    (h1 : y.deriv1 ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0)
    (heq : y.deriv2 + μ • y.toL2 = 0) : y = 0 := by
  have hderiv2 : y.deriv2 = (-μ) • y.toL2 := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left heq
  have hae : (y.deriv2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun t ↦ -μ * y.val (projIcc 0 Real.pi Real.pi_pos.le t) := by
    filter_upwards [Lp.coeFn_smul (-μ) y.toL2, IntervalH2Pi.coeFn_toL2_ae y] with t hsm ht
    rw [hderiv2, hsm, Pi.smul_apply, smul_eq_mul, ht]
  let u : ℝ → ℂ × ℂ := fun t ↦
    (y.val (projIcc 0 Real.pi Real.pi_pos.le t), y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t))
  let u' : ℝ → ℂ × ℂ := fun t ↦
    (y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t), -μ * y.val (projIcc 0 Real.pi Real.pi_pos.le t))
  have hu_cont : Continuous u :=
    (y.val.continuous.comp continuous_projIcc).prodMk (y.deriv1.continuous.comp continuous_projIcc)
  have hu_deriv : ∀ x ∈ Ico (0 : ℝ) Real.pi, HasDerivWithinAt u (u' x) (Ici x) x := by
    intro x hx
    have hIcc_ev : ∀ᶠ t in 𝓝[Ici x] x, t ∈ Icc (0 : ℝ) Real.pi :=
      eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.mono (Iio_mem_nhds hx.2) fun t ht htx ↦ ⟨hx.1.trans htx, ht.le⟩
    have hF1 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t,
        y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le s))
        (y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x)) x :=
      ((by fun_prop : Continuous _).integral_hasStrictDerivAt 0 x).hasDerivAt
    have hF2 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t,
        -μ * y.val (projIcc 0 Real.pi Real.pi_pos.le s))
        (-μ * y.val (projIcc 0 Real.pi Real.pi_pos.le x)) x :=
      ((by fun_prop : Continuous _).integral_hasStrictDerivAt 0 x).hasDerivAt
    have hev1 : (fun t ↦ y.val (projIcc 0 Real.pi Real.pi_pos.le t)) =ᶠ[𝓝[Ici x] x]
        fun t ↦ ∫ s in (0 : ℝ)..t, y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le s) :=
      hIcc_ev.mono fun t ht ↦ by
        have hftc := y.val_eq_integral ⟨t, ht⟩; rw [h0, zero_add] at hftc
        simpa [projIcc_of_mem Real.pi_pos.le ht] using hftc
    have hev2 : (fun t ↦ y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le t)) =ᶠ[𝓝[Ici x] x]
        fun t ↦ ∫ s in (0 : ℝ)..t, -μ * y.val (projIcc 0 Real.pi Real.pi_pos.le s) :=
      hIcc_ev.mono fun t ht ↦ by
        have hftc := y.deriv1_eq_integral ⟨t, ht⟩; rw [h1, zero_add] at hftc
        have hcongr : (∫ s in (0 : ℝ)..t, (y.deriv2 : ℝ → ℂ) s) =
            ∫ s in (0 : ℝ)..t, -μ * y.val (projIcc 0 Real.pi Real.pi_pos.le s) :=
          intervalIntegral.integral_congr_ae <| by
            filter_upwards [ae_uIoc_of_ae_Ioo hae (left_mem_Icc.mpr Real.pi_pos.le) ht] with s hs hm
            exact hs hm
        simpa [projIcc_of_mem Real.pi_pos.le ht, hcongr] using hftc
    exact (hF1.hasDerivWithinAt.congr_of_eventuallyEq hev1
      (hev1.self_of_nhdsWithin self_mem_Ici)).prodMk
      (hF2.hasDerivWithinAt.congr_of_eventuallyEq hev2 (hev2.self_of_nhdsWithin self_mem_Ici))
  have hu0 : u 0 = 0 := by ext <;> simp [u, projIcc_left, h0, h1]
  have hbound : ∀ x ∈ Ico (0 : ℝ) Real.pi, ‖u' x‖ ≤ max 1 ‖μ‖ * ‖u x‖ := fun x _ ↦ by
    rw [Prod.norm_def, Prod.norm_def]; dsimp only [u', u]; rw [norm_mul, norm_neg]
    refine max_le ?_
      (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (by positivity))
    calc ‖y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x)‖
        = 1 * ‖y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x)‖ := (one_mul _).symm
      _ ≤ max 1 ‖μ‖ * max ‖y.val (projIcc 0 Real.pi Real.pi_pos.le x)‖
            ‖y.deriv1 (projIcc 0 Real.pi Real.pi_pos.le x)‖ :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
  refine IntervalH2Pi.ext_val fun x ↦ ?_
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont.continuousOn
    hu_deriv hu0 hbound x.1 x.2
  simpa [u, projIcc_of_mem Real.pi_pos.le x.2] using congrArg Prod.fst hzero

/-- Uniqueness for $-y'' - \mu y = 0$ with $y(0) = y'(0) = 0$. -/
theorem eq_zero_of_neg_deriv2_sub_smul_eq_zero {μ : ℂ} {y : IntervalH2Pi}
    (h0 : y.val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0)
    (h1 : y.deriv1 ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0)
    (heq : -y.deriv2 - μ • y.toL2 = 0) : y = 0 := by
  refine eq_zero_of_deriv2_add_smul_eq_zero (μ := μ) h0 h1 ?_
  have hneg : -(y.deriv2 + μ • y.toL2) = 0 := by rw [← heq]; abel
  exact neg_eq_zero.mp hneg

/-- Variation-of-parameters representation: every $y \in W^{2,2}(0,\pi;\mathbb{C})$ solving
$y'' + \mu y = f$ equals $y(0) C_\mu + y'(0) S_\mu + K_\mu f$. -/
theorem eq_inhomKernel_add_comb {μ : ℂ} {y : IntervalH2Pi} {f : PotentialL2}
    (heq : y.deriv2 + μ • y.toL2 = f) :
    y = IntervalH2Pi.traceOrder 0 0 y • cosH2 μ +
      IntervalH2Pi.traceOrder 1 0 y • sincH2 μ + inhomKernel μ f := by
  let w : IntervalH2Pi := y -
    (IntervalH2Pi.traceOrder 0 0 y • cosH2 μ +
      IntervalH2Pi.traceOrder 1 0 y • sincH2 μ + inhomKernel μ f)
  have h0 : w.val ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0 := by
    simp [w, IntervalH2Pi.traceOrder_zero, IntervalH2Pi.evalAt_apply, projIcc_left]
  have h1 : w.deriv1 ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ = 0 := by
    simp [w, IntervalH2Pi.traceOrder_one, projIcc_left]
  have hode : w.deriv2 + μ • w.toL2 = 0 := by
    simp only [w, IntervalH2Pi.deriv2_sub, IntervalH2Pi.deriv2_add, IntervalH2Pi.deriv2_smul,
      map_sub, map_add, map_smul, cosH2_deriv2, sincH2_deriv2, inhomKernel_deriv2]
    rw [← heq]; module
  exact sub_eq_zero.mp (eq_zero_of_deriv2_add_smul_eq_zero h0 h1 hode)

/-! ### 4. Boundary matrix `bvpMatrix` and spectral equivalence -/

/-- Normalized fundamental solution satisfying the left boundary condition $y^{(\alpha)}(0) = 0$
and $y^{(1 - \alpha)}(0) = 1$. -/
noncomputable def baseFundSol (α : Fin 2) (μ : ℂ) : IntervalH2Pi :=
  if α = 0 then sincH2 μ else cosH2 μ

theorem baseFundSol_def (α : Fin 2) (μ : ℂ) :
    baseFundSol α μ = if α = 0 then sincH2 μ else cosH2 μ := by rfl

@[simp, grind =] theorem baseFundSol_zero (μ : ℂ) : baseFundSol 0 μ = sincH2 μ := by rfl
@[simp, grind =] theorem baseFundSol_one (μ : ℂ) : baseFundSol 1 μ = cosH2 μ := by rfl

@[simp] theorem baseFundSol_deriv2_add_smul (α : Fin 2) (μ : ℂ) :
    (baseFundSol α μ).deriv2 + μ • (baseFundSol α μ).toL2 = 0 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    simp [neg_smul]

@[simp] theorem baseFundSol_traceOrder_zero (α : Fin 2) (μ : ℂ) :
    IntervalH2Pi.traceOrder α 0 (baseFundSol α μ) = 0 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> simp

@[simp] theorem baseFundSol_traceOrder_compl (α : Fin 2) (μ : ℂ) :
    IntervalH2Pi.traceOrder (1 - α) 0 (baseFundSol α μ) = 1 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> simp

/-- Variation-of-parameters decomposition for `frozenSLOp q a y - μ • y.toL2 = z` under the
left boundary condition `traceOrder α 0 y = 0`. -/
theorem eq_comb_of_frozenSLOp_sub_eq {q : PotentialL2} {a : ℝ} {α : Fin 2} {μ : ℂ}
    {y : IntervalH2Pi} {z : PotentialL2} (hy0 : IntervalH2Pi.traceOrder α 0 y = 0)
    (heq : frozenSLOp q a y - μ • y.toL2 = z) :
    y = IntervalH2Pi.traceOrder (1 - α) 0 y • baseFundSol α μ +
      IntervalH2Pi.evalAt a y • inhomKernel μ q - inhomKernel μ z := by
  have hode : y.deriv2 + μ • y.toL2 = IntervalH2Pi.evalAt a y • q - z := by
    rw [frozenSLOp_apply] at heq
    rw [← heq]; module
  have hcomb := eq_inhomKernel_add_comb hode
  rw [map_sub, map_smul] at hcomb
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · conv_lhs => rw [hcomb]
    rw [hy0, zero_smul, zero_add, baseFundSol_zero, show (1 - (0 : Fin 2)) = 1 by decide]
    abel
  · conv_lhs => rw [hcomb]
    rw [hy0, zero_smul, add_zero, baseFundSol_one, show (1 - (1 : Fin 2)) = 0 by decide]
    abel

/-- Analytic $2 \times 2$ boundary matrix $M(\mu)$ encoding $y(a) = d$ and $y^{(\beta)}(\pi) = 0$
for $y = c \cdot \mathrm{baseFundSol}\,\alpha\,\mu + d \cdot K_\mu q$. -/
noncomputable def bvpMatrix (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => IntervalH2Pi.evalAt a (baseFundSol α μ)
    | 0, 1 => IntervalH2Pi.evalAt a (inhomKernel μ q) - 1
    | 1, 0 => IntervalH2Pi.traceOrder β Real.pi (baseFundSol α μ)
    | 1, 1 => IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ q)

theorem bvpMatrix_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    bvpMatrix q a α β μ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => IntervalH2Pi.evalAt a (baseFundSol α μ)
        | 0, 1 => IntervalH2Pi.evalAt a (inhomKernel μ q) - 1
        | 1, 0 => IntervalH2Pi.traceOrder β Real.pi (baseFundSol α μ)
        | 1, 1 => IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ q) := by rfl

@[simp] theorem bvpMatrix_zero_zero (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    bvpMatrix q a α β μ 0 0 = IntervalH2Pi.evalAt a (baseFundSol α μ) := by rfl

@[simp] theorem bvpMatrix_zero_one (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    bvpMatrix q a α β μ 0 1 = IntervalH2Pi.evalAt a (inhomKernel μ q) - 1 := by rfl

@[simp] theorem bvpMatrix_one_zero (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    bvpMatrix q a α β μ 1 0 = IntervalH2Pi.traceOrder β Real.pi (baseFundSol α μ) := by rfl

@[simp] theorem bvpMatrix_one_one (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    bvpMatrix q a α β μ 1 1 = IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ q) := by rfl

private lemma det_integral_cancel (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (c₁ c₂ : ℂ) {g₁ g₂ g₃ : ℝ → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hid : ∀ t : ℝ, c₁ * g₁ t - c₂ * g₂ t = g₃ t) :
    c₁ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g₁ t) -
      c₂ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g₂ t) =
      ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * g₃ t := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_potentialL2_mul_continuousOn q h0 ha hg₁.continuousOn).const_mul c₁)
      ((intervalIntegrable_potentialL2_mul_continuousOn q h0 ha hg₂.continuousOn).const_mul c₂)]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    linear_combination ((q : ℝ → ℂ) t) * hid t

/-- Determinant identity `(bvpMatrix q a α β μ).det = (-1 : ℂ) ^ (α : ℕ) * charFun q a α β μ`
for all $a \in [0, \pi]$ and $\alpha, \beta \in \{0, 1\}$. -/
theorem det_bvpMatrix (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2)
    (μ : ℂ) : (bvpMatrix q a α β μ).det = (-1 : ℂ) ^ (α : ℕ) * charFun q a α β μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hsplitS : (∫ t in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ) =
      (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ) +
        ∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2_mul_continuousOn q h0 ha (by fun_prop))
      (intervalIntegrable_potentialL2_mul_continuousOn q ha hpi (by fun_prop))).symm
  have hsplitC : (∫ t in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ) =
      (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ) +
        ∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2_mul_continuousOn q h0 ha (by fun_prop))
      (intervalIntegrable_potentialL2_mul_continuousOn q ha hpi (by fun_prop))).symm
  rw [Matrix.det_fin_two]
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [bvpMatrix_zero_zero, bvpMatrix_one_one, bvpMatrix_zero_one, bvpMatrix_one_zero,
      baseFundSol_zero, sincH2_evalAt μ ha, sincH2_traceOrder μ 0 hpi, ↓reduceIte,
      inhomKernel_evalAt_eq ha, IntervalH2Pi.traceOrder_zero, inhomKernel_evalAt_eq hpi,
      hsplitS, Fin.val_zero, pow_zero, one_mul, charFun_zero_zero]
    have hid := det_integral_cancel q ha (sincSqrt a μ) (sincSqrt Real.pi μ)
      (g₁ := fun t ↦ sincSqrt (Real.pi - t) μ) (g₂ := fun t ↦ sincSqrt (a - t) μ)
      (g₃ := fun t ↦ sincSqrt (Real.pi - a) μ * sincSqrt t μ)
      (by fun_prop) (by fun_prop)
      (fun t ↦ by
        rw [sincSqrt_sub_eq, sincSqrt_sub_eq, sincSqrt_sub_eq]
        ring)
    have hint_pos := intervalIntegral.integral_const_mul (μ := volume) (sincSqrt (Real.pi - a) μ)
      (fun t ↦ (q : ℝ → ℂ) t * sincSqrt t μ) (a := 0) (b := a)
    simp_rw [← mul_assoc, mul_comm (sincSqrt (Real.pi - a) μ), mul_assoc] at hint_pos
    rw [hint_pos] at hid
    linear_combination hid
  · simp only [bvpMatrix_zero_zero, bvpMatrix_one_one, bvpMatrix_zero_one, bvpMatrix_one_zero,
      baseFundSol_zero, sincH2_evalAt μ ha, sincH2_traceOrder μ 1 hpi, one_ne_zero, ↓reduceIte,
      inhomKernel_evalAt_eq ha, inhomKernel_traceOrder_one_eq hpi, hsplitC, Fin.val_zero, pow_zero,
      one_mul, charFun_zero_one]
    have hid := det_integral_cancel q ha (sincSqrt a μ) (cosSqrt Real.pi μ)
      (g₁ := fun t ↦ cosSqrt (Real.pi - t) μ) (g₂ := fun t ↦ sincSqrt (a - t) μ)
      (g₃ := fun t ↦ cosSqrt (Real.pi - a) μ * sincSqrt t μ)
      (by fun_prop) (by fun_prop)
      (fun t ↦ by
        rw [cosSqrt_sub_eq, sincSqrt_sub_eq, cosSqrt_sub_eq]
        ring)
    have hint_pos := intervalIntegral.integral_const_mul (μ := volume) (cosSqrt (Real.pi - a) μ)
      (fun t ↦ (q : ℝ → ℂ) t * sincSqrt t μ) (a := 0) (b := a)
    simp_rw [← mul_assoc, mul_comm (cosSqrt (Real.pi - a) μ), mul_assoc] at hint_pos
    rw [hint_pos] at hid
    linear_combination hid
  · simp only [bvpMatrix_zero_zero, bvpMatrix_one_one, bvpMatrix_zero_one, bvpMatrix_one_zero,
      baseFundSol_one, cosH2_evalAt μ ha, cosH2_traceOrder μ 0 hpi, ↓reduceIte,
      inhomKernel_evalAt_eq ha, IntervalH2Pi.traceOrder_zero, inhomKernel_evalAt_eq hpi,
      hsplitS, Fin.val_one, pow_one, charFun_one_zero]
    have hid := det_integral_cancel q ha (cosSqrt a μ) (cosSqrt Real.pi μ)
      (g₁ := fun t ↦ sincSqrt (Real.pi - t) μ) (g₂ := fun t ↦ sincSqrt (a - t) μ)
      (g₃ := fun t ↦ sincSqrt (Real.pi - a) μ * cosSqrt t μ)
      (by fun_prop) (by fun_prop)
      (fun t ↦ by
        rw [sincSqrt_sub_eq, sincSqrt_sub_eq, sincSqrt_sub_eq]
        ring)
    have hint_pos := intervalIntegral.integral_const_mul (μ := volume) (sincSqrt (Real.pi - a) μ)
      (fun t ↦ (q : ℝ → ℂ) t * cosSqrt t μ) (a := 0) (b := a)
    simp_rw [← mul_assoc, mul_comm (sincSqrt (Real.pi - a) μ), mul_assoc] at hint_pos
    rw [hint_pos] at hid
    linear_combination hid
  · simp only [bvpMatrix_zero_zero, bvpMatrix_one_one, bvpMatrix_zero_one, bvpMatrix_one_zero,
      baseFundSol_one, cosH2_evalAt μ ha, cosH2_traceOrder μ 1 hpi, one_ne_zero, ↓reduceIte,
      inhomKernel_evalAt_eq ha, inhomKernel_traceOrder_one_eq hpi, hsplitC, Fin.val_one, pow_one,
      charFun_one_one]
    have hid := det_integral_cancel q ha (cosSqrt a μ) (-μ * sincSqrt Real.pi μ)
      (g₁ := fun t ↦ cosSqrt (Real.pi - t) μ) (g₂ := fun t ↦ sincSqrt (a - t) μ)
      (g₃ := fun t ↦ cosSqrt (Real.pi - a) μ * cosSqrt t μ)
      (by fun_prop) (by fun_prop)
      (fun t ↦ by
        rw [cosSqrt_sub_eq, sincSqrt_sub_eq, cosSqrt_sub_eq]
        ring)
    have hint_pos := intervalIntegral.integral_const_mul (μ := volume) (cosSqrt (Real.pi - a) μ)
      (fun t ↦ (q : ℝ → ℂ) t * cosSqrt t μ) (a := 0) (b := a)
    simp_rw [← mul_assoc, mul_comm (cosSqrt (Real.pi - a) μ), mul_assoc] at hint_pos
    rw [hint_pos] at hid
    linear_combination hid

private lemma hasDerivAt_cosSqrt_param (t : ℝ) (μ : ℂ) :
    HasDerivAt (cosSqrt t) (-(t : ℂ) / 2 * sincSqrt t μ) μ := by
  have hd := (differentiable_cosSqrt t μ).hasDerivAt
  suffices h : deriv (cosSqrt t) μ = -(t : ℂ) / 2 * sincSqrt t μ from h ▸ hd
  by_cases hμ : μ = 0
  · subst hμ
    have hsq : Tendsto (fun ρ : ℂ ↦ ρ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_pow 2).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun _ hρ ↦ pow_ne_zero 2 hρ⟩
    have hlim1 : Tendsto (fun ρ : ℂ ↦ (ρ ^ 2)⁻¹ * (cosSqrt t (ρ ^ 2) - 1))
        (𝓝[≠] 0) (𝓝 (deriv (cosSqrt t) 0)) := by
      simpa [Function.comp_def, smul_eq_mul] using hd.tendsto_slope_zero.comp hsq
    have hlim2 :
        Tendsto (fun ρ : ℂ ↦ -(t : ℂ) ^ 2 / 2 * PaperLib.Complex.sinc ((t : ℂ) * ρ / 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
      have hc : Continuous (fun ρ : ℂ ↦
          -(t : ℂ) ^ 2 / 2 * PaperLib.Complex.sinc ((t : ℂ) * ρ / 2) ^ 2) :=
        continuous_const.mul ((PaperLib.Complex.continuous_sinc.comp (by fun_prop)).pow 2)
      simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun ρ : ℂ ↦ (ρ ^ 2)⁻¹ * (cosSqrt t (ρ ^ 2) - 1)) =ᶠ[𝓝[≠] 0]
        fun ρ : ℂ ↦ -(t : ℂ) ^ 2 / 2 * PaperLib.Complex.sinc ((t : ℂ) * ρ / 2) ^ 2 :=
      eventually_nhdsWithin_of_forall fun ρ hρ ↦ by
        dsimp only; rw [cosSqrt_sq]
        have hcos : Complex.cos ((t : ℂ) * ρ) - 1 = -2 * Complex.sin ((t : ℂ) * ρ / 2) ^ 2 := by
          have := Complex.cos_two_mul ((t : ℂ) * ρ / 2)
          have hsq1 := Complex.cos_sq_add_sin_sq ((t : ℂ) * ρ / 2)
          rw [show 2 * ((t : ℂ) * ρ / 2) = (t : ℂ) * ρ by ring] at this
          linear_combination this + 2 * hsq1
        by_cases ht : t = 0
        · subst ht; simp
        · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
          rw [hcos, PaperLib.Complex.sinc_of_ne_zero
            (div_ne_zero (mul_ne_zero ht0 hρ) two_ne_zero)]
          field_simp [hρ, ht0]
    rw [tendsto_nhds_unique (hlim1.congr' hev) hlim2]; simp; ring
  · obtain ⟨ρ, rfl⟩ := exists_complex_sqrt μ
    have hρ : ρ ≠ 0 := fun h ↦ hμ (by simp [h])
    have hc1 : HasDerivAt (fun z : ℂ ↦ cosSqrt t (z ^ 2))
        (deriv (cosSqrt t) (ρ ^ 2) * (2 * ρ)) ρ := by
      have hp : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ρ) ρ := by
        rw [show (fun z : ℂ ↦ z ^ 2) = id * id from funext fun z ↦ sq z,
          show (2 * ρ : ℂ) = 1 * id ρ + id ρ * 1 by simp; ring]
        exact (hasDerivAt_id ρ).mul (hasDerivAt_id ρ)
      exact HasDerivAt.comp (h := fun z : ℂ ↦ z ^ 2) ρ hd hp
    have hc2 : HasDerivAt (fun z : ℂ ↦ cosSqrt t (z ^ 2))
        (-Complex.sin ((t : ℂ) * ρ) * (t : ℂ)) ρ := by
      have hfun : (fun z : ℂ ↦ cosSqrt t (z ^ 2)) = fun z : ℂ ↦ Complex.cos ((t : ℂ) * z) :=
        funext fun z ↦ cosSqrt_sq t z
      rw [hfun]
      have hid : HasDerivAt (fun z : ℂ ↦ (t : ℂ) * z) (t : ℂ) ρ := by
        simpa using (hasDerivAt_id ρ).const_mul (t : ℂ)
      exact (Complex.hasDerivAt_cos ((t : ℂ) * ρ)).comp ρ hid
    have hderiv_eq := hc1.unique hc2
    rw [sincSqrt_sq_of_ne_zero hρ]
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hρ)
    calc deriv (cosSqrt t) (ρ ^ 2) * (2 * ρ) = -Complex.sin ((t : ℂ) * ρ) * (t : ℂ) := hderiv_eq
      _ = -(t : ℂ) / 2 * (Complex.sin ((t : ℂ) * ρ) / ρ) * (2 * ρ) := by field_simp [hρ]

private lemma hasDerivAt_sincSqrt_param (t : ℝ) (μ : ℂ) :
    HasDerivAt (sincSqrt t) (∫ s in (0 : ℝ)..t, -(s : ℂ) / 2 * sincSqrt s μ) μ := by
  let F : ℂ → ℝ → ℂ := fun z s ↦ cosSqrt s z
  let F' : ℂ → ℝ → ℂ := fun z s ↦ -(s : ℂ) / 2 * sincSqrt s z
  have hF'_cont : Continuous (fun p : ℝ × ℂ ↦ F' p.2 p.1) :=
    ((Complex.continuous_ofReal.comp continuous_fst).neg.div_const 2).mul
      continuous_uncurry_sincSqrt
  obtain ⟨M, hM⟩ :=
    (isCompact_uIcc (a := (0 : ℝ)) (b := t)).prod (isCompact_closedBall μ 1)
      |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds μ zero_lt_one)
    (Eventually.of_forall fun z ↦ (continuous_cosSqrt_arg z).aestronglyMeasurable)
    ((continuous_cosSqrt_arg μ).intervalIntegrable 0 t)
    ((by fun_prop : Continuous (F' μ)).aestronglyMeasurable)
    (ae_of_all _ fun s hs z hz ↦ hM (s, z) ⟨Ioc_subset_Icc_self hs, hz⟩)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun s _ z _ ↦ hasDerivAt_cosSqrt_param s z)
  have hfun : (fun z ↦ ∫ s in (0 : ℝ)..t, F z s) = sincSqrt t := by
    ext z
    simpa [F, sincSqrt_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_sincSqrt s z) ((continuous_cosSqrt_arg z).intervalIntegrable 0 t)
  rw [hfun] at hdom
  exact hdom.2

private lemma differentiable_integral_kernel (q : PotentialL2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) Real.pi) {K dK : ℝ → ℂ → ℂ}
    (hK_cont : Continuous (fun p : ℝ × ℂ ↦ K p.1 p.2))
    (hK_deriv : ∀ t μ, HasDerivAt (K t) (dK t μ) μ) (hdK_meas : ∀ μ, Continuous (fun t ↦ dK t μ))
    (hdK_bound : ∀ μ₀, ∃ C, ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ μ ∈ Metric.closedBall μ₀ 1,
      ‖dK t μ‖ ≤ C) :
    Differentiable ℂ (fun μ : ℂ ↦ ∫ t in (0 : ℝ)..x, (q : ℝ → ℂ) t * K t μ) := fun μ₀ ↦ by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  obtain ⟨C, hC⟩ := hdK_bound μ₀
  have hq := intervalIntegrable_potentialL2 q h0 hx
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds μ₀ zero_lt_one)
    (Eventually.of_forall fun μ ↦ (intervalIntegrable_iff.mp (hq.mul_continuousOn
      (hK_cont.comp (Continuous.prodMk_left μ)).continuousOn)).aestronglyMeasurable)
    (hq.mul_continuousOn (hK_cont.comp (Continuous.prodMk_left μ₀)).continuousOn)
    (intervalIntegrable_iff.mp
      (hq.mul_continuousOn (hdK_meas μ₀).continuousOn)).aestronglyMeasurable
    (ae_of_all _ fun t ht μ hμ ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hC t (uIcc_subset_Icc h0 hx (Ioc_subset_Icc_self ht)) μ hμ) (norm_nonneg _))
    (hq.norm.const_mul C)
    (ae_of_all _ fun t _ μ _ ↦ (hK_deriv t μ).const_mul ((q : ℝ → ℂ) t))
  exact hd.2.differentiableAt

/-- Every entry of `bvpMatrix q a α β` is an entire function of `μ : ℂ`. -/
theorem differentiable_bvpMatrix (q : PotentialL2) (a : ℝ) (α β : Fin 2) (i j : Fin 2) :
    Differentiable ℂ (fun μ ↦ bvpMatrix q a α β μ i j) := by
  have hcont_dK : Continuous (fun p : ℝ × ℂ ↦ -(p.1 : ℂ) / 2 * sincSqrt p.1 p.2) :=
    ((Complex.continuous_ofReal.comp continuous_fst).neg.div_const 2).mul
      continuous_uncurry_sincSqrt
  have hcos_int : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) Real.pi →
      Differentiable ℂ (fun μ ↦ ∫ t in (0 : ℝ)..x, (q : ℝ → ℂ) t * cosSqrt t μ) :=
      fun hx ↦ differentiable_integral_kernel q hx continuous_uncurry_cosSqrt
        hasDerivAt_cosSqrt_param (fun μ ↦ by fun_prop) fun μ₀ ↦ by
          obtain ⟨M, hM⟩ :=
            (isCompact_Icc.prod (isCompact_closedBall μ₀ 1)).exists_bound_of_continuousOn
              hcont_dK.continuousOn
          exact ⟨M, fun t ht μ hμ ↦ hM (t, μ) ⟨ht, hμ⟩⟩
  have hsin_int : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) Real.pi →
      Differentiable ℂ (fun μ ↦ ∫ t in (0 : ℝ)..x, (q : ℝ → ℂ) t * sincSqrt t μ) :=
    fun hx ↦ differentiable_integral_kernel q hx continuous_uncurry_sincSqrt
      hasDerivAt_sincSqrt_param
      (fun μ ↦ intervalIntegral.continuous_primitive
        (fun u v ↦ (by fun_prop : Continuous fun s : ℝ ↦
          -(s : ℂ) / 2 * sincSqrt s μ).intervalIntegrable u v) 0)
      fun μ₀ ↦ by
        obtain ⟨M, hM⟩ :=
          (isCompact_Icc.prod (isCompact_closedBall μ₀ 1)).exists_bound_of_continuousOn
            hcont_dK.continuousOn
        refine ⟨M * Real.pi, fun t ht μ hμ ↦ ?_⟩
        calc ‖∫ s in (0 : ℝ)..t, -(s : ℂ) / 2 * sincSqrt s μ‖
            ≤ M * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
              hM (s, μ) ⟨uIcc_subset_Icc (left_mem_Icc.mpr Real.pi_pos.le) ht
                (Ioc_subset_Icc_self hs), hμ⟩
          _ ≤ M * Real.pi := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 ((norm_nonneg _).trans (hM (0, μ₀)
                ⟨left_mem_Icc.mpr Real.pi_pos.le, Metric.mem_closedBall_self zero_le_one⟩))
  let a' := (projIcc 0 Real.pi Real.pi_pos.le a).1
  have ha' : a' ∈ Icc (0 : ℝ) Real.pi := (projIcc 0 Real.pi Real.pi_pos.le a).2
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
    · simpa [bvpMatrix_zero_zero, baseFundSol_zero, sincH2_evalAt _ ha'] using
        differentiable_sincSqrt a'
    · simpa [bvpMatrix_zero_zero, baseFundSol_one, cosH2_evalAt _ ha'] using
        differentiable_cosSqrt a'
  · simp only [bvpMatrix_zero_one, IntervalH2Pi.evalAt_apply, inhomKernel_val_apply]
    exact (((differentiable_sincSqrt a').mul (hcos_int ha')).sub
      ((differentiable_cosSqrt a').mul (hsin_int ha'))).sub (differentiable_const 1)
  · rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
    · simpa [bvpMatrix_one_zero, sincH2_traceOrder _ 0 hpi] using differentiable_sincSqrt Real.pi
    · simpa [bvpMatrix_one_zero, sincH2_traceOrder _ 1 hpi] using differentiable_cosSqrt Real.pi
    · simpa [bvpMatrix_one_zero, cosH2_traceOrder _ 0 hpi] using differentiable_cosSqrt Real.pi
    · simp only [bvpMatrix_one_zero, baseFundSol_one, cosH2_traceOrder _ 1 hpi, one_ne_zero,
        ↓reduceIte]
      fun_prop
  · rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
    · simp only [bvpMatrix_one_one, IntervalH2Pi.traceOrder_zero, IntervalH2Pi.evalAt_apply,
        projIcc_of_mem Real.pi_pos.le hpi, inhomKernel_val_apply]
      exact ((differentiable_sincSqrt Real.pi).mul (hcos_int hpi)).sub
        ((differentiable_cosSqrt Real.pi).mul (hsin_int hpi))
    · simp only [bvpMatrix_one_one, IntervalH2Pi.traceOrder_one,
        projIcc_of_mem Real.pi_pos.le hpi, inhomKernel_deriv1_apply]
      exact ((differentiable_cosSqrt Real.pi).mul (hcos_int hpi)).add
        ((differentiable_id.mul (differentiable_sincSqrt Real.pi)).mul (hsin_int hpi))

/-- Linear isomorphism between the eigenspace `rootSubspaceStep q a α β μ 1` of
$\mathcal{B}_{a,\alpha,\beta}(q)$ and $\ker M(\mu)$. -/
noncomputable def bvp_solve_iff_matrix (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    rootSubspaceStep q a α β μ 1 ≃ₗ[ℂ] LinearMap.ker (bvpMatrix q a α β μ).mulVecLin where
  toFun y :=
    ⟨![IntervalH2Pi.traceOrder (1 - α) 0 y.1.1, IntervalH2Pi.evalAt a y.1.1], by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hyDom := mem_bvpDomain_iff.mp y.1.2
      have hcomb := eq_comb_of_frozenSLOp_sub_eq hyDom.1
        (sub_eq_zero.mpr (mem_rootSubspaceStep_one_iff.mp y.2))
      simp only [map_zero, sub_zero] at hcomb
      ext i; fin_cases i
      · have hev := congrArg (IntervalH2Pi.evalAt a) hcomb
        simp only [map_add, map_smul, smul_eq_mul] at hev
        simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          bvpMatrix_zero_zero, bvpMatrix_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply]
        linear_combination -hev
      · have hpi := congrArg (IntervalH2Pi.traceOrder β Real.pi) hcomb
        simp only [hyDom.2, map_add, map_smul, smul_eq_mul] at hpi
        simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          bvpMatrix_one_zero, bvpMatrix_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply]
        linear_combination -hpi⟩
  map_add' y₁ y₂ := by
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  map_smul' c y := by
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  invFun v :=
    ⟨⟨v.1 0 • baseFundSol α μ + v.1 1 • inhomKernel μ q, by
      have hv := LinearMap.mem_ker.mp v.2
      rw [Matrix.mulVecLin_apply] at hv
      have hv1 := congrFun hv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, bvpMatrix_one_zero,
        bvpMatrix_one_one, Pi.zero_apply] at hv1
      rw [mem_bvpDomain_iff]
      refine ⟨by simp, ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination hv1⟩, by
      rw [mem_rootSubspaceStep_one_iff]
      have hv := LinearMap.mem_ker.mp v.2
      rw [Matrix.mulVecLin_apply] at hv
      have hv0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, bvpMatrix_zero_zero,
        bvpMatrix_zero_one, Pi.zero_apply] at hv0
      have heva : IntervalH2Pi.evalAt a (v.1 0 • baseFundSol α μ + v.1 1 • inhomKernel μ q) =
          v.1 1 := by
        simp only [map_add, map_smul, smul_eq_mul]; linear_combination hv0
      rw [frozenSLOp_apply, heva]
      simp only [IntervalH2Pi.deriv2_add, IntervalH2Pi.deriv2_smul, map_add, map_smul,
        inhomKernel_deriv2]
      have hb : (baseFundSol α μ).deriv2 = -μ • (baseFundSol α μ).toL2 := by
        have h := baseFundSol_deriv2_add_smul α μ
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
      rw [hb]; module⟩
  left_inv y := by
    ext1; ext1
    have hyDom := mem_bvpDomain_iff.mp y.1.2
    have hcomb := eq_comb_of_frozenSLOp_sub_eq hyDom.1
      (sub_eq_zero.mpr (mem_rootSubspaceStep_one_iff.mp y.2))
    simp only [map_zero, sub_zero] at hcomb
    exact hcomb.symm
  right_inv v := by
    ext i; fin_cases i
    · simp
    · have hv := LinearMap.mem_ker.mp v.2
      rw [Matrix.mulVecLin_apply] at hv
      have hv0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, bvpMatrix_zero_zero,
        bvpMatrix_zero_one, Pi.zero_apply] at hv0
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add,
        map_smul, smul_eq_mul]
      linear_combination hv0

/-- A complex number $\mu$ is an eigenvalue of $\mathcal{B}_{a,\alpha,\beta}(q)$ if and only if
`charFun q a α β μ = 0`. -/
theorem isEigenvalue_iff_charFun_eq_zero (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) (μ : ℂ) : IsEigenvalue q a α β μ ↔ charFun q a α β μ = 0 := by
  have heq1 : IsEigenvalue q a α β μ ↔ ∃ y : rootSubspaceStep q a α β μ 1, y ≠ 0 := by
    rw [isEigenvalue_iff]
    refine ⟨fun ⟨y, hyDom, hy0, hEq⟩ ↦ ⟨⟨⟨y, hyDom⟩, mem_rootSubspaceStep_one_iff.mpr hEq⟩,
        fun h ↦ hy0 (congrArg (fun z : rootSubspaceStep q a α β μ 1 ↦ z.1.1) h)⟩,
      fun ⟨y, hy0⟩ ↦ ⟨y.1.1, y.1.2, fun h ↦ hy0 (Subtype.ext (Subtype.ext h)),
        mem_rootSubspaceStep_one_iff.mp y.2⟩⟩
  let e := bvp_solve_iff_matrix q a α β μ
  have heq2 : (∃ y : rootSubspaceStep q a α β μ 1, y ≠ 0) ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (bvpMatrix q a α β μ).mulVec v = 0 := by
    refine ⟨fun ⟨y, hy0⟩ ↦ ⟨(e y).1, fun h ↦ ?_, ?_⟩,
      fun ⟨v, hv0, hvker⟩ ↦ ?_⟩
    · have hez : e y = 0 := Subtype.ext h
      exact hy0 (e.injective (hez.trans (map_zero e).symm))
    · have hk := LinearMap.mem_ker.mp (e y).2
      rwa [Matrix.mulVecLin_apply] at hk
    · let vSub : LinearMap.ker (bvpMatrix q a α β μ).mulVecLin :=
        ⟨v, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hvker⟩
      refine ⟨e.symm vSub, fun h ↦ hv0 ?_⟩
      have hvz : vSub = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
      exact congrArg Subtype.val hvz
  rw [heq1, heq2, Matrix.exists_mulVec_eq_zero_iff, det_bvpMatrix q ha α β μ, mul_eq_zero]
  simp

/-! ### 5. Asymptotic ratio along $-\tau^2$ and non-vanishing of `charFun` -/

private lemma cosSqrt_neg_sq (c τ : ℝ) :
    cosSqrt c (-((τ : ℂ) ^ 2)) = (Real.cosh (c * τ) : ℂ) := by
  have hsq : -((τ : ℂ) ^ 2) = ((τ : ℂ) * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [hsq, cosSqrt_sq, ← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]

private lemma sincSqrt_neg_sq {τ : ℝ} (hτ : τ ≠ 0) (c : ℝ) :
    sincSqrt c (-((τ : ℂ) ^ 2)) = ((Real.sinh (c * τ) : ℂ) / (τ : ℂ)) := by
  have hsq : -((τ : ℂ) ^ 2) = ((τ : ℂ) * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have hne : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) Complex.I_ne_zero
  rw [hsq, sincSqrt_sq_of_ne_zero hne, ← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul,
    ← Complex.ofReal_sinh]
  field_simp [Complex.I_ne_zero]

private lemma norm_cosh_le_exp {u : ℝ} (hu : 0 ≤ u) : ‖(Real.cosh u : ℂ)‖ ≤ Real.exp u := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le, Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]

private lemma norm_sinh_le_exp {u : ℝ} (hu : 0 ≤ u) : ‖(Real.sinh u : ℂ)‖ ≤ Real.exp u := by
  rw [Complex.norm_real, Real.sinh_eq]
  have h1 : 0 ≤ Real.exp (-u) := (Real.exp_pos (-u)).le
  have h2 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (by linarith)]; linarith [Real.exp_pos u]

private lemma exp_div_four_le_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) he1
  have he2 : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have heu : (2 : ℝ) ≤ Real.exp u := he1.trans (Real.exp_le_exp.mpr hu)
  linarith

private lemma exp_div_four_le_cosh {u : ℝ} (_ : 0 ≤ u) : Real.exp u / 4 ≤ Real.cosh u := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-u), Real.exp_pos u]

private lemma norm_integral_potentialL2_mul_le (q : PotentialL2) {u v : ℝ} (hu0 : 0 ≤ u)
    (huv : u ≤ v) (hvπ : v ≤ Real.pi) {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ t ∈ Icc u v, ‖g t‖ ≤ B) :
    ‖∫ t in u..v, (q : ℝ → ℂ) t * g t‖ ≤ B * ∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖ := by
  have huIcc : u ∈ Icc (0 : ℝ) Real.pi := ⟨hu0, huv.trans hvπ⟩
  have hvIcc : v ∈ Icc (0 : ℝ) Real.pi := ⟨hu0.trans huv, hvπ⟩
  have hq_pi := (intervalIntegrable_potentialL2 q (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le)).norm
  have hqg := (intervalIntegrable_potentialL2_mul_continuousOn q huIcc hvIcc hg.continuousOn).norm
  have hq_uv := (intervalIntegrable_potentialL2 q huIcc hvIcc).norm
  have hB0 : 0 ≤ B := (norm_nonneg (g u)).trans (hB u (left_mem_Icc.mpr huv))
  calc ‖∫ t in u..v, (q : ℝ → ℂ) t * g t‖
      ≤ ∫ t in u..v, ‖(q : ℝ → ℂ) t * g t‖ := intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ t in u..v, B * ‖(q : ℝ → ℂ) t‖ := by
        refine intervalIntegral.integral_mono_on huv hqg (hq_uv.const_mul B) fun t ht ↦ ?_
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
    _ = B * ∫ t in u..v, ‖(q : ℝ → ℂ) t‖ := intervalIntegral.integral_const_mul B _
    _ ≤ B * ∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hu0 huv hvπ
          (ae_of_all _ fun _ ↦ norm_nonneg _) hq_pi) hB0

/-- Asymptotic normalization along the negative real axis:
`charFun q a α β (-τ^2) / unperturbedCharFun α β (-τ^2) → 1` as `τ → +∞`. -/
theorem tendsto_charFun_div_unperturbed_neg_sq (q : PotentialL2)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    Tendsto (fun τ : ℝ ↦
      charFun q a α β (-((τ : ℂ) ^ 2)) / unperturbedCharFun α β (-((τ : ℂ) ^ 2)))
      atTop (𝓝 1) := by
  let I₀ : ℝ := ∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖
  have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun τ : ℝ ↦ 8 * I₀ / τ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 8 * I₀)).div_atTop tendsto_id)
  refine eventually_atTop.mpr ⟨1, fun τ hτ ↦ ?_⟩
  have hτ_pos : (0 : ℝ) < τ := by linarith
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  have hτ_norm : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
  have hπτ : 1 ≤ Real.pi * τ := by nlinarith [Real.two_le_pi]
  have hsinh_lb := exp_div_four_le_sinh hπτ
  have hcosh_lb := exp_div_four_le_cosh (by linarith : 0 ≤ Real.pi * τ)
  have hsinh_pos : 0 < Real.sinh (Real.pi * τ) := lt_of_lt_of_le (by positivity) hsinh_lb
  have hcosh_pos : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  have hexp_eq : Real.exp ((Real.pi - a) * τ) * Real.exp (a * τ) = Real.exp (Real.pi * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc_0a : ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t (-((τ : ℂ) ^ 2))‖ ≤
      Real.exp (a * τ) * I₀ :=
    norm_integral_potentialL2_mul_le q le_rfl ha.1 ha.2 (continuous_cosSqrt_arg _) fun t ht ↦ by
      rw [cosSqrt_neg_sq]
      exact (norm_cosh_le_exp (mul_nonneg ht.1 hτ_pos.le)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hτ_pos.le))
  have hs_0a : ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t (-((τ : ℂ) ^ 2))‖ ≤
      (Real.exp (a * τ) / τ) * I₀ :=
    norm_integral_potentialL2_mul_le q le_rfl ha.1 ha.2 (continuous_sincSqrt_arg _) fun t ht ↦ by
      rw [sincSqrt_neg_sq hτ_ne, norm_div, hτ_norm]
      exact div_le_div_of_nonneg_right ((norm_sinh_le_exp (mul_nonneg ht.1 hτ_pos.le)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hτ_pos.le))) hτ_pos.le
  have hc_api : ‖∫ t in a..Real.pi,
      (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ ≤
      Real.exp ((Real.pi - a) * τ) * I₀ :=
    norm_integral_potentialL2_mul_le q ha.1 ha.2 le_rfl (by fun_prop) fun t ht ↦ by
      rw [cosSqrt_neg_sq]
      exact (norm_cosh_le_exp (mul_nonneg (sub_nonneg.mpr ht.2) hτ_pos.le)).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 Real.pi) hτ_pos.le))
  have hs_api : ‖∫ t in a..Real.pi,
      (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ ≤
      (Real.exp ((Real.pi - a) * τ) / τ) * I₀ :=
    norm_integral_potentialL2_mul_le q ha.1 ha.2 le_rfl (by fun_prop) fun t ht ↦ by
      rw [sincSqrt_neg_sq hτ_ne, norm_div, hτ_norm]
      exact div_le_div_of_nonneg_right ((norm_sinh_le_exp (mul_nonneg (sub_nonneg.mpr ht.2)
        hτ_pos.le)).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 Real.pi) hτ_pos.le))) hτ_pos.le
  have hS_a : ‖sincSqrt a (-((τ : ℂ) ^ 2))‖ ≤ Real.exp (a * τ) / τ := by
    rw [sincSqrt_neg_sq hτ_ne, norm_div, hτ_norm]
    exact div_le_div_of_nonneg_right (norm_sinh_le_exp (mul_nonneg ha.1 hτ_pos.le)) hτ_pos.le
  have hS_pa : ‖sincSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ ≤ Real.exp ((Real.pi - a) * τ) / τ := by
    rw [sincSqrt_neg_sq hτ_ne, norm_div, hτ_norm]
    exact div_le_div_of_nonneg_right
      (norm_sinh_le_exp (mul_nonneg (sub_nonneg.mpr ha.2) hτ_pos.le)) hτ_pos.le
  have hC_a : ‖cosSqrt a (-((τ : ℂ) ^ 2))‖ ≤ Real.exp (a * τ) := by
    rw [cosSqrt_neg_sq]; exact norm_cosh_le_exp (mul_nonneg ha.1 hτ_pos.le)
  have hC_pa : ‖cosSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ ≤ Real.exp ((Real.pi - a) * τ) := by
    rw [cosSqrt_neg_sq]; exact norm_cosh_le_exp (mul_nonneg (sub_nonneg.mpr ha.2) hτ_pos.le)
  have hden_sinh : Real.exp (Real.pi * τ) / (4 * τ) ≤
      ‖sincSqrt Real.pi (-((τ : ℂ) ^ 2))‖ := by
    rw [sincSqrt_neg_sq hτ_ne, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hsinh_pos.le, Real.norm_of_nonneg hτ_pos.le]
    calc Real.exp (Real.pi * τ) / (4 * τ)
        = (Real.exp (Real.pi * τ) / 4) / τ := by ring
      _ ≤ Real.sinh (Real.pi * τ) / τ := div_le_div_of_nonneg_right hsinh_lb hτ_pos.le
  have hden_cosh : Real.exp (Real.pi * τ) / 4 ≤ ‖cosSqrt Real.pi (-((τ : ℂ) ^ 2))‖ := by
    rw [cosSqrt_neg_sq, Complex.norm_real, Real.norm_of_nonneg hcosh_pos.le]; exact hcosh_lb
  have hexp_pos : 0 < Real.exp (Real.pi * τ) := Real.exp_pos _
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [charFun_zero_zero, unperturbedCharFun_zero_zero]
    have hden_ne : sincSqrt Real.pi (-((τ : ℂ) ^ 2)) ≠ 0 := by
      rw [sincSqrt_neg_sq hτ_ne]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hsinh_pos.ne')
        (Complex.ofReal_ne_zero.mpr hτ_ne)
    rw [add_assoc, add_div, div_self hden_ne, add_sub_cancel_left, norm_div]
    have hnum : ‖sincSqrt (Real.pi - a) (-((τ : ℂ) ^ 2)) *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t (-((τ : ℂ) ^ 2))) +
        sincSqrt a (-((τ : ℂ) ^ 2)) *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) (-((τ : ℂ) ^ 2)))‖ ≤
        2 * Real.exp (Real.pi * τ) * I₀ / τ ^ 2 := by
      have ht1 := mul_le_mul hS_pa hs_0a (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hS_a hs_api (norm_nonneg _) (by positivity)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ = ‖sincSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t (-((τ : ℂ) ^ 2))‖ +
            ‖sincSqrt a (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (Real.exp ((Real.pi - a) * τ) / τ) * ((Real.exp (a * τ) / τ) * I₀) +
            (Real.exp (a * τ) / τ) * ((Real.exp ((Real.pi - a) * τ) / τ) * I₀) :=
              add_le_add ht1 ht2
        _ = 2 * (Real.exp ((Real.pi - a) * τ) * Real.exp (a * τ)) * I₀ / τ ^ 2 := by
              field_simp [hτ_ne]; ring
        _ = 2 * Real.exp (Real.pi * τ) * I₀ / τ ^ 2 := by rw [hexp_eq]
    calc _ ≤ (2 * Real.exp (Real.pi * τ) * I₀ / τ ^ 2) / (Real.exp (Real.pi * τ) / (4 * τ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_sinh
      _ = 8 * I₀ / τ := by field_simp [hτ_ne, hexp_pos.ne']; ring
  · simp only [charFun_zero_one, unperturbedCharFun_zero_one]
    have hden_ne : cosSqrt Real.pi (-((τ : ℂ) ^ 2)) ≠ 0 := by
      rw [cosSqrt_neg_sq]; exact Complex.ofReal_ne_zero.mpr hcosh_pos.ne'
    rw [add_assoc, add_div, div_self hden_ne, add_sub_cancel_left, norm_div]
    have hnum : ‖cosSqrt (Real.pi - a) (-((τ : ℂ) ^ 2)) *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t (-((τ : ℂ) ^ 2))) +
        sincSqrt a (-((τ : ℂ) ^ 2)) *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) (-((τ : ℂ) ^ 2)))‖ ≤
        2 * Real.exp (Real.pi * τ) * I₀ / τ := by
      have ht1 := mul_le_mul hC_pa hs_0a (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hS_a hc_api (norm_nonneg _) (by positivity)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ = ‖cosSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t (-((τ : ℂ) ^ 2))‖ +
            ‖sincSqrt a (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ Real.exp ((Real.pi - a) * τ) * ((Real.exp (a * τ) / τ) * I₀) +
            (Real.exp (a * τ) / τ) * (Real.exp ((Real.pi - a) * τ) * I₀) :=
              add_le_add ht1 ht2
        _ = 2 * (Real.exp ((Real.pi - a) * τ) * Real.exp (a * τ)) * I₀ / τ := by
              field_simp [hτ_ne]; ring
        _ = 2 * Real.exp (Real.pi * τ) * I₀ / τ := by rw [hexp_eq]
    calc _ ≤ (2 * Real.exp (Real.pi * τ) * I₀ / τ) / (Real.exp (Real.pi * τ) / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_cosh
      _ = 8 * I₀ / τ := by field_simp [hτ_ne, hexp_pos.ne']; ring
  · simp only [charFun_one_zero, unperturbedCharFun_one_zero]
    have hden_ne : -cosSqrt Real.pi (-((τ : ℂ) ^ 2)) ≠ 0 := by
      rw [neg_ne_zero, cosSqrt_neg_sq]; exact Complex.ofReal_ne_zero.mpr hcosh_pos.ne'
    rw [sub_div, div_self hden_ne, sub_sub_cancel_left, norm_neg, norm_div, norm_neg]
    have hnum : ‖sincSqrt (Real.pi - a) (-((τ : ℂ) ^ 2)) *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t (-((τ : ℂ) ^ 2))) +
        cosSqrt a (-((τ : ℂ) ^ 2)) *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) (-((τ : ℂ) ^ 2)))‖ ≤
        2 * Real.exp (Real.pi * τ) * I₀ / τ := by
      have ht1 := mul_le_mul hS_pa hc_0a (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hC_a hs_api (norm_nonneg _) (by positivity)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ = ‖sincSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t (-((τ : ℂ) ^ 2))‖ +
            ‖cosSqrt a (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (Real.exp ((Real.pi - a) * τ) / τ) * (Real.exp (a * τ) * I₀) +
            Real.exp (a * τ) * ((Real.exp ((Real.pi - a) * τ) / τ) * I₀) :=
              add_le_add ht1 ht2
        _ = 2 * (Real.exp ((Real.pi - a) * τ) * Real.exp (a * τ)) * I₀ / τ := by
              field_simp [hτ_ne]; ring
        _ = 2 * Real.exp (Real.pi * τ) * I₀ / τ := by rw [hexp_eq]
    calc _ ≤ (2 * Real.exp (Real.pi * τ) * I₀ / τ) / (Real.exp (Real.pi * τ) / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_cosh
      _ = 8 * I₀ / τ := by field_simp [hτ_ne, hexp_pos.ne']; ring
  · simp only [charFun_one_one, unperturbedCharFun_one_one]
    have hden_ne : (-((τ : ℂ) ^ 2)) * sincSqrt Real.pi (-((τ : ℂ) ^ 2)) ≠ 0 := by
      rw [sincSqrt_neg_sq hτ_ne]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hτ_ne)))
        (div_ne_zero (Complex.ofReal_ne_zero.mpr hsinh_pos.ne')
          (Complex.ofReal_ne_zero.mpr hτ_ne))
    rw [sub_div, div_self hden_ne, sub_sub_cancel_left, norm_neg, norm_div]
    have hden11 : τ * Real.exp (Real.pi * τ) / 4 ≤
        ‖(-((τ : ℂ) ^ 2)) * sincSqrt Real.pi (-((τ : ℂ) ^ 2))‖ := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
      calc τ * Real.exp (Real.pi * τ) / 4
          = τ ^ 2 * (Real.exp (Real.pi * τ) / (4 * τ)) := by field_simp [hτ_ne]
        _ ≤ τ ^ 2 * ‖sincSqrt Real.pi (-((τ : ℂ) ^ 2))‖ :=
            mul_le_mul_of_nonneg_left hden_sinh (by positivity)
    have hnum : ‖cosSqrt (Real.pi - a) (-((τ : ℂ) ^ 2)) *
          (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t (-((τ : ℂ) ^ 2))) +
        cosSqrt a (-((τ : ℂ) ^ 2)) *
          (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) (-((τ : ℂ) ^ 2)))‖ ≤
        2 * Real.exp (Real.pi * τ) * I₀ := by
      have ht1 := mul_le_mul hC_pa hc_0a (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hC_a hc_api (norm_nonneg _) (by positivity)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ = ‖cosSqrt (Real.pi - a) (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t (-((τ : ℂ) ^ 2))‖ +
            ‖cosSqrt a (-((τ : ℂ) ^ 2))‖ *
              ‖∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) (-((τ : ℂ) ^ 2))‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ Real.exp ((Real.pi - a) * τ) * (Real.exp (a * τ) * I₀) +
            Real.exp (a * τ) * (Real.exp ((Real.pi - a) * τ) * I₀) :=
              add_le_add ht1 ht2
        _ = 2 * (Real.exp ((Real.pi - a) * τ) * Real.exp (a * τ)) * I₀ := by ring
        _ = 2 * Real.exp (Real.pi * τ) * I₀ := by rw [hexp_eq]
    calc _ ≤ (2 * Real.exp (Real.pi * τ) * I₀) / (τ * Real.exp (Real.pi * τ) / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden11
      _ = 8 * I₀ / τ := by field_simp [hτ_ne, hexp_pos.ne']; ring

/-- For every potential `q : PotentialL2`, frozen point `a ∈ [0, π]`, and boundary orders
`α, β : Fin 2`, the characteristic function `charFun q a α β` is not identically zero. -/
theorem charFun_ne_zero (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) : charFun q a α β ≠ 0 := by
  have ht := tendsto_charFun_div_unperturbed_neg_sq q ha α β
  obtain ⟨τ, hτ⟩ := (ht.eventually (eventually_ne_nhds one_ne_zero)).exists
  intro hzero
  rw [hzero] at hτ
  simp at hτ

end Papers.arxiv_2304_02090
end
