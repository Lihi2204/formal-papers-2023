module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.GoncharovIntegral
public import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weight-$4$ Auxiliary Functions $E_4$, $H_4$, and Charlton's Multiple Polylogarithm Expansion

This module formalizes the weight-$4$ auxiliary functions $E_4(y)$ and $H_4(y)$, their
differential equations, integrability, small-$y$ asymptotics, and Steven Charlton's multiple
polylogarithm expansion of $H_4(y)$ from David Broadhurst and Stephan Ohlmeyer,
*Dickman multiple polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):

* the classical polylogarithmic function $E_4(y)$ (`weightFourE4`, Eq. ), its
  derivative $2y E_4'(y) = \log^3(y) / (1 + y)$ on $(0, 1)$, and its small-$y$ asymptotic
  $E_4(y) - (\frac{19}{16}\zeta_4 + \frac{1}{8}\log^4 y) \to 0$ as $y \to 0^+$;
* the weight-$4$ integral $H_4(y)$ (`weightFourH4`, Eq. ), its agreement with the
  $\mathrm{Li}_1(-2x)$ integral representation on $[0, 1/2]$, Bochner integrability on $[0, 1/2]$,
  continuity on $[0, 1/2]$, differentiation on $(0, 1/2)$, the weight-$3$ differential identity
  Eq. , and the asymptotic bound $H_4(y) = O(y(1 + |\log y|^2))$ as $y \to 0^+$;
* Steven Charlton's multiple polylogarithm coefficient functions $C_2(y)$, $C_3(y)$, and the
  repaired $C_4(y)$ (`charltonC2`, `charltonC3`, `charltonC4`, Eqs. --),
  their three-step derivative cascade, the weight-$3$ product identity for
  $(-\log(1 + 2y))\,\mathrm{Li}_2(y)$, and the exact expansion
  $H_4(y) = \frac{1}{2}C_2(y)\log^2 y + C_3(y)\log y + C_4(y)$ on $(0, 1/2)$ (Eq. );
* an explicit counterexample (`errata_C4_counterexample`, `errata_C4_counterexample_one_fourth`)
  showing that the printed seventh term $+\mathrm{Li}_{3,1}(y, 2)$ in Eq.  fails on
  every $y \in (0, 1/2)$ and is repaired by replacing it with $+\mathrm{Li}_{3,1}(y, -2)$.

## Main declarations

- `Papers.arxiv_2305_00563.weightFourE4`, `Papers.arxiv_2305_00563.weightFourH4Integrand`,
  `Papers.arxiv_2305_00563.weightFourH4`,
  `Papers.arxiv_2305_00563.weightFourH4Integrand_eq_polylog`,
  `Papers.arxiv_2305_00563.weightFourH4_eq_integral_polylog`: definitions of $E_4(y)$ and
  $H_4(y)$ and equivalence with the $\mathrm{Li}_1(-2x)$ integrand
- `Papers.arxiv_2305_00563.hasDerivAt_weightFourE4`,
  `Papers.arxiv_2305_00563.mul_deriv_weightFourE4`,
  `Papers.arxiv_2305_00563.intervalIntegrable_weightFourH4Integrand`,
  `Papers.arxiv_2305_00563.continuousOn_weightFourH4`,
  `Papers.arxiv_2305_00563.hasDerivAt_weightFourH4`,
  `Papers.arxiv_2305_00563.eq_w3_identity`,
  `Papers.arxiv_2305_00563.isBigO_weightFourH4`,
  `Papers.arxiv_2305_00563.weightFourH4_isBigO_mul_log_sq`,
  `Papers.arxiv_2305_00563.tendsto_weightFourH4_nhdsGT_zero`,
  `Papers.arxiv_2305_00563.tendsto_weightFourE4_sub_log_pow`: derivatives, integrability,
  Eq. , and small-$y$ asymptotics
- `Papers.arxiv_2305_00563.charltonC2`, `Papers.arxiv_2305_00563.charltonC3`,
  `Papers.arxiv_2305_00563.charltonC4`, `Papers.arxiv_2305_00563.charltonC4Source`,
  `Papers.arxiv_2305_00563.hasDerivAt_charltonC2`,
  `Papers.arxiv_2305_00563.hasDerivAt_charltonC3`,
  `Papers.arxiv_2305_00563.mvPolylog_weight3_sum_eq_mul`,
  `Papers.arxiv_2305_00563.hasDerivAt_charltonC4`,
  `Papers.arxiv_2305_00563.weightFourH4_eq_charlton`: Charlton's multiple polylogarithm
  expansion of $H_4(y)$ on $(0, 1/2)$
- `Papers.arxiv_2305_00563.errata_C4_counterexample`,
  `Papers.arxiv_2305_00563.errata_C4_counterexample_one_fourth`: counterexamples to the printed
  seventh term of Eq.

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Eq.  (lines 226--231): `weightFourE4`, `hasDerivAt_weightFourE4`,
  `tendsto_weightFourE4_sub_log_pow`
- Eq.  and line 237 (lines 233--237): `weightFourH4Integrand`, `weightFourH4`,
  `weightFourH4Integrand_eq_polylog`, `weightFourH4_eq_integral_polylog`,
  `intervalIntegrable_weightFourH4Integrand`, `continuousOn_weightFourH4`,
  `hasDerivAt_weightFourH4`, `isBigO_weightFourH4`, `weightFourH4_isBigO_mul_log_sq`,
  `tendsto_weightFourH4_nhdsGT_zero`
- Eq.  (lines 447--450): `mul_deriv_weightFourE4`, `eq_w3_identity`
- Eqs. -- (lines 254--270): `charltonC2`, `charltonC3`, `charltonC4`,
  `charltonC4Source`, `hasDerivAt_charltonC2`, `hasDerivAt_charltonC3`,
  `mvPolylog_weight3_sum_eq_mul`, `hasDerivAt_charltonC4`, `weightFourH4_eq_charlton`,
  `errata_C4_counterexample`, `errata_C4_counterexample_one_fourth`

## Formalization Notes

In `whf19.tex` (`arXiv:2305.00563`, Eq. , line 266),
the seventh term of $C_4(y)$ is printed as $+\mathrm{Li}_{3,1}(y, 2)$, whereas the expansion
Eq.  requires $+\mathrm{Li}_{3,1}(y, -2)$. Both the repaired expansion
(`weightFourH4_eq_charlton`) and the strict inequality disproving the printed sign on $(0, 1/2)$
(`errata_C4_counterexample`, `errata_C4_counterexample_one_fourth`) are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter MeasureTheory MultipleZeta Set
open scoped Topology

/-! ### Private Analytic Helpers -/

section Helpers

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
  rw [(hderiv c hc).deriv] at hslope
  have hzero : f b - f a = 0 :=
    (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  linarith

private lemma abs_polylog_le_two_mul_abs {k : ℕ} {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |polylog k x| ≤ 2 * |x| := by
  have hx1 : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx1).comp_injective (add_left_injective 1)
  have hle : ‖polylog k x‖ ≤ ∑' n : ℕ, |x| ^ (n + 1) := by
    rw [polylog_def]
    refine (norm_tsum_le_tsum_norm (summable_polylog k hx1).norm).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_polylog k hx1).norm hgeom
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ k :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ k)]
    exact div_le_self (pow_nonneg (abs_nonneg x) _) hn1
  have hsum_geom : ∑' n : ℕ, |x| ^ (n + 1) = |x| / (1 - |x|) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg x) hx1, div_eq_mul_inv]
  rw [Real.norm_eq_abs, hsum_geom] at hle
  calc |polylog k x| ≤ |x| / (1 - |x|) := hle
    _ ≤ |x| / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg x) (by norm_num) (by linarith)
    _ = 2 * |x| := by ring

private lemma tendsto_mul_log_pow_nhdsGT_zero (m : ℕ) :
    Tendsto (fun y : ℝ ↦ y * Real.log y ^ m) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp : Tendsto (fun y : ℝ ↦ (-1 : ℝ) ^ m * ((-Real.log y) ^ m * Real.exp (-(-Real.log y))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hneg).const_mul
      ((-1 : ℝ) ^ m)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_pos : 0 < y := hy
  rw [neg_neg, Real.exp_log hy_pos, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, mul_comm]

private lemma tendsto_mul_abs_log_pow_nhdsGT_zero (m : ℕ) :
    Tendsto (fun y : ℝ ↦ y * |Real.log y| ^ m) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_mul_log_pow_nhdsGT_zero m).abs
  rw [abs_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_pos : 0 < y := hy
  rw [abs_mul, abs_of_pos hy_pos, abs_pow]

private lemma intervalIntegrable_log_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log x ^ 2) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy0]
  have hrpow : IntegrableOn (fun x : ℝ ↦ (16 : ℝ) * x ^ (-(1 / 2 : ℝ))) (Ioc 0 y) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y)
      (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul 16
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp h
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x ^ 2) (Ioc 0 y) :=
    ((continuousOn_id (s := Ioc 0 y)).log fun x hx ↦ ne_of_gt hx.1).pow 2
  refine hrpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  have ht0 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le (hx.2.trans (by linarith)))
  have hlin : -Real.log x / 4 ≤ Real.exp (-Real.log x / 4) := by
    linarith [Real.add_one_le_exp (-Real.log x / 4)]
  have hsq : (-Real.log x / 4) ^ 2 ≤ Real.exp (-Real.log x / 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlin 2
  have hexp : Real.exp (-Real.log x / 4) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
    rw [sq, ← Real.exp_add, Real.rpow_def_of_pos hx0]
    congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    show Real.log x ^ 2 = 16 * (-Real.log x / 4) ^ 2 by ring, ← hexp]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

private lemma integral_log_sq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..y, Real.log x ^ 2 = y * (Real.log y ^ 2 - 2 * Real.log y + 2) := by
  let F : ℝ → ℝ := fun x ↦ x * (Real.log x ^ 2 - 2 * Real.log x + 2)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) y, HasDerivAt F (Real.log x ^ 2) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hl := Real.hasDerivAt_log hx0
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.log t ^ 2 - 2 * Real.log t + 2)
        (2 * Real.log x ^ 1 * x⁻¹ - 2 * x⁻¹) x := by
      simpa using ((hl.pow 2).sub (hl.const_mul 2)).add_const 2
    refine ((hasDerivAt_id x).mul hinner).congr_deriv ?_
    simp only [id_eq, pow_one]
    field_simp [hx0]; ring
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h2 := tendsto_mul_log_pow_nhdsGT_zero 2
    have h1 := (tendsto_mul_log_pow_nhdsGT_zero 1).const_mul 2
    have hlin : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa [mul_zero] using hid.const_mul 2
    have hcomb : Tendsto (fun x : ℝ ↦ x * Real.log x ^ 2 - 2 * (x * Real.log x ^ 1) + 2 * x)
        (𝓝[>] 0) (𝓝 (0 - 2 * 0 + 0)) := (h2.sub h1).add hlin
    simp only [mul_zero, sub_zero, add_zero] at hcomb
    exact hcomb.congr fun x ↦ by dsimp only [F]; ring
  have hy_lim : Tendsto F (𝓝[<] y) (𝓝 (F y)) := by
    have hc : ContinuousAt F y :=
      continuousAt_id.mul ((((Real.continuousAt_log hy0.ne').pow 2).sub
        ((Real.continuousAt_log hy0.ne').const_mul 2)).add continuousAt_const)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy0 hderiv
    (intervalIntegrable_log_sq hy0.le hy1) h0 hy_lim

end Helpers

/-! ### Weight-$4$ Auxiliary Functions $E_4(y)$ and $H_4(y)$ -/

section WeightFourFunctions

/-- The classical polylogarithmic part $E_4(y)$ in the weight-$4$ reduction of $P_4(u)$:
$E_4(y) = \frac{19}{16}\zeta_4 - 3\,\mathrm{Li}_4(-y) + 3\,\mathrm{Li}_3(-y)\log y
- \frac{3}{2}\,\mathrm{Li}_2(-y)\log^2 y + \frac{1}{2}\,\mathrm{Li}_1(-y)\log^3 y
+ \frac{1}{8}\log^4 y$. -/
noncomputable def weightFourE4 (y : ℝ) : ℝ :=
  (19 / 16 : ℝ) * polylog 4 1 - 3 * polylog 4 (-y) + 3 * polylog 3 (-y) * Real.log y -
    (3 / 2 : ℝ) * polylog 2 (-y) * Real.log y ^ 2 +
    (1 / 2 : ℝ) * polylog 1 (-y) * Real.log y ^ 3 + (1 / 8 : ℝ) * Real.log y ^ 4

/-- Explicit definition of `weightFourE4`. -/
theorem weightFourE4_def (y : ℝ) :
    weightFourE4 y =
      (19 / 16 : ℝ) * polylog 4 1 - 3 * polylog 4 (-y) + 3 * polylog 3 (-y) * Real.log y -
        (3 / 2 : ℝ) * polylog 2 (-y) * Real.log y ^ 2 +
        (1 / 2 : ℝ) * polylog 1 (-y) * Real.log y ^ 3 + (1 / 8 : ℝ) * Real.log y ^ 4 :=
  rfl

/-- The integrand defining $H_4(y)$, written with $-\log(1 + 2x)$ so that it remains continuous
up to the right endpoint $x = 1/2$. -/
noncomputable def weightFourH4Integrand (x : ℝ) : ℝ :=
  (Real.log (x / (1 + 2 * x)) * polylog 2 x +
    (1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))) / (x * (1 + x))

/-- Explicit definition of `weightFourH4Integrand`. -/
theorem weightFourH4Integrand_def (x : ℝ) :
    weightFourH4Integrand x =
      (Real.log (x / (1 + 2 * x)) * polylog 2 x +
        (1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))) / (x * (1 + x)) :=
  rfl

/-- On $(0, 1/2)$, the integrand `weightFourH4Integrand` agrees pointwise with the literal
$\mathrm{Li}_1(-2x)$ integrand. -/
theorem weightFourH4Integrand_eq_polylog {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    weightFourH4Integrand x =
      (Real.log (x / (1 + 2 * x)) * polylog 2 x +
        (1 / 2 : ℝ) * Real.log x ^ 2 * polylog 1 (-2 * x)) / (x * (1 + x)) := by
  have hli1 : polylog 1 (-2 * x) = -Real.log (1 + 2 * x) := by
    have habs : |-2 * x| < 1 := by rw [abs_of_neg (by linarith : -2 * x < 0)]; linarith
    rw [polylog_one_eq_neg_log habs]; ring_nf
  rw [weightFourH4Integrand, hli1]

/-- The weight-$4$ integral $H_4(y)$:
$H_4(y) = \int_0^y \bigl(\log(\frac{x}{1+2x})\,\mathrm{Li}_2(x)
+ \frac{1}{2}\log^2(x)\,\mathrm{Li}_1(-2x)\bigr)\frac{dx}{x(1+x)}$. -/
noncomputable def weightFourH4 (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, weightFourH4Integrand x

/-- Explicit definition of `weightFourH4`. -/
theorem weightFourH4_def (y : ℝ) :
    weightFourH4 y = ∫ x in (0 : ℝ)..y, weightFourH4Integrand x :=
  rfl

/-- Vanishing of $H_4$ at $y = 0$. -/
@[simp] theorem weightFourH4_zero : weightFourH4 0 = 0 := by
  simp [weightFourH4]

/-- On $[0, 1/2]$, `weightFourH4 y` equals the interval integral of the literal $\mathrm{Li}_1(-2x)$
integrand (the single endpoint $x = 1/2$ has measure zero). -/
theorem weightFourH4_eq_integral_polylog {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    weightFourH4 y =
      ∫ x in (0 : ℝ)..y,
        (Real.log (x / (1 + 2 * x)) * polylog 2 x +
          (1 / 2 : ℝ) * Real.log x ^ 2 * polylog 1 (-2 * x)) / (x * (1 + x)) := by
  rw [weightFourH4]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ y := by rw [ae_iff]; simp
  filter_upwards [hne] with x hxy hx_mem
  rw [uIoc_of_le hy0] at hx_mem
  exact weightFourH4Integrand_eq_polylog hx_mem.1
    (lt_of_lt_of_le (lt_of_le_of_ne hx_mem.2 hxy) hy1)

/-- Exact derivative of $E_4(y)$ on $(0, 1)$:
$E_4'(y) = \frac{\log^3 y}{2y(1 + y)}$. -/
theorem hasDerivAt_weightFourE4 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt weightFourE4 (Real.log y ^ 3 / (2 * y * (1 + y))) y := by
  have hy_ne : y ≠ 0 := hy0.ne'
  have hny_ne : -y ≠ 0 := neg_ne_zero.mpr hy_ne
  have hny_abs : |-y| < 1 := by rw [abs_neg, abs_of_pos hy0]; exact hy1
  have h1y : 1 + y ≠ 0 := by linarith
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
  have hli4 : HasDerivAt (fun t : ℝ ↦ polylog 4 (-t)) (polylog 3 (-y) / y) y := by
    refine ((hasDerivAt_polylog_four hny_ne hny_abs).comp y hneg).congr_deriv ?_
    field_simp [hy_ne]
  have hli3 : HasDerivAt (fun t : ℝ ↦ polylog 3 (-t)) (polylog 2 (-y) / y) y := by
    refine ((hasDerivAt_polylog_three hny_ne hny_abs).comp y hneg).congr_deriv ?_
    field_simp [hy_ne]
  have hli2 : HasDerivAt (fun t : ℝ ↦ polylog 2 (-t)) (polylog 1 (-y) / y) y := by
    refine ((hasDerivAt_polylog_of_two_le le_rfl hny_ne hny_abs).comp y hneg).congr_deriv ?_
    field_simp [hy_ne]
  have hli1 : HasDerivAt (fun t : ℝ ↦ polylog 1 (-t)) (-(1 / (1 + y))) y := by
    have hlog_neg : HasDerivAt (fun t : ℝ ↦ -Real.log (1 + t)) (-(1 / (1 + y))) y := by
      refine (((hasDerivAt_id y).const_add (1 : ℝ)).log h1y).neg.congr_deriv ?_
      simp only [id_eq]
    refine hlog_neg.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy0 hy1] with t ht
    have htabs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht.1]; exact ht.2
    rw [polylog_one_eq_neg_log htabs]; ring_nf
  have hlog : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy_ne
  have ht0 := hasDerivAt_const y ((19 / 16 : ℝ) * polylog 4 1)
  have ht1 := hli4.const_mul (3 : ℝ)
  have ht2 := (hli3.const_mul (3 : ℝ)).mul hlog
  have ht3 := (hli2.const_mul (3 / 2 : ℝ)).mul (hlog.pow 2)
  have ht4 := (hli1.const_mul (1 / 2 : ℝ)).mul (hlog.pow 3)
  have ht5 := (hlog.pow 4).const_mul (1 / 8 : ℝ)
  refine (((((ht0.sub ht1).add ht2).sub ht3).add ht4).add ht5).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hy_ne, h1y]; ring

/-- Differential equation for $E_4(y)$:
$2y E_4'(y) = \frac{\log^3 y}{1 + y}$ for $0 < y < 1$. -/
theorem mul_deriv_weightFourE4 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    2 * y * deriv weightFourE4 y = Real.log y ^ 3 / (1 + y) := by
  rw [(hasDerivAt_weightFourE4 hy0 hy1).deriv]
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y : 1 + y ≠ 0 := by linarith
  field_simp [hy_ne, h1y]

private lemma abs_weightFourH4Integrand_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    |weightFourH4Integrand x| ≤ 3 + 2 * Real.log x ^ 2 := by
  have h12x : 0 < 1 + 2 * x := by linarith
  have hlog12_nonneg : 0 ≤ Real.log (1 + 2 * x) := Real.log_nonneg (by linarith)
  have hlog12_le : Real.log (1 + 2 * x) ≤ 2 * x := by
    linarith [Real.log_le_sub_one_of_pos h12x]
  have hli2 : |polylog 2 x| ≤ 2 * x := by
    have h := abs_polylog_le_two_mul_abs (k := 2) (x := x) (by rwa [abs_of_pos hx0])
    rwa [abs_of_pos hx0] at h
  have hlog_div : |Real.log (x / (1 + 2 * x))| ≤ |Real.log x| + 1 := by
    rw [Real.log_div hx0.ne' h12x.ne']
    calc |Real.log x - Real.log (1 + 2 * x)|
        ≤ |Real.log x| + |Real.log (1 + 2 * x)| := abs_sub _ _
      _ = |Real.log x| + Real.log (1 + 2 * x) := by rw [abs_of_nonneg hlog12_nonneg]
      _ ≤ |Real.log x| + 1 := by linarith
  have hnum : |Real.log (x / (1 + 2 * x)) * polylog 2 x +
      (1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))| ≤
      x * (2 * |Real.log x| + 2 + Real.log x ^ 2) := by
    have h1 : |Real.log (x / (1 + 2 * x)) * polylog 2 x| ≤ (|Real.log x| + 1) * (2 * x) := by
      rw [abs_mul]; exact mul_le_mul hlog_div hli2 (abs_nonneg _) (by positivity)
    have h2 : |(1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))| ≤ x * Real.log x ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg hlog12_nonneg]
      nlinarith [sq_nonneg (Real.log x)]
    calc |Real.log (x / (1 + 2 * x)) * polylog 2 x +
            (1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))|
        ≤ |Real.log (x / (1 + 2 * x)) * polylog 2 x| +
            |(1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))| := abs_add_le _ _
      _ ≤ (|Real.log x| + 1) * (2 * x) + x * Real.log x ^ 2 := add_le_add h1 h2
      _ = x * (2 * |Real.log x| + 2 + Real.log x ^ 2) := by ring
  rw [weightFourH4Integrand, abs_div, abs_of_pos (by positivity : 0 < x * (1 + x))]
  calc |Real.log (x / (1 + 2 * x)) * polylog 2 x +
          (1 / 2 : ℝ) * Real.log x ^ 2 * (-Real.log (1 + 2 * x))| / (x * (1 + x))
      ≤ (x * (2 * |Real.log x| + 2 + Real.log x ^ 2)) / x :=
        div_le_div₀ (by positivity) hnum hx0 (by nlinarith)
    _ = 2 * |Real.log x| + 2 + Real.log x ^ 2 := mul_div_cancel_left₀ _ hx0.ne'
    _ ≤ 3 + 2 * Real.log x ^ 2 := by
        nlinarith [sq_nonneg (|Real.log x| - 1), sq_abs (Real.log x)]

private lemma continuousOn_weightFourH4Integrand_Ioc :
    ContinuousOn weightFourH4Integrand (Ioc 0 (1 / 2)) := by
  have h12 : ContinuousOn (fun x : ℝ ↦ 1 + 2 * x) (Ioc 0 (1 / 2)) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hdiv : ContinuousOn (fun x : ℝ ↦ x / (1 + 2 * x)) (Ioc 0 (1 / 2)) :=
    continuousOn_id.div h12 fun x hx ↦ by linarith [hx.1]
  have hlog1 : ContinuousOn (fun x : ℝ ↦ Real.log (x / (1 + 2 * x))) (Ioc 0 (1 / 2)) :=
    hdiv.log fun x hx ↦ div_ne_zero hx.1.ne' (by linarith [hx.1])
  have hli2 : ContinuousOn (polylog 2) (Ioc 0 (1 / 2)) :=
    (continuousOn_polylog_of_two_le le_rfl).mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlogx : ContinuousOn Real.log (Ioc 0 (1 / 2)) :=
    continuousOn_id.log fun x hx ↦ hx.1.ne'
  have hlog12 : ContinuousOn (fun x : ℝ ↦ -Real.log (1 + 2 * x)) (Ioc 0 (1 / 2)) :=
    (h12.log fun x hx ↦ by linarith [hx.1]).neg
  have hden : ContinuousOn (fun x : ℝ ↦ x * (1 + x)) (Ioc 0 (1 / 2)) :=
    continuousOn_id.mul (continuousOn_const.add continuousOn_id)
  exact ((hlog1.mul hli2).add ((continuousOn_const.mul (hlogx.pow 2)).mul hlog12)).div hden
    fun x hx ↦ mul_ne_zero hx.1.ne' (by linarith [hx.1])

/-- Bochner integrability of the $H_4$ integrand on $[0, y]$ for every $y \in [0, 1/2]$. -/
theorem intervalIntegrable_weightFourH4Integrand {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    IntervalIntegrable weightFourH4Integrand volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy0]
  have hdom : IntegrableOn (fun x : ℝ ↦ (3 : ℝ) + 2 * Real.log x ^ 2) (Ioc 0 y) := by
    have h := (intervalIntegrable_const (c := (3 : ℝ)) (a := 0) (b := y)).add
      ((intervalIntegrable_log_sq hy0 hy1).const_mul 2)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp h
  have hmeas : AEStronglyMeasurable weightFourH4Integrand (volume.restrict (Ioc 0 y)) :=
    (continuousOn_weightFourH4Integrand_Ioc.mono (Ioc_subset_Ioc_right hy1)).aestronglyMeasurable
      measurableSet_Ioc
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact abs_weightFourH4Integrand_le hx.1 (hx.2.trans hy1)

/-- Continuity of $H_4(y)$ on the closed interval $[0, 1/2]$. -/
theorem continuousOn_weightFourH4 : ContinuousOn weightFourH4 (Icc 0 (1 / 2)) := by
  have hint := intervalIntegrable_weightFourH4Integrand (y := (1 / 2 : ℝ)) (by norm_num) le_rfl
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact ⟨le_rfl, by norm_num⟩)
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hprim
  exact hprim

/-- Differentiation of $H_4(y)$ on $(0, 1/2)$ via the Fundamental Theorem of Calculus. -/
theorem hasDerivAt_weightFourH4 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    HasDerivAt weightFourH4 (weightFourH4Integrand y) y := by
  have hcont_ioo : ContinuousOn weightFourH4Integrand (Ioo 0 (1 / 2)) :=
    continuousOn_weightFourH4Integrand_Ioc.mono Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_weightFourH4Integrand hy0.le hy1.le)
    (hcont_ioo.stronglyMeasurableAtFilter isOpen_Ioo y ⟨hy0, hy1⟩)
    (hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩))

/-- Weight-$3$ differential identity for $H_4(y)$:
$\frac{2\,\mathrm{Li}_2(y) + \log^2 y}{1 + y}\log\bigl(\frac{y}{1+2y}\bigr) - 2y H_4'(y)
= \frac{\log^3 y}{1 + y}$ for $0 < y < 1/2$. -/
theorem eq_w3_identity {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    (2 * polylog 2 y + Real.log y ^ 2) / (1 + y) * Real.log (y / (1 + 2 * y)) -
      2 * y * deriv weightFourH4 y = Real.log y ^ 3 / (1 + y) := by
  rw [(hasDerivAt_weightFourH4 hy0 hy1).deriv, weightFourH4Integrand,
    Real.log_div hy0.ne' (by linarith : 1 + 2 * y ≠ 0)]
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y : 1 + y ≠ 0 := by linarith
  field_simp [hy_ne, h1y]; ring

/-- Small-$y$ growth bound $H_4(y) = O(y(1 + |\log y|^2))$ on $(0, 1/2)$. -/
theorem isBigO_weightFourH4 :
    ∃ C > 0, ∀ y ∈ Ioo (0 : ℝ) (1 / 2), |weightFourH4 y| ≤ C * y * (1 + |Real.log y| ^ 2) := by
  refine ⟨9, by norm_num, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 / 2 := hy.2.le
  have hdom_int : IntervalIntegrable (fun x : ℝ ↦ (3 : ℝ) + 2 * Real.log x ^ 2) volume 0 y :=
    (intervalIntegrable_const (c := (3 : ℝ))).add
      ((intervalIntegrable_log_sq hy0.le hy1).const_mul 2)
  have habs_le : |weightFourH4 y| ≤ ∫ x in (0 : ℝ)..y, ((3 : ℝ) + 2 * Real.log x ^ 2) := by
    rw [weightFourH4, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hy0.le
      (Eventually.of_forall fun x hx ↦ ?_) hdom_int
    rw [Real.norm_eq_abs]
    exact abs_weightFourH4Integrand_le hx.1 (hx.2.trans hy1)
  have hdom_eval : ∫ x in (0 : ℝ)..y, ((3 : ℝ) + 2 * Real.log x ^ 2) =
      y * (7 - 4 * Real.log y + 2 * Real.log y ^ 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_log_sq hy0.le hy1).const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_log_sq hy0 hy1]
    ring
  rw [hdom_eval] at habs_le
  have hlog_abs : -Real.log y = |Real.log y| :=
    (abs_of_nonpos (Real.log_nonpos hy0.le (by linarith))).symm
  have hsq_aux : 2 * |Real.log y| ≤ 1 + |Real.log y| ^ 2 := by
    nlinarith [sq_nonneg (|Real.log y| - 1)]
  calc |weightFourH4 y| ≤ y * (7 - 4 * Real.log y + 2 * Real.log y ^ 2) := habs_le
    _ = y * (7 + 4 * |Real.log y| + 2 * |Real.log y| ^ 2) := by rw [← hlog_abs]; ring
    _ ≤ y * (9 + 9 * |Real.log y| ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg |Real.log y|]) hy0.le
    _ = 9 * y * (1 + |Real.log y| ^ 2) := by ring

/-- Canonical `Asymptotics.IsBigO` form of `isBigO_weightFourH4`:
$H_4(y) = O(y \log^2 y)$ as $y \to 0^+$ (`whf19.tex`, line 237). -/
theorem weightFourH4_isBigO_mul_log_sq :
    weightFourH4 =O[𝓝[>] 0] (fun y : ℝ ↦ y * Real.log y ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := isBigO_weightFourH4
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.exp (-1))] with y hy
  have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hy_half : y < 1 / 2 := lt_of_lt_of_le hy.2 hexp_le
  have hlog_lt : Real.log y < -1 := by
    simpa [Real.log_exp] using Real.log_lt_log hy.1 hy.2
  have hlog_sq : 1 ≤ Real.log y ^ 2 := by nlinarith
  have h1 : 1 + |Real.log y| ^ 2 ≤ 2 * Real.log y ^ 2 := by
    rw [sq_abs]
    linarith
  have hle : |weightFourH4 y| ≤ C * y * (1 + |Real.log y| ^ 2) :=
    hbound y ⟨hy.1, hy_half⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hy.1,
    abs_of_nonneg (sq_nonneg (Real.log y))]
  calc |weightFourH4 y| ≤ C * y * (1 + |Real.log y| ^ 2) := hle
    _ ≤ C * y * (2 * Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hy.1.le)
    _ = 2 * C * (y * Real.log y ^ 2) := by ring

/-- Vanishing of $H_4(y)$ as $y \to 0^+$. -/
theorem tendsto_weightFourH4_nhdsGT_zero : Tendsto weightFourH4 (𝓝[>] 0) (𝓝 0) := by
  have h := (continuousOn_weightFourH4 0 ⟨le_rfl, by norm_num⟩).tendsto
  rw [weightFourH4_zero] at h
  refine h.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  exact ⟨hy.1.le, hy.2.le⟩

/-- Small-$y$ limit of $E_4(y)$ after subtracting its constant and $\log^4 y$ leading terms:
$E_4(y) - (\frac{19}{16}\zeta_4 + \frac{1}{8}\log^4 y) \to 0$ as $y \to 0^+$. -/
theorem tendsto_weightFourE4_sub_log_pow :
    Tendsto (fun y : ℝ ↦
      weightFourE4 y - ((19 / 16 : ℝ) * polylog 4 1 + (1 / 8 : ℝ) * Real.log y ^ 4))
      (𝓝[>] 0) (𝓝 0) := by
  have hterm : ∀ (k m : ℕ),
      Tendsto (fun y : ℝ ↦ polylog k (-y) * Real.log y ^ m) (𝓝[>] 0) (𝓝 0) := fun k m ↦ by
    have hlim : Tendsto (fun y : ℝ ↦ 2 * (y * |Real.log y| ^ m)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_mul_abs_log_pow_nhdsGT_zero m).const_mul 2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hli : |polylog k (-y)| ≤ 2 * y := by
      have h := abs_polylog_le_two_mul_abs (k := k) (x := -y)
        (by rw [abs_neg, abs_of_pos hy.1]; exact hy.2.le)
      rwa [abs_neg, abs_of_pos hy.1] at h
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |polylog k (-y)| * |Real.log y| ^ m ≤ (2 * y) * |Real.log y| ^ m :=
          mul_le_mul_of_nonneg_right hli (pow_nonneg (abs_nonneg _) m)
      _ = 2 * (y * |Real.log y| ^ m) := by ring
  have hcomb : Tendsto (fun y : ℝ ↦
      -(3 * (polylog 4 (-y) * Real.log y ^ 0)) + 3 * (polylog 3 (-y) * Real.log y ^ 1) -
        (3 / 2 : ℝ) * (polylog 2 (-y) * Real.log y ^ 2) +
        (1 / 2 : ℝ) * (polylog 1 (-y) * Real.log y ^ 3)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((((hterm 4 0).const_mul (3 : ℝ)).neg.add
      ((hterm 3 1).const_mul (3 : ℝ))).sub
      ((hterm 2 2).const_mul (3 / 2 : ℝ))).add ((hterm 1 3).const_mul (1 / 2 : ℝ))
    simpa only [mul_zero, neg_zero, add_zero, sub_zero] using h
  refine hcomb.congr fun y ↦ ?_
  rw [weightFourE4, pow_zero, mul_one, pow_one]; ring

end WeightFourFunctions

/-! ### Charlton's Multiple Polylogarithm Expansion and Errata Counterexample -/

section CharltonExpansion

private lemma hdom_c1 {a y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1 / 2) (ha : |a| ≤ 2) :
    ∀ m, 1 ≤ m → m ≤ ([((a * y : ℝ) : ℂ)] : List ℂ).length →
      ‖(([((a * y : ℝ) : ℂ)] : List ℂ).take m).prod‖ < 1 := by
  intro m hm1 hm2
  have hm : m = 1 := by simp at hm2; omega
  subst hm
  simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
  nlinarith [abs_nonneg a]

private lemma hdom_c2 {a y : ℝ} {c₂ : ℂ} (hy0 : 0 ≤ y) (hy1 : y < 1 / 2)
    (ha : |a| ≤ 2) (h2 : |a| * ‖c₂‖ ≤ 2) :
    ∀ m, 1 ≤ m → m ≤ ([((a * y : ℝ) : ℂ), c₂] : List ℂ).length →
      ‖(([((a * y : ℝ) : ℂ), c₂] : List ℂ).take m).prod‖ < 1 := by
  intro m hm1 hm2
  simp only [List.length_cons, List.length_nil] at hm2
  have hcases : m = 1 ∨ m = 2 := by omega
  rcases hcases with rfl | rfl
  · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
    nlinarith [abs_nonneg a]
  · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
    nlinarith [mul_nonneg (abs_nonneg a) (norm_nonneg c₂)]

private lemma hdom_c3 {a y : ℝ} {c₂ c₃ : ℂ} (hy0 : 0 ≤ y) (hy1 : y < 1 / 2)
    (ha : |a| ≤ 2) (h2 : |a| * ‖c₂‖ ≤ 2) (h3 : |a| * ‖c₂‖ * ‖c₃‖ ≤ 2) :
    ∀ m, 1 ≤ m → m ≤ ([((a * y : ℝ) : ℂ), c₂, c₃] : List ℂ).length →
      ‖(([((a * y : ℝ) : ℂ), c₂, c₃] : List ℂ).take m).prod‖ < 1 := by
  intro m hm1 hm2
  simp only [List.length_cons, List.length_nil] at hm2
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
    nlinarith [abs_nonneg a]
  · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
    nlinarith [mul_nonneg (abs_nonneg a) (norm_nonneg c₂)]
  · simp only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg a) (norm_nonneg c₂)) (norm_nonneg c₃)]

private lemma hd_re_succ {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {ks : List ℕ} {a : ℝ} {cs : List ℂ}
    (hlen : ks.length = cs.length) (hks : ∀ k ∈ ks, 1 ≤ k) {y : ℝ} (hy : y ≠ 0)
    (hdom : ∀ m, 1 ≤ m → m ≤ ((((a * y : ℝ) : ℂ)) :: cs).length →
      ‖(((((a * y : ℝ) : ℂ)) :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (mvPolylog ((k₁ + 1) :: ks) ((((a * t : ℝ) : ℂ)) :: cs)).re)
      ((mvPolylog (k₁ :: ks) ((((a * y : ℝ) : ℂ)) :: cs)).re / y) y := by
  have h := hasDerivAt_mvPolylog_re_cons_of_two_le (k₁ := k₁ + 1) (by omega) (c₁ := (a : ℂ))
    hlen hks hy (by simpa only [← Complex.ofReal_mul] using hdom)
  simpa only [← Complex.ofReal_mul, Nat.add_sub_cancel] using h

private lemma hd_re_one_cons {k₂ : ℕ} {ks : List ℕ} {a b : ℝ} {c₂ : ℂ} {cs : List ℂ}
    (hc₂ : c₂ = (b : ℂ)) (hlen : ks.length = cs.length) (hk₂ : 1 ≤ k₂) (hks : ∀ k ∈ ks, 1 ≤ k)
    {y : ℝ} (hdom : ∀ m, 1 ≤ m → m ≤ ((((a * y : ℝ) : ℂ)) :: c₂ :: cs).length →
      ‖(((((a * y : ℝ) : ℂ)) :: c₂ :: cs).take m).prod‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ (mvPolylog (1 :: k₂ :: ks) ((((a * t : ℝ) : ℂ)) :: c₂ :: cs)).re)
      (a / (1 - a * y) * (mvPolylog (k₂ :: ks) ((((a * b * y : ℝ) : ℂ)) :: cs)).re) y := by
  have h := hasDerivAt_mvPolylog_re_cons_one_cons (c₁ := (a : ℂ)) (c₂ := c₂) hlen hk₂ hks
    (by simpa only [← Complex.ofReal_mul] using hdom)
  have h' : HasDerivAt
      (fun t : ℝ ↦ (mvPolylog (1 :: k₂ :: ks) ((((a * t : ℝ) : ℂ)) :: c₂ :: cs)).re)
      (((a : ℂ) / (1 - (a : ℂ) * (y : ℂ)) *
        mvPolylog (k₂ :: ks) (((a : ℂ) * c₂ * (y : ℂ)) :: cs)).re) y := by
    simpa only [← Complex.ofReal_mul] using h
  refine h'.congr_deriv ?_
  have hc : (a : ℂ) / (1 - (a : ℂ) * (y : ℂ)) = ((a / (1 - a * y) : ℝ) : ℂ) := by push_cast; rfl
  have harg : (a : ℂ) * c₂ * (y : ℂ) = ((a * b * y : ℝ) : ℂ) := by rw [hc₂]; push_cast; rfl
  rw [hc, harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma cont_c1 (k₁ : ℕ) {a : ℝ} (ha : |a| ≤ 2) :
    ContinuousOn (fun t : ℝ ↦ (mvPolylog [k₁] [((a * t : ℝ) : ℂ)]).re) (Ico 0 (1 / 2)) := by
  have h := continuousOn_mvPolylog_re_cons (k₁ := k₁) (ks := []) (c₁ := (a : ℂ)) (cs := [])
    (s := Ico 0 (1 / 2)) rfl (by simp) fun t ht ↦ by
      simpa only [← Complex.ofReal_mul] using hdom_c1 ht.1 ht.2 ha
  simpa only [← Complex.ofReal_mul] using h

private lemma cont_c2 (k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) {a : ℝ} {c₂ : ℂ}
    (ha : |a| ≤ 2) (h2 : |a| * ‖c₂‖ ≤ 2) :
    ContinuousOn (fun t : ℝ ↦ (mvPolylog [k₁, k₂] [((a * t : ℝ) : ℂ), c₂]).re)
      (Ico 0 (1 / 2)) := by
  have h := continuousOn_mvPolylog_re_cons (k₁ := k₁) (ks := [k₂]) (c₁ := (a : ℂ)) (cs := [c₂])
    (s := Ico 0 (1 / 2)) rfl (by simpa using hk₂) fun t ht ↦ by
      simpa only [← Complex.ofReal_mul] using hdom_c2 ht.1 ht.2 ha h2
  simpa only [← Complex.ofReal_mul] using h

private lemma cont_c3 (k₁ k₂ k₃ : ℕ) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) {a : ℝ} {c₂ c₃ : ℂ}
    (ha : |a| ≤ 2) (h2 : |a| * ‖c₂‖ ≤ 2) (h3 : |a| * ‖c₂‖ * ‖c₃‖ ≤ 2) :
    ContinuousOn (fun t : ℝ ↦ (mvPolylog [k₁, k₂, k₃] [((a * t : ℝ) : ℂ), c₂, c₃]).re)
      (Ico 0 (1 / 2)) := by
  have h := continuousOn_mvPolylog_re_cons (k₁ := k₁) (ks := [k₂, k₃]) (c₁ := (a : ℂ))
    (cs := [c₂, c₃]) (s := Ico 0 (1 / 2)) rfl
    (by intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
        · exact hk₂
        · rcases List.mem_singleton.mp hk' with rfl; exact hk₃)
    fun t ht ↦ by simpa only [← Complex.ofReal_mul] using hdom_c3 ht.1 ht.2 ha h2 h3
  simpa only [← Complex.ofReal_mul] using h

private lemma norm_neg_half : ‖((-(1 / 2 : ℝ) : ℂ))‖ = 1 / 2 := by
  rw [norm_neg, Complex.norm_real]; norm_num

private lemma re_mvPolylog_singleton {k : ℕ} {x : ℝ} (hx : |x| < 1) :
    (mvPolylog [k] [(x : ℂ)]).re = polylog k x := by
  rw [mvPolylog_singleton_ofReal hx, Complex.ofReal_re]

/-- Weight-$2$ coefficient $C_2(y)$ in Charlton's expansion of $H_4(y)$:
$C_2(y) = \mathrm{Li}_2(-2y) + \mathrm{Li}_{1,1}(-y, 2)$. -/
noncomputable def charltonC2 (y : ℝ) : ℝ :=
  (mvPolylog [2] [((-2 * y : ℝ) : ℂ)] + mvPolylog [1, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re

/-- Explicit definition of `charltonC2`. -/
theorem charltonC2_def (y : ℝ) :
    charltonC2 y =
      (mvPolylog [2] [((-2 * y : ℝ) : ℂ)] + mvPolylog [1, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re :=
  rfl

/-- Weight-$3$ coefficient $C_3(y)$ in Charlton's expansion of $H_4(y)$:
$C_3(y) = \mathrm{Li}_3(y) - \mathrm{Li}_3(-2y) + \mathrm{Li}_{1,2}(-y, -1)
- \mathrm{Li}_{2,1}(-y, 2)$. -/
noncomputable def charltonC3 (y : ℝ) : ℝ :=
  (mvPolylog [3] [(y : ℂ)] - mvPolylog [3] [((-2 * y : ℝ) : ℂ)] +
    mvPolylog [1, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)] -
    mvPolylog [2, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re

/-- Explicit definition of `charltonC3`. -/
theorem charltonC3_def (y : ℝ) :
    charltonC3 y =
      (mvPolylog [3] [(y : ℂ)] - mvPolylog [3] [((-2 * y : ℝ) : ℂ)] +
        mvPolylog [1, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)] -
        mvPolylog [2, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re :=
  rfl

/-- Repaired weight-$4$ coefficient $C_4(y)$ in Charlton's expansion of $H_4(y)$, using the
seventh term $+\mathrm{Li}_{3,1}(y, -2)$. -/
noncomputable def charltonC4 (y : ℝ) : ℝ :=
  (mvPolylog [4] [((-2 * y : ℝ) : ℂ)]
    - mvPolylog [4] [(y : ℂ)]
    + mvPolylog [2, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    - mvPolylog [2, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]
    + mvPolylog [3, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    + mvPolylog [3, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]
    + mvPolylog [3, 1] [(y : ℂ), (-2 : ℂ)]
    + mvPolylog [1, 1, 2] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]
    + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re

/-- Explicit definition of `charltonC4`. -/
theorem charltonC4_def (y : ℝ) :
    charltonC4 y =
      (mvPolylog [4] [((-2 * y : ℝ) : ℂ)]
        - mvPolylog [4] [(y : ℂ)]
        + mvPolylog [2, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        - mvPolylog [2, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]
        + mvPolylog [3, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        + mvPolylog [3, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]
        + mvPolylog [3, 1] [(y : ℂ), (-2 : ℂ)]
        + mvPolylog [1, 1, 2] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]
        + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re :=
  rfl

/-- Unrepaired weight-$4$ coefficient $C_4(y)$ with seventh term $+\mathrm{Li}_{3,1}(y, 2)$ rather
than $+\mathrm{Li}_{3,1}(y, -2)$. -/
noncomputable def charltonC4Source (y : ℝ) : ℝ :=
  (mvPolylog [4] [((-2 * y : ℝ) : ℂ)]
    - mvPolylog [4] [(y : ℂ)]
    + mvPolylog [2, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    - mvPolylog [2, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]
    + mvPolylog [3, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    + mvPolylog [3, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]
    + mvPolylog [3, 1] [(y : ℂ), (2 : ℂ)]
    + mvPolylog [1, 1, 2] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]
    + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]
    + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re

/-- Explicit definition of `charltonC4Source`. -/
theorem charltonC4Source_def (y : ℝ) :
    charltonC4Source y =
      (mvPolylog [4] [((-2 * y : ℝ) : ℂ)]
        - mvPolylog [4] [(y : ℂ)]
        + mvPolylog [2, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        - mvPolylog [2, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]
        + mvPolylog [3, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        + mvPolylog [3, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]
        + mvPolylog [3, 1] [(y : ℂ), (2 : ℂ)]
        + mvPolylog [1, 1, 2] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]
        + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]
        + mvPolylog [1, 2, 1] [((-y : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re :=
  rfl

/-- First-step derivative of Charlton's coefficient $C_2(y)$ on $(0, 1/2)$:
$C_2'(y) = -\frac{\log(1 + 2y)}{y(1 + y)}$. -/
theorem hasDerivAt_charltonC2 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    HasDerivAt charltonC2 (-Real.log (1 + 2 * y) / (y * (1 + y))) y := by
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y : 1 + y ≠ 0 := by linarith
  have h2y : |-2 * y| < 1 := by rw [abs_of_neg (by linarith)]; linarith
  have h1 := hd_re_succ (k₁ := 1) le_rfl (ks := []) (cs := []) (a := -2) rfl (by simp) hy_ne
    (hdom_c1 hy0.le hy1 (by norm_num))
  have h2 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [1, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      ((-1 : ℝ) / (1 - (-1) * y) * (mvPolylog [1] [((-2 * y : ℝ) : ℂ)]).re) y := by
    simpa [neg_one_mul, show (-1 : ℝ) * 2 * y = -2 * y by ring] using
      hd_re_one_cons (k₂ := 1) (ks := []) (a := -1) (b := 2) (c₂ := (2 : ℂ)) (cs := [])
        (by push_cast; rfl) rfl le_rfl (by simp)
        (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have hfun : charltonC2 = fun t : ℝ ↦ (mvPolylog [2] [((-2 * t : ℝ) : ℂ)]).re +
      (mvPolylog [1, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re := funext fun t ↦ by simp [charltonC2]
  rw [hfun]
  refine (h1.add h2).congr_deriv ?_
  rw [re_mvPolylog_singleton h2y, polylog_one_eq_neg_log h2y,
    show 1 - -2 * y = 1 + 2 * y by ring]
  field_simp [hy_ne, h1y]; ring

/-- Second-step derivative of Charlton's coefficient $C_3(y)$ on $(0, 1/2)$:
$C_3'(y) = \frac{\mathrm{Li}_2(y)}{y(1 + y)} - \frac{C_2(y)}{y}$. -/
theorem hasDerivAt_charltonC3 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    HasDerivAt charltonC3 (polylog 2 y / (y * (1 + y)) - charltonC2 y / y) y := by
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y : 1 + y ≠ 0 := by linarith
  have hy_abs : |y| < 1 := by rw [abs_of_pos hy0]; linarith
  have ht1 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [3] [(t : ℂ)]).re)
      ((mvPolylog [2] [(y : ℂ)]).re / y) y := by
    simpa [one_mul] using hd_re_succ (k₁ := 2) (by omega) (ks := []) (cs := []) (a := 1) rfl
      (by simp) hy_ne (hdom_c1 hy0.le hy1 (by norm_num))
  have ht2 := hd_re_succ (k₁ := 2) (by omega) (ks := []) (cs := []) (a := -2) rfl (by simp) hy_ne
    (hdom_c1 hy0.le hy1 (by norm_num))
  have ht3 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [1, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re)
      ((-1 : ℝ) / (1 - (-1) * y) * (mvPolylog [2] [(y : ℂ)]).re) y := by
    simpa [neg_one_mul, show (-1 : ℝ) * (-1) * y = y by ring] using
      hd_re_one_cons (k₂ := 2) (ks := []) (a := -1) (b := -1) (c₂ := (-1 : ℂ)) (cs := [])
        (by push_cast; rfl) rfl (by omega) (by simp)
        (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have ht4 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [2, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      ((mvPolylog [1, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re / y) y := by
    simpa [neg_one_mul] using hd_re_succ (k₁ := 1) le_rfl (ks := [1]) (cs := [(2 : ℂ)]) (a := -1)
      rfl (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have hfun : charltonC3 = fun t : ℝ ↦ (mvPolylog [3] [(t : ℂ)]).re -
      (mvPolylog [3] [((-2 * t : ℝ) : ℂ)]).re +
      (mvPolylog [1, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re -
      (mvPolylog [2, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re := funext fun t ↦ by simp [charltonC3]
  rw [hfun]
  refine (((ht1.sub ht2).add ht3).sub ht4).congr_deriv ?_
  rw [re_mvPolylog_singleton hy_abs, charltonC2, Complex.add_re]
  field_simp [hy_ne, h1y]; ring

private lemma mvPolylog_weight2_sum_eq_mul_log {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1 / 2) :
    (mvPolylog [1, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)] +
      mvPolylog [1, 1] [(y : ℂ), (-2 : ℂ)]).re =
      Real.log (1 + 2 * y) * Real.log (1 - y) := by
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  let g : ℝ → ℝ := fun t ↦
    (mvPolylog [1, 1] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
      (mvPolylog [1, 1] [(t : ℂ), (-2 : ℂ)]).re - Real.log (1 + 2 * t) * Real.log (1 - t)
  have hsub : Icc 0 y ⊆ Ico 0 (1 / 2) := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hy1⟩
  have hcont : ContinuousOn g (Icc 0 y) := by
    have hc1 := (cont_c2 1 1 le_rfl (a := -2) (c₂ := (-(1 / 2 : ℝ) : ℂ)) (by norm_num)
      (by rw [norm_neg_half]; norm_num)).mono hsub
    have hc2 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [1, 1] [(t : ℂ), (-2 : ℂ)]).re) (Icc 0 y) := by
      simpa [one_mul] using (cont_c2 1 1 le_rfl (a := 1) (c₂ := (-2 : ℂ)) (by norm_num)
        (by norm_num)).mono hsub
    have hcl1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 + 2 * t)) (Icc 0 y) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).log fun t ht ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; linarith [ht.1]
    have hcl2 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Icc 0 y) :=
      (continuousOn_const.sub continuousOn_id).log fun t ht ↦ by
        dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2, hy1]
    exact (hc1.add hc2).sub (hcl1.mul hcl2)
  have hderiv : ∀ t ∈ Ioo 0 y, HasDerivAt g 0 t := fun t ht ↦ by
    have ht1 : t < 1 / 2 := ht.2.trans hy1
    have h12t : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    have h1t : 1 - t ≠ 0 := by linarith [ht1]
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; linarith
    have h2t : |-2 * t| < 1 := by rw [abs_of_neg (by linarith [ht.1] : -2 * t < 0)]; linarith
    have hd1 := hd_re_one_cons (k₂ := 1) (ks := []) (a := -2) (b := -(1 / 2 : ℝ))
      (c₂ := (-(1 / 2 : ℝ) : ℂ)) (cs := []) (by push_cast; rfl) rfl le_rfl (by simp)
      (hdom_c2 ht.1.le ht1 (by norm_num) (by rw [norm_neg_half]; norm_num))
    have hd2 : HasDerivAt (fun u : ℝ ↦ (mvPolylog [1, 1] [(u : ℂ), (-2 : ℂ)]).re)
        ((1 : ℝ) / (1 - 1 * t) * (mvPolylog [1] [((-2 * t : ℝ) : ℂ)]).re) t := by
      simpa [one_mul, show (1 : ℝ) * (-2) * t = -2 * t by ring] using
        hd_re_one_cons (k₂ := 1) (ks := []) (a := 1) (b := -2) (c₂ := (-2 : ℂ)) (cs := [])
          (by push_cast; rfl) rfl le_rfl (by simp)
          (hdom_c2 ht.1.le ht1 (by norm_num) (by norm_num))
    have hdl1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + 2 * u)) (2 / (1 + 2 * t)) t := by
      refine ((((hasDerivAt_id t).const_mul 2).const_add 1).log h12t).congr_deriv ?_
      simp only [id_eq]; ring
    have hdl2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t := by
      refine (((hasDerivAt_id t).const_sub 1).log h1t).congr_deriv ?_
      simp only [id_eq]
    refine ((hd1.add hd2).sub (hdl1.mul hdl2)).congr_deriv ?_
    rw [show (-2 : ℝ) * -(1 / 2 : ℝ) * t = t by ring, re_mvPolylog_singleton ht_abs,
      re_mvPolylog_singleton h2t, polylog_one_eq_neg_log ht_abs, polylog_one_eq_neg_log h2t,
      show 1 - -2 * t = 1 + 2 * t by ring]
    field_simp [h12t, h1t]; ring
  have hgy := eq_of_continuousOn_Icc_hasDerivAt_zero hy_pos hcont hderiv
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgy
  dsimp only [g] at hgy
  rw [Complex.add_re]; linarith

/-- Weight-$3$ multiple polylogarithm product identity on $(0, 1/2)$:
$\mathrm{Re}\bigl(\mathrm{Li}_{1,2}(-2y, -\tfrac{1}{2}) + \mathrm{Li}_{2,1}(-2y, -\tfrac{1}{2})
+ \mathrm{Li}_{2,1}(y, -2)\bigr) = (-\log(1 + 2y))\,\mathrm{Li}_2(y)$. -/
theorem mvPolylog_weight3_sum_eq_mul {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    (mvPolylog [1, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)] +
      mvPolylog [2, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)] +
      mvPolylog [2, 1] [(y : ℂ), (-2 : ℂ)]).re =
      (-Real.log (1 + 2 * y)) * polylog 2 y := by
  let f : ℝ → ℝ := fun t ↦
    (mvPolylog [1, 2] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
      (mvPolylog [2, 1] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
      (mvPolylog [2, 1] [(t : ℂ), (-2 : ℂ)]).re - (-Real.log (1 + 2 * t)) * polylog 2 t
  have hsub : Icc 0 y ⊆ Ico 0 (1 / 2) := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hy1⟩
  have hcont : ContinuousOn f (Icc 0 y) := by
    have hc1 := (cont_c2 1 2 (by omega) (a := -2) (c₂ := (-(1 / 2 : ℝ) : ℂ)) (by norm_num)
      (by rw [norm_neg_half]; norm_num)).mono hsub
    have hc2 := (cont_c2 2 1 le_rfl (a := -2) (c₂ := (-(1 / 2 : ℝ) : ℂ)) (by norm_num)
      (by rw [norm_neg_half]; norm_num)).mono hsub
    have hc3 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [2, 1] [(t : ℂ), (-2 : ℂ)]).re) (Icc 0 y) := by
      simpa [one_mul] using (cont_c2 2 1 le_rfl (a := 1) (c₂ := (-2 : ℂ)) (by norm_num)
        (by norm_num)).mono hsub
    have hcl : ContinuousOn (fun t : ℝ ↦ -Real.log (1 + 2 * t)) (Icc 0 y) :=
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).log fun t ht ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; linarith [ht.1]).neg
    have hcli : ContinuousOn (polylog 2) (Icc 0 y) :=
      (continuousOn_polylog_of_two_le le_rfl).mono fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2, hy1]⟩
    exact ((hc1.add hc2).add hc3).sub (hcl.mul hcli)
  have hderiv : ∀ t ∈ Ioo 0 y, HasDerivAt f 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : t < 1 / 2 := ht.2.trans hy1
    have h12t : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; linarith
    have hd1 := hd_re_one_cons (k₂ := 2) (ks := []) (a := -2) (b := -(1 / 2 : ℝ))
      (c₂ := (-(1 / 2 : ℝ) : ℂ)) (cs := []) (by push_cast; rfl) rfl (by omega) (by simp)
      (hdom_c2 ht.1.le ht1 (by norm_num) (by rw [norm_neg_half]; norm_num))
    have hd2 := hd_re_succ (k₁ := 1) le_rfl (ks := [1]) (a := -2) (cs := [(-(1 / 2 : ℝ) : ℂ)]) rfl
      (by simp) ht0 (hdom_c2 ht.1.le ht1 (by norm_num) (by rw [norm_neg_half]; norm_num))
    have hd3 : HasDerivAt (fun u : ℝ ↦ (mvPolylog [2, 1] [(u : ℂ), (-2 : ℂ)]).re)
        ((mvPolylog [1, 1] [(t : ℂ), (-2 : ℂ)]).re / t) t := by
      simpa [one_mul] using hd_re_succ (k₁ := 1) le_rfl (ks := [1]) (a := 1) (cs := [(-2 : ℂ)]) rfl
        (by simp) ht0 (hdom_c2 ht.1.le ht1 (by norm_num) (by norm_num))
    have hdl : HasDerivAt (fun u : ℝ ↦ -Real.log (1 + 2 * u)) (-(2 / (1 + 2 * t))) t := by
      refine ((((hasDerivAt_id t).const_mul 2).const_add 1).log h12t).neg.congr_deriv ?_
      simp only [id_eq]; ring
    refine (((hd1.add hd2).add hd3).sub
      (hdl.mul (hasDerivAt_polylog_two ht0 ht_abs))).congr_deriv ?_
    have hprod := mvPolylog_weight2_sum_eq_mul_log ht.1.le ht1
    rw [Complex.add_re] at hprod
    rw [show (-2 : ℝ) * -(1 / 2 : ℝ) * t = t by ring, re_mvPolylog_singleton ht_abs]
    have hsum : (mvPolylog [1, 1] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re / t +
        (mvPolylog [1, 1] [(t : ℂ), (-2 : ℂ)]).re / t =
        Real.log (1 + 2 * t) * Real.log (1 - t) / t := by rw [← add_div, hprod]
    linarith [show (-2 : ℝ) / (1 - -2 * t) * polylog 2 t -
        (-(2 / (1 + 2 * t)) * polylog 2 t + -Real.log (1 + 2 * t) * (-Real.log (1 - t) / t)) =
        -(Real.log (1 + 2 * t) * Real.log (1 - t) / t) by field_simp [ht0, h12t]; ring]
  have hfy := eq_of_continuousOn_Icc_hasDerivAt_zero hy0 hcont hderiv
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hfy
  dsimp only [f] at hfy
  rw [Complex.add_re, Complex.add_re]; linarith

/-- Third-step derivative of Charlton's repaired coefficient $C_4(y)$ on $(0, 1/2)$:
$C_4'(y) = \frac{-\log(1 + 2y)\,\mathrm{Li}_2(y)}{y(1 + y)} - \frac{C_3(y)}{y}$. -/
theorem hasDerivAt_charltonC4 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    HasDerivAt charltonC4
      (-Real.log (1 + 2 * y) * polylog 2 y / (y * (1 + y)) - charltonC3 y / y) y := by
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y : 1 + y ≠ 0 := by linarith
  have hnh : ‖(-(1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := norm_neg_half
  have ht1 := hd_re_succ (k₁ := 3) (by omega) (ks := []) (cs := []) (a := -2) rfl (by simp) hy_ne
    (hdom_c1 hy0.le hy1 (by norm_num))
  have ht2 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [4] [(t : ℂ)]).re)
      ((mvPolylog [3] [(y : ℂ)]).re / y) y := by
    simpa [one_mul] using hd_re_succ (k₁ := 3) (by omega) (ks := []) (cs := []) (a := 1) rfl
      (by simp) hy_ne (hdom_c1 hy0.le hy1 (by norm_num))
  have ht3 := hd_re_succ (k₁ := 1) le_rfl (ks := [2]) (cs := [(-(1 / 2 : ℝ) : ℂ)]) (a := -2) rfl
    (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by rw [hnh]; norm_num))
  have ht4 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [2, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re)
      ((mvPolylog [1, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]).re / y) y := by
    simpa [neg_one_mul] using hd_re_succ (k₁ := 1) le_rfl (ks := [2]) (cs := [(-1 : ℂ)]) (a := -1)
      rfl (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have ht5 := hd_re_succ (k₁ := 2) (by omega) (ks := [1]) (cs := [(-(1 / 2 : ℝ) : ℂ)]) (a := -2)
    rfl (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by rw [hnh]; norm_num))
  have ht6 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [3, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      ((mvPolylog [2, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re / y) y := by
    simpa [neg_one_mul] using hd_re_succ (k₁ := 2) (by omega) (ks := [1]) (cs := [(2 : ℂ)])
      (a := -1) rfl (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have ht7 : HasDerivAt (fun t : ℝ ↦ (mvPolylog [3, 1] [(t : ℂ), (-2 : ℂ)]).re)
      ((mvPolylog [2, 1] [(y : ℂ), (-2 : ℂ)]).re / y) y := by
    simpa [one_mul] using hd_re_succ (k₁ := 2) (by omega) (ks := [1]) (cs := [(-2 : ℂ)]) (a := 1)
      rfl (by simp) hy_ne (hdom_c2 hy0.le hy1 (by norm_num) (by norm_num))
  have ht8 : HasDerivAt
      (fun t : ℝ ↦ (mvPolylog [1, 1, 2] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re)
      ((-1 : ℝ) / (1 - (-1) * y) *
        (mvPolylog [1, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re) y := by
    simpa [neg_one_mul, show (-1 : ℝ) * 2 * y = -2 * y by ring] using
      hd_re_one_cons (k₂ := 1) (ks := [2]) (a := -1) (b := 2) (c₂ := (2 : ℂ))
        (cs := [(-(1 / 2 : ℝ) : ℂ)]) (by push_cast; rfl) rfl le_rfl (by simp)
        (hdom_c3 hy0.le hy1 (by norm_num) (by norm_num) (by rw [hnh]; norm_num))
  have ht9 : HasDerivAt
      (fun t : ℝ ↦ (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]).re)
      ((-1 : ℝ) / (1 - (-1) * y) * (mvPolylog [2, 1] [(y : ℂ), (-2 : ℂ)]).re) y := by
    simpa [neg_one_mul, show (-1 : ℝ) * (-1) * y = y by ring] using
      hd_re_one_cons (k₂ := 2) (ks := [1]) (a := -1) (b := -1) (c₂ := (-1 : ℂ)) (cs := [(-2 : ℂ)])
        (by push_cast; rfl) rfl (by omega) (by simp)
        (hdom_c3 hy0.le hy1 (by norm_num) (by norm_num) (by norm_num))
  have ht10 : HasDerivAt
      (fun t : ℝ ↦ (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re)
      ((-1 : ℝ) / (1 - (-1) * y) *
        (mvPolylog [2, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re) y := by
    simpa [neg_one_mul, show (-1 : ℝ) * 2 * y = -2 * y by ring] using
      hd_re_one_cons (k₂ := 2) (ks := [1]) (a := -1) (b := 2) (c₂ := (2 : ℂ))
        (cs := [(-(1 / 2 : ℝ) : ℂ)]) (by push_cast; rfl) rfl (by omega) (by simp)
        (hdom_c3 hy0.le hy1 (by norm_num) (by norm_num) (by rw [hnh]; norm_num))
  have hfun : charltonC4 = fun t : ℝ ↦
      (mvPolylog [4] [((-2 * t : ℝ) : ℂ)]).re - (mvPolylog [4] [(t : ℂ)]).re +
        (mvPolylog [2, 2] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re -
        (mvPolylog [2, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re +
        (mvPolylog [3, 1] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
        (mvPolylog [3, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re +
        (mvPolylog [3, 1] [(t : ℂ), (-2 : ℂ)]).re +
        (mvPolylog [1, 1, 2] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
        (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]).re +
        (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re :=
    funext fun t ↦ by simp [charltonC4]
  rw [hfun]
  refine (((((((((ht1.sub ht2).add ht3).sub ht4).add ht5).add ht6).add ht7).add ht8).add
    ht9).add ht10).congr_deriv ?_
  have hw3 := mvPolylog_weight3_sum_eq_mul hy0 hy1
  rw [Complex.add_re, Complex.add_re] at hw3
  simp only [charltonC3, Complex.add_re, Complex.sub_re]
  set A := (mvPolylog [1, 2] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re
  set B := (mvPolylog [2, 1] [((-2 * y : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re
  set C := (mvPolylog [2, 1] [(y : ℂ), (-2 : ℂ)]).re
  set u1 := (mvPolylog [3] [((-2 * y : ℝ) : ℂ)]).re
  set u2 := (mvPolylog [3] [(y : ℂ)]).re
  set u3 := (mvPolylog [1, 2] [((-y : ℝ) : ℂ), (-1 : ℂ)]).re
  set u4 := (mvPolylog [2, 1] [((-y : ℝ) : ℂ), (2 : ℂ)]).re
  rw [show 1 - (-1 : ℝ) * y = 1 + y by ring, ← hw3]
  field_simp [hy_ne, h1y]; ring

private lemma continuousOn_charltonC2 : ContinuousOn charltonC2 (Ico 0 (1 / 2)) := by
  have hc1 := cont_c1 2 (a := -2) (by norm_num)
  have hc2 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [1, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c2 1 1 le_rfl (a := -1) (c₂ := (2 : ℂ))
      (by norm_num) (by norm_num)
  have hfun : charltonC2 = fun t : ℝ ↦ (mvPolylog [2] [((-2 * t : ℝ) : ℂ)]).re +
      (mvPolylog [1, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re := funext fun t ↦ by simp [charltonC2]
  rw [hfun]; exact hc1.add hc2

private lemma continuousOn_charltonC3 : ContinuousOn charltonC3 (Ico 0 (1 / 2)) := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [3] [(t : ℂ)]).re) (Ico 0 (1 / 2)) := by
    simpa [one_mul] using cont_c1 3 (a := 1) (by norm_num)
  have hc2 := cont_c1 3 (a := -2) (by norm_num)
  have hc3 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [1, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c2 1 2 (by omega) (a := -1) (c₂ := (-1 : ℂ))
      (by norm_num) (by norm_num)
  have hc4 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [2, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c2 2 1 le_rfl (a := -1) (c₂ := (2 : ℂ))
      (by norm_num) (by norm_num)
  have hfun : charltonC3 = fun t : ℝ ↦ (mvPolylog [3] [(t : ℂ)]).re -
      (mvPolylog [3] [((-2 * t : ℝ) : ℂ)]).re +
      (mvPolylog [1, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re -
      (mvPolylog [2, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re := funext fun t ↦ by simp [charltonC3]
  rw [hfun]; exact ((hc1.sub hc2).add hc3).sub hc4

private lemma continuousOn_charltonC4 : ContinuousOn charltonC4 (Ico 0 (1 / 2)) := by
  have hnh : ‖(-(1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := norm_neg_half
  have hc1 := cont_c1 4 (a := -2) (by norm_num)
  have hc2 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [4] [(t : ℂ)]).re) (Ico 0 (1 / 2)) := by
    simpa [one_mul] using cont_c1 4 (a := 1) (by norm_num)
  have hc3 := cont_c2 2 2 (by omega) (a := -2) (c₂ := (-(1 / 2 : ℝ) : ℂ))
    (by norm_num) (by rw [hnh]; norm_num)
  have hc4 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [2, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c2 2 2 (by omega) (a := -1) (c₂ := (-1 : ℂ))
      (by norm_num) (by norm_num)
  have hc5 := cont_c2 3 1 le_rfl (a := -2) (c₂ := (-(1 / 2 : ℝ) : ℂ))
    (by norm_num) (by rw [hnh]; norm_num)
  have hc6 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [3, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c2 3 1 le_rfl (a := -1) (c₂ := (2 : ℂ))
      (by norm_num) (by norm_num)
  have hc7 : ContinuousOn (fun t : ℝ ↦ (mvPolylog [3, 1] [(t : ℂ), (-2 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [one_mul] using cont_c2 3 1 le_rfl (a := 1) (c₂ := (-2 : ℂ))
      (by norm_num) (by norm_num)
  have hc8 : ContinuousOn
      (fun t : ℝ ↦ (mvPolylog [1, 1, 2] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c3 1 1 2 le_rfl (by omega) (a := -1) (c₂ := (2 : ℂ))
      (c₃ := (-(1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num) (by rw [hnh]; norm_num)
  have hc9 : ContinuousOn
      (fun t : ℝ ↦ (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c3 1 2 1 (by omega) le_rfl (a := -1) (c₂ := (-1 : ℂ))
      (c₃ := (-2 : ℂ)) (by norm_num) (by norm_num) (by norm_num)
  have hc10 : ContinuousOn
      (fun t : ℝ ↦ (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re)
      (Ico 0 (1 / 2)) := by
    simpa [neg_one_mul] using cont_c3 1 2 1 (by omega) le_rfl (a := -1) (c₂ := (2 : ℂ))
      (c₃ := (-(1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num) (by rw [hnh]; norm_num)
  have hfun : charltonC4 = fun t : ℝ ↦
      (mvPolylog [4] [((-2 * t : ℝ) : ℂ)]).re - (mvPolylog [4] [(t : ℂ)]).re +
        (mvPolylog [2, 2] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re -
        (mvPolylog [2, 2] [((-t : ℝ) : ℂ), (-1 : ℂ)]).re +
        (mvPolylog [3, 1] [((-2 * t : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
        (mvPolylog [3, 1] [((-t : ℝ) : ℂ), (2 : ℂ)]).re +
        (mvPolylog [3, 1] [(t : ℂ), (-2 : ℂ)]).re +
        (mvPolylog [1, 1, 2] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re +
        (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (-1 : ℂ), (-2 : ℂ)]).re +
        (mvPolylog [1, 2, 1] [((-t : ℝ) : ℂ), (2 : ℂ), (-(1 / 2 : ℝ) : ℂ)]).re :=
    funext fun t ↦ by simp [charltonC4]
  rw [hfun]
  exact (((((((((hc1.sub hc2).add hc3).sub hc4).add hc5).add hc6).add hc7).add hc8).add hc9).add
    hc10)

private lemma abs_charltonC2_le {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    |charltonC2 y| ≤ 2 * y := by
  have h0 : charltonC2 0 = 0 := by simp [charltonC2]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope charltonC2 hy0
    (continuousOn_charltonC2.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hy1⟩)
    (fun t ht ↦
      (hasDerivAt_charltonC2 ht.1 (ht.2.trans hy1)).differentiableAt.differentiableWithinAt)
  rw [h0, sub_zero, sub_zero, (hasDerivAt_charltonC2 hc.1 (hc.2.trans hy1)).deriv] at hslope
  have hval : charltonC2 y = y * (-Real.log (1 + 2 * c) / (c * (1 + c))) := by
    field_simp [hy0.ne'] at hslope ⊢; linarith
  have hc0 : 0 < c := hc.1
  have hlog0 : 0 ≤ Real.log (1 + 2 * c) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + 2 * c) ≤ 2 * c := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * c)]
  have hderiv_le : |-Real.log (1 + 2 * c) / (c * (1 + c))| ≤ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg hlog0, abs_of_pos (by positivity : 0 < c * (1 + c)),
      div_le_iff₀ (by positivity : 0 < c * (1 + c))]
    nlinarith
  rw [hval, abs_mul, abs_of_pos hy0]; nlinarith

private lemma abs_charltonC3_le {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    |charltonC3 y| ≤ 4 * y := by
  have h0 : charltonC3 0 = 0 := by simp [charltonC3]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope charltonC3 hy0
    (continuousOn_charltonC3.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hy1⟩)
    (fun t ht ↦
      (hasDerivAt_charltonC3 ht.1 (ht.2.trans hy1)).differentiableAt.differentiableWithinAt)
  rw [h0, sub_zero, sub_zero, (hasDerivAt_charltonC3 hc.1 (hc.2.trans hy1)).deriv] at hslope
  have hval : charltonC3 y = y * (polylog 2 c / (c * (1 + c)) - charltonC2 c / c) := by
    field_simp [hy0.ne'] at hslope ⊢; linarith
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 / 2 := hc.2.trans hy1
  have hli : |polylog 2 c| ≤ 2 * c := by
    have h := abs_polylog_le_two_mul_abs (k := 2) (x := c) (by rw [abs_of_pos hc0]; exact hc1.le)
    rwa [abs_of_pos hc0] at h
  have h1 : |polylog 2 c / (c * (1 + c))| ≤ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < c * (1 + c)),
      div_le_iff₀ (by positivity : 0 < c * (1 + c))]
    nlinarith
  have h2 : |charltonC2 c / c| ≤ 2 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    exact abs_charltonC2_le hc0 hc1
  have hderiv_le : |polylog 2 c / (c * (1 + c)) - charltonC2 c / c| ≤ 4 :=
    (abs_sub _ _).trans (by linarith)
  rw [hval, abs_mul, abs_of_pos hy0]; nlinarith

/-- **Charlton's multiple polylogarithm expansion of $H_4(y)$** (with the repaired seventh term
$+\mathrm{Li}_{3,1}(y, -2)$ in `charltonC4`): for every $y \in (0, 1/2)$,
$H_4(y) = \frac{1}{2} C_2(y) \log^2 y + C_3(y) \log y + C_4(y)$. -/
theorem weightFourH4_eq_charlton {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    weightFourH4 y = (1 / 2 : ℝ) * charltonC2 y * Real.log y ^ 2 +
      charltonC3 y * Real.log y + charltonC4 y := by
  let D : ℝ → ℝ := fun t ↦
    weightFourH4 t - ((1 / 2 : ℝ) * charltonC2 t * Real.log t ^ 2 +
      charltonC3 t * Real.log t + charltonC4 t)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt D 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have h12t : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    have hlog := Real.hasDerivAt_log ht0
    have hrhs := ((((hasDerivAt_charltonC2 ht.1 ht.2).const_mul (1 / 2 : ℝ)).mul
      (hlog.pow 2)).add ((hasDerivAt_charltonC3 ht.1 ht.2).mul hlog)).add
      (hasDerivAt_charltonC4 ht.1 ht.2)
    refine ((hasDerivAt_weightFourH4 ht.1 ht.2).sub hrhs).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    rw [weightFourH4Integrand, Real.log_div ht0 h12t, pow_one]
    field_simp [ht0, h1t]; ring
  have hconst : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), D t = D y := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hderiv u hu).deriv) ht ⟨hy0, hy1⟩
  have hlim_const : Tendsto D (𝓝[>] 0) (𝓝 (D y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hconst t ht).symm
  have hlimC2 :
      Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * charltonC2 t * Real.log t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_mul_abs_log_pow_nhdsGT_zero 2)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    have h2 := abs_charltonC2_le ht.1 ht.2
    nlinarith [pow_nonneg (abs_nonneg (Real.log t)) 2]
  have hlimC3 : Tendsto (fun t : ℝ ↦ charltonC3 t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ 4 * (t * |Real.log t| ^ 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_mul_abs_log_pow_nhdsGT_zero 1).const_mul 4
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    have h3 := abs_charltonC3_le ht.1 ht.2
    nlinarith [abs_nonneg (Real.log t)]
  have hlimC4 : Tendsto charltonC4 (𝓝[>] 0) (𝓝 0) := by
    have hc0 := (continuousOn_charltonC4 0 ⟨le_rfl, by norm_num⟩).tendsto
    have h0 : charltonC4 0 = 0 := by simp [charltonC4]
    rw [h0] at hc0
    refine hc0.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact ⟨ht.1.le, ht.2⟩
  have hlim_zero : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_weightFourH4_nhdsGT_zero.sub ((hlimC2.add hlimC3).add hlimC4)
    simpa only [sub_zero, add_zero] using h
  have hDy : D y = 0 := tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [D] at hDy; linarith

/-- Counterexample showing that replacing the seventh term $+\mathrm{Li}_{3,1}(y, -2)$ in
`charltonC4` by $+\mathrm{Li}_{3,1}(y, 2)$ (`charltonC4Source`) strictly increases the expansion
by at least $y^2 / 2$, so the resulting formula fails for every $y \in (0, 1/2)$. -/
theorem errata_C4_counterexample {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    weightFourH4 y ≠ (1 / 2 : ℝ) * charltonC2 y * Real.log y ^ 2 +
      charltonC3 y * Real.log y + charltonC4Source y := by
  have hpref_pos : ∀ j < ([(y : ℂ), (2 : ℂ)] : List ℂ).length,
      ‖(([(y : ℂ), (2 : ℂ)] : List ℂ).take (j + 1)).prod‖ < 1 := fun j hj ↦ by
    simpa [one_mul] using hdom_c2 (a := 1) (c₂ := (2 : ℂ)) hy0.le hy1 (by norm_num) (by norm_num)
      (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  have hpref_neg : ∀ j < ([(y : ℂ), (-2 : ℂ)] : List ℂ).length,
      ‖(([(y : ℂ), (-2 : ℂ)] : List ℂ).take (j + 1)).prod‖ < 1 := fun j hj ↦ by
    simpa [one_mul] using hdom_c2 (a := 1) (c₂ := (-2 : ℂ)) hy0.le hy1 (by norm_num) (by norm_num)
      (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  have hs1 := summable_mvPolylog_cons_of_norm_prod_take_lt_one (k₁ := 3) (ks := [1])
    (x₁ := (y : ℂ)) (xs := [(2 : ℂ)]) rfl hpref_pos
  have hs2 := summable_mvPolylog_cons_of_norm_prod_take_lt_one (k₁ := 3) (ks := [1])
    (x₁ := (y : ℂ)) (xs := [(-2 : ℂ)]) rfl hpref_neg
  have heq1 := mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (k₁ := 3) (ks := [1])
    (x₁ := (y : ℂ)) (xs := [(2 : ℂ)]) rfl hpref_pos
  have heq2 := mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (k₁ := 3) (ks := [1])
    (x₁ := (y : ℂ)) (xs := [(-2 : ℂ)]) rfl hpref_neg
  have hdiff_def : charltonC4Source y - charltonC4 y =
      (mvPolylog [3, 1] [(y : ℂ), (2 : ℂ)] - mvPolylog [3, 1] [(y : ℂ), (-2 : ℂ)]).re := by
    simp only [charltonC4Source, charltonC4, Complex.add_re, Complex.sub_re]; ring
  let g : ℕ → ℝ := fun n ↦
    (y ^ (n + 1) / (n + 1 : ℝ) ^ 3) * ∑ m ∈ Finset.Icc 1 n, ((2 : ℝ) ^ m - (-2 : ℝ) ^ m) / (m : ℝ)
  have hterm_re : ∀ n : ℕ,
      (((y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(2 : ℂ)]) -
        ((y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(-2 : ℂ)])).re = g n := by
    intro n
    rw [mvHarmonicSum_singleton, mvHarmonicSum_singleton, ← mul_sub, ← Finset.sum_sub_distrib]
    have hc : (y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 = ((y ^ (n + 1) / (n + 1 : ℝ) ^ 3 : ℝ) : ℂ) := by
      push_cast; rfl
    have hsum_c : (∑ m ∈ Finset.Icc 1 n,
        ((2 : ℂ) ^ m / (m : ℂ) ^ 1 - (-2 : ℂ) ^ m / (m : ℂ) ^ 1)) =
        ((∑ m ∈ Finset.Icc 1 n, ((2 : ℝ) ^ m - (-2 : ℝ) ^ m) / (m : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_one, ← sub_div]; push_cast; rfl
    rw [hc, hsum_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hs_diff : Summable g := (Complex.reCLM.summable (hs1.sub hs2)).congr hterm_re
  have htsum_diff : charltonC4Source y - charltonC4 y = ∑' n : ℕ, g n := by
    rw [hdiff_def, heq1, heq2, ← hs1.tsum_sub hs2,
      show (∑' n : ℕ, ((y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(2 : ℂ)] -
        (y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(-2 : ℂ)])).re =
        ∑' n : ℕ, ((y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(2 : ℂ)] -
        (y : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 3 * mvHarmonicSum n [1] [(-2 : ℂ)]).re from
        Complex.reCLM.map_tsum (hs1.sub hs2)]
    exact tsum_congr hterm_re
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
    have hpow : (-2 : ℝ) ^ m ≤ (2 : ℝ) ^ m := by
      calc (-2 : ℝ) ^ m ≤ |(-2 : ℝ) ^ m| := le_abs_self _
        _ = (2 : ℝ) ^ m := by rw [abs_pow]; norm_num
    exact div_nonneg (sub_nonneg.mpr hpow) (Nat.cast_nonneg m)
  have hpos : 0 < charltonC4Source y - charltonC4 y := by
    rw [htsum_diff]
    calc (0 : ℝ) < y ^ 2 / 2 := by positivity
      _ = g 1 := by dsimp only [g]; norm_num; ring
      _ ≤ ∑' n : ℕ, g n := hs_diff.le_tsum 1 fun n _ ↦ hg_nonneg n
  rw [weightFourH4_eq_charlton hy0 hy1]
  linarith

/-- Concrete counterexample at $y = 1/4 \in (0, 1/2)$ showing that the seventh term
$+\mathrm{Li}_{3,1}(y, 2)$ in `charltonC4Source` disagrees with $H_4(1/4)$. -/
theorem errata_C4_counterexample_one_fourth :
    weightFourH4 (1 / 4) ≠ (1 / 2 : ℝ) * charltonC2 (1 / 4) * Real.log (1 / 4) ^ 2 +
      charltonC3 (1 / 4) * Real.log (1 / 4) + charltonC4Source (1 / 4) :=
  errata_C4_counterexample (by norm_num) (by norm_num)

end CharltonExpansion

end Papers.arxiv_2305_00563
