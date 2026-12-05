module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, "Hanging cables and
   spider threads", arXiv:2302.09054 (v1), https://arxiv.org/abs/2302.09054v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09054.NewtonConvex
public import Papers.arxiv_2302_09054.SymmetricCatenary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inelastic Hanging Cable with Endpoints at Different Heights

Formalizes the boundary-value parameter equations, algebraic decoupling of the shape parameter
$\lambda$, monotonicity and convexity analysis of the horizontal shift equation for $x_{\min}$,
global convergence of Newton's method from the midpoint $(A + B)/2$, existence and uniqueness
of the asymmetric catenary parameter triple $(\lambda, x_{\min}, y_{\min})$, concrete examples
including $x_{\min} < A$ and Figure 6, and taut-cable asymptotics as
$L \to \sqrt{(B - A)^2 + (K - H)^2}^+$.

## Main declarations

- `Papers.arxiv_2302_09054.asymmetric_catenary_system_iff`: equivalence between the endpoint and
  arc-length conditions and the coupled hyperbolic equations for $(\lambda, x_{\min}, y_{\min})$.
- `Papers.arxiv_2302_09054.decouple_cosh_sinh_sq`,
  `Papers.arxiv_2302_09054.asymmetric_lambda_eq_of_coupled`, and
  `Papers.arxiv_2302_09054.asymmetric_lambda_sinh_iff`: algebraic elimination of $x_{\min}$
  reducing $\lambda$ to the symmetric shape equation with effective length
  $\sqrt{L^2 - (K - H)^2}$.
- `Papers.arxiv_2302_09054.existsUnique_pos_asymmetric_lambda` and
  `Papers.arxiv_2302_09054.tendsto_newtonIter_asymmetric_xi`: unique positive $\lambda$ and
  strictly decreasing Newton convergence for $\xi = (B - A)/(2\lambda)$.
- `Papers.arxiv_2302_09054.horizontalShiftFn`,
  `Papers.arxiv_2302_09054.existsUnique_horizontalShiftFn_root`,
  `Papers.arxiv_2302_09054.horizontalShiftFn_root_le_midpoint`,
  `Papers.arxiv_2302_09054.second_deriv_horizontalShiftFn_pos`, and
  `Papers.arxiv_2302_09054.tendsto_newtonIter_horizontalShiftFn`: strict decrease, asymptotic
  limits, unique root $x_{\min} \le (A + B)/2$, strict convexity on $(-\infty, (A + B)/2)$, and
  Newton convergence from $(A + B)/2$.
- `Papers.arxiv_2302_09054.existsUnique_asymmetric_catenary`,
  `Papers.arxiv_2302_09054.asymmetric_catenary_xMin_le_midpoint`,
  `Papers.arxiv_2302_09054.exists_asymmetric_catenary_xMin_lt_left`, and
  `Papers.arxiv_2302_09054.asymmetric_catenary_fig6_witness`: existence and uniqueness of the
  asymmetric catenary parameter triple $(\lambda, x_{\min}, y_{\min})$, bound
  $x_{\min} \le (A + B)/2$ for $H \le K$, witness with $x_{\min} < A$, and Figure 6 witness.
- `Papers.arxiv_2302_09054.tendsto_asymmetric_xi_and_lambda_as_length_tendsto_dist` and
  `Papers.arxiv_2302_09054.tendsto_asymmetric_lambda_as_length_tendsto_dist`: taut-cable limits
  $\xi \to 0^+$ and $\lambda \to +\infty$ as $L \to \sqrt{(B - A)^2 + (K - H)^2}^+$.

## Source correspondence

- `hanging_chains.tex`, Section 3.1--3.6
  (, lines 407--612): ,
  , , ,
  , ,
  , Proposition 2,
  and Figures 5 and 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09054

open Filter Topology

/-! ### Coupled boundary-value equations for asymmetric endpoints -/

/-- For endpoints $(A, H)$ and $(B, K)$ with $\lambda > 0$, the catenary passes through both
endpoints and has signed arc length $L$ from $A$ to $B$ if and only if
$(\lambda, x_{\min}, y_{\min})$ solves the coupled hyperbolic difference system together with the
vertical offset formula $y_{\min} = K - \lambda \cosh((B - x_{\min})/\lambda) + \lambda$. -/
theorem asymmetric_catenary_system_iff {A B H K L lam x_min y_min : ℝ}
    (hlam : 0 < lam) :
    (catenaryCurve lam x_min y_min A = H ∧
        catenaryCurve lam x_min y_min B = K ∧
        ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) x) ^ 2) = L) ↔
      (Real.cosh ((B - x_min) / lam) - Real.cosh ((A - x_min) / lam) = (K - H) / lam ∧
        Real.sinh ((B - x_min) / lam) - Real.sinh ((A - x_min) / lam) = L / lam ∧
        y_min = K - lam * Real.cosh ((B - x_min) / lam) + lam) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [catenaryCurve_arcLength hlam]
  constructor
  · rintro ⟨hA, hB, hlen⟩
    have hy : y_min = K - lam * Real.cosh ((B - x_min) / lam) + lam := by
      simp only [catenaryCurve_def] at hB
      linarith
    have hcosh : Real.cosh ((B - x_min) / lam) - Real.cosh ((A - x_min) / lam) = (K - H) / lam := by
      simp only [catenaryCurve_def] at hA hB
      exact (eq_div_iff hlam_ne).mpr (by linarith)
    have hsinh : Real.sinh ((B - x_min) / lam) - Real.sinh ((A - x_min) / lam) = L / lam :=
      (eq_div_iff hlam_ne).mpr (by linarith)
    exact ⟨hcosh, hsinh, hy⟩
  · rintro ⟨hcosh, hsinh, hy⟩
    have hcosh_mul : lam * (Real.cosh ((B - x_min) / lam) - Real.cosh ((A - x_min) / lam)) =
        K - H := by
      have h1 := (eq_div_iff hlam_ne).mp hcosh
      linarith
    have hsinh_mul : lam * (Real.sinh ((B - x_min) / lam) - Real.sinh ((A - x_min) / lam)) = L := by
      have h1 := (eq_div_iff hlam_ne).mp hsinh
      linarith
    refine ⟨?_, ?_, hsinh_mul⟩
    · simp only [catenaryCurve_def, hy]
      linarith
    · simp only [catenaryCurve_def, hy]
      ring

/-! ### Algebraic decoupling for the shape parameter -/

/-- Hyperbolic difference-of-squares identity: if $\cosh u - \cosh v = d$ and
$\sinh u - \sinh v = s$, then $2(\cosh(u - v) - 1) = s^2 - d^2$. -/
theorem decouple_cosh_sinh_sq {u v d s : ℝ}
    (hd : Real.cosh u - Real.cosh v = d) (hs : Real.sinh u - Real.sinh v = s) :
    2 * (Real.cosh (u - v) - 1) = s ^ 2 - d ^ 2 := by
  rw [← hs, ← hd, Real.cosh_sub]
  have hu : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hv : Real.cosh v ^ 2 - Real.sinh v ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq v
  linear_combination hu + hv

/-- Eliminating $x_{\min}$ from the coupled hyperbolic equations for $(\lambda, x_{\min})$ yields
the decoupled equation $\cosh((B - A)/\lambda) - 1 = (L^2 - (K - H)^2) / (2\lambda^2)$. -/
theorem asymmetric_lambda_eq_of_coupled {A B H K L lam x_min : ℝ}
    (hlam : 0 < lam)
    (hcosh : Real.cosh ((B - x_min) / lam) - Real.cosh ((A - x_min) / lam) = (K - H) / lam)
    (hsinh : Real.sinh ((B - x_min) / lam) - Real.sinh ((A - x_min) / lam) = L / lam) :
    Real.cosh ((B - A) / lam) - 1 = (L ^ 2 - (K - H) ^ 2) / (2 * lam ^ 2) := by
  have hdec := decouple_cosh_sinh_sq hcosh hsinh
  have hdiff : (B - x_min) / lam - (A - x_min) / lam = (B - A) / lam := by ring
  rw [hdiff] at hdec
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hrhs : ((L / lam) ^ 2 - ((K - H) / lam) ^ 2) / 2 =
      (L ^ 2 - (K - H) ^ 2) / (2 * lam ^ 2) := by
    field_simp [hlam_ne]
  linarith

/-- If the cable length $L$ strictly exceeds the Euclidean chord distance
$\sqrt{(B - A)^2 + (K - H)^2}$ with $A < B$, then the effective horizontal length
$\sqrt{L^2 - (K - H)^2}$ strictly exceeds the horizontal span $B - A$. -/
theorem span_lt_sqrt_length_sq_sub_height_sq {A B H K L : ℝ}
    (hAB : A < B) (hL : Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L) :
    B - A < Real.sqrt (L ^ 2 - (K - H) ^ 2) := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hdist_nonneg : 0 ≤ Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) := Real.sqrt_nonneg _
  have hL_pos : 0 < L := hdist_nonneg.trans_lt hL
  have hsq : (B - A) ^ 2 + (K - H) ^ 2 < L ^ 2 := by
    calc (B - A) ^ 2 + (K - H) ^ 2
        = (Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < L ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg hdist_nonneg, abs_of_pos hL_pos]
          exact hL)
  calc B - A = Real.sqrt ((B - A) ^ 2) := (Real.sqrt_sq hBA.le).symm
    _ < Real.sqrt (L ^ 2 - (K - H) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private lemma cosh_two_mul_sub_one (u : ℝ) :
    Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
  have h1 : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := by
    rw [two_mul, Real.cosh_add, sq, sq]
  have h2 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  linarith

/-- Under $A < B$, $\lambda > 0$, and $L > \sqrt{(B - A)^2 + (K - H)^2}$, the decoupled
hyperbolic-cosine equation for $\lambda$ is equivalent to the symmetric-type half-angle equation
$\sinh((B - A)/(2\lambda)) = \sqrt{L^2 - (K - H)^2} / (2\lambda)$. -/
theorem asymmetric_lambda_sinh_iff {A B H K L lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam)
    (hL : Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L) :
    (Real.cosh ((B - A) / lam) - 1 = (L ^ 2 - (K - H) ^ 2) / (2 * lam ^ 2)) ↔
      Real.sinh ((B - A) / (2 * lam)) = Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hdist_nonneg : 0 ≤ Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) := Real.sqrt_nonneg _
  have hL_pos : 0 < L := hdist_nonneg.trans_lt hL
  have hrad_nonneg : 0 ≤ L ^ 2 - (K - H) ^ 2 := by
    have hsq : (B - A) ^ 2 + (K - H) ^ 2 < L ^ 2 := by
      calc (B - A) ^ 2 + (K - H) ^ 2
          = (Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < L ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_nonneg hdist_nonneg, abs_of_pos hL_pos]
            exact hL)
    linarith [sq_nonneg (B - A)]
  have harg : (B - A) / lam = 2 * ((B - A) / (2 * lam)) := by ring
  rw [harg, cosh_two_mul_sub_one]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hrhs_sq : (L ^ 2 - (K - H) ^ 2) / (2 * lam ^ 2) =
      2 * (Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hrad_nonneg]
    field_simp [hlam_ne]
  rw [hrhs_sq]
  have hsinh_nonneg : 0 ≤ Real.sinh ((B - A) / (2 * lam)) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hquot_nonneg : 0 ≤ Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) := by positivity
  constructor
  · intro h2sq
    have hsq : Real.sinh ((B - A) / (2 * lam)) ^ 2 =
        (Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam)) ^ 2 := by linarith
    nlinarith
  · intro heq
    rw [heq]

/-- Equivalence between the half-angle equation for the asymmetric shape parameter $\lambda$ and
the dimensionless residual equation `xiResidual A B (√(L² - (K - H)²)) ((B - A)/(2λ)) = 0`. -/
theorem asymmetric_lambda_sinh_iff_xiResidual {A B H K L lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    Real.sinh ((B - A) / (2 * lam)) = Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) ↔
      xiResidual A B (Real.sqrt (L ^ 2 - (K - H) ^ 2)) ((B - A) / (2 * lam)) = 0 := by
  have hBA : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
  rw [xiResidual_apply, sub_eq_zero]
  have hprod : (Real.sqrt (L ^ 2 - (K - H) ^ 2) / (B - A)) * ((B - A) / (2 * lam)) =
      Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) := by
    field_simp [hBA, hlam.ne']
  rw [hprod]

/-- Existence and uniqueness of a positive shape parameter $\lambda > 0$ solving
$\sinh((B - A)/(2\lambda)) = \sqrt{L^2 - (K - H)^2} / (2\lambda)$ for a sagging asymmetric
cable with $A < B$ and $L > \sqrt{(B - A)^2 + (K - H)^2}$. -/
theorem existsUnique_pos_asymmetric_lambda {A B H K L : ℝ}
    (hAB : A < B) (hL : Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L) :
    ∃! lam, 0 < lam ∧
      Real.sinh ((B - A) / (2 * lam)) = Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) :=
  existsUnique_pos_symmetric_lambda hAB (span_lt_sqrt_length_sq_sub_height_sq hAB hL)

/-- Monotone Newton convergence for the asymmetric dimensionless equation
$\sinh \xi - \frac{\sqrt{L^2 - (K - H)^2}}{B - A}\xi = 0$ starting from the initial guess
$\xi_0 = \sqrt{6 \sqrt{L^2 - (K - H)^2} / (B - A)}$. -/
theorem tendsto_newtonIter_asymmetric_xi {A B H K L xi_star : ℝ}
    (hAB : A < B) (hL : Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L)
    (hxi_pos : 0 < xi_star)
    (hxi_root : xiResidual A B (Real.sqrt (L ^ 2 - (K - H) ^ 2)) xi_star = 0) :
    StrictAnti (newtonIter (xiResidual A B (Real.sqrt (L ^ 2 - (K - H) ^ 2)))
        (Real.sqrt (6 * Real.sqrt (L ^ 2 - (K - H) ^ 2) / (B - A)))) ∧
      Tendsto (newtonIter (xiResidual A B (Real.sqrt (L ^ 2 - (K - H) ^ 2)))
          (Real.sqrt (6 * Real.sqrt (L ^ 2 - (K - H) ^ 2) / (B - A))))
        atTop (𝓝 xi_star) :=
  tendsto_newtonIter_xiResidual hAB (span_lt_sqrt_length_sq_sub_height_sq hAB hL) hxi_pos hxi_root

/-! ### Horizontal shift function $g(x)$ for finding $x_{\min}$ -/

/-- The residual function $g(x) = \cosh((B - x)/\lambda) - \cosh((A - x)/\lambda) - (K - H)/\lambda$
whose unique zero determines the horizontal vertex coordinate $x_{\min}$. -/
@[expose] public noncomputable def horizontalShiftFn (A B H K lam x : ℝ) : ℝ :=
  Real.cosh ((B - x) / lam) - Real.cosh ((A - x) / lam) - (K - H) / lam

/-- Unfolding lemma for `horizontalShiftFn`. -/
theorem horizontalShiftFn_def (A B H K lam x : ℝ) :
    horizontalShiftFn A B H K lam x =
      Real.cosh ((B - x) / lam) - Real.cosh ((A - x) / lam) - (K - H) / lam :=
  rfl

/-- Evaluation lemma for `horizontalShiftFn`. -/
@[simp]
theorem horizontalShiftFn_apply (A B H K lam x : ℝ) :
    horizontalShiftFn A B H K lam x =
      Real.cosh ((B - x) / lam) - Real.cosh ((A - x) / lam) - (K - H) / lam :=
  rfl

private lemma hasDerivAt_sub_div (c lam x : ℝ) :
    HasDerivAt (fun t ↦ (c - t) / lam) (-(1 / lam)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
    simpa using (hasDerivAt_const x c).fun_sub (hasDerivAt_id x)
  refine (h1.div_const lam).congr_deriv ?_
  ring

/-- First derivative `HasDerivAt` formula for `horizontalShiftFn`. -/
theorem hasDerivAt_horizontalShiftFn (A B H K lam x : ℝ) :
    HasDerivAt (horizontalShiftFn A B H K lam)
      ((1 / lam) * (Real.sinh ((A - x) / lam) - Real.sinh ((B - x) / lam))) x := by
  have hB := (Real.hasDerivAt_cosh ((B - x) / lam)).comp x (hasDerivAt_sub_div B lam x)
  have hA := (Real.hasDerivAt_cosh ((A - x) / lam)).comp x (hasDerivAt_sub_div A lam x)
  have hsub := (hB.sub hA).sub_const ((K - H) / lam)
  refine hsub.congr_deriv ?_
  ring

/-- First derivative $g'(x) = \lambda^{-1}(\sinh((A - x)/\lambda) - \sinh((B - x)/\lambda))$. -/
theorem deriv_horizontalShiftFn (A B H K lam x : ℝ) :
    deriv (horizontalShiftFn A B H K lam) x =
      (1 / lam) * (Real.sinh ((A - x) / lam) - Real.sinh ((B - x) / lam)) :=
  (hasDerivAt_horizontalShiftFn A B H K lam x).deriv

/-- Second derivative `HasDerivAt` formula for `horizontalShiftFn`. -/
theorem hasDerivAt_deriv_horizontalShiftFn (A B H K lam x : ℝ) :
    HasDerivAt (deriv (horizontalShiftFn A B H K lam))
      ((1 / lam ^ 2) * (Real.cosh ((B - x) / lam) - Real.cosh ((A - x) / lam))) x := by
  have hfun : deriv (horizontalShiftFn A B H K lam) =
      fun t ↦ (1 / lam) * (Real.sinh ((A - t) / lam) - Real.sinh ((B - t) / lam)) :=
    funext (deriv_horizontalShiftFn A B H K lam)
  rw [hfun]
  have hA := (Real.hasDerivAt_sinh ((A - x) / lam)).comp x (hasDerivAt_sub_div A lam x)
  have hB := (Real.hasDerivAt_sinh ((B - x) / lam)).comp x (hasDerivAt_sub_div B lam x)
  have hmul := (hA.sub hB).const_mul (1 / lam)
  refine hmul.congr_deriv ?_
  ring

/-- Second derivative $g''(x) = \lambda^{-2}(\cosh((B - x)/\lambda) - \cosh((A - x)/\lambda))$. -/
theorem second_deriv_horizontalShiftFn (A B H K lam x : ℝ) :
    deriv (deriv (horizontalShiftFn A B H K lam)) x =
      (1 / lam ^ 2) * (Real.cosh ((B - x) / lam) - Real.cosh ((A - x) / lam)) :=
  (hasDerivAt_deriv_horizontalShiftFn A B H K lam x).deriv

/-- For $A < B$ and $\lambda > 0$, `horizontalShiftFn A B H K lam` is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_horizontalShiftFn {A B H K lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    StrictAnti (horizontalShiftFn A B H K lam) := by
  refine strictAnti_of_deriv_neg (fun x ↦ ?_)
  rw [deriv_horizontalShiftFn]
  have hlt : (A - x) / lam < (B - x) / lam := div_lt_div_of_pos_right (by linarith) hlam
  have hsinh : Real.sinh ((A - x) / lam) < Real.sinh ((B - x) / lam) :=
    Real.sinh_lt_sinh.mpr hlt
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hlam) (sub_neg.mpr hsinh)

private lemma tendsto_const_sub_div_atBot_atTop {c lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ (c - x) / lam) atBot atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [Iio_mem_atBot (c - b * lam)] with x hx
  simp only [Set.mem_Iio] at hx
  rw [le_div_iff₀ hlam]
  linarith

private lemma tendsto_const_sub_div_atTop_atBot {c lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ (c - x) / lam) atTop atBot := by
  rw [tendsto_atBot]
  intro b
  filter_upwards [Ioi_mem_atTop (c - b * lam)] with x hx
  simp only [Set.mem_Ioi] at hx
  rw [div_le_iff₀ hlam]
  linarith

/-- As $x \to -\infty$, `horizontalShiftFn A B H K lam x` diverges to $+\infty$ when $A < B$ and
$\lambda > 0$. -/
theorem tendsto_horizontalShiftFn_atBot {A B H K lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    Tendsto (horizontalShiftFn A B H K lam) atBot atTop := by
  have hBA_pos : 0 < (B - A) / lam := div_pos (sub_pos.mpr hAB) hlam
  let c : ℝ := (Real.exp ((B - A) / lam) - 1) / 2
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith [Real.one_lt_exp_iff.mpr hBA_pos]
  have hsplit : horizontalShiftFn A B H K lam = fun x ↦
      c * Real.exp ((A - x) / lam) +
        ((Real.exp (-((B - x) / lam)) - Real.exp (-((A - x) / lam))) / 2 - (K - H) / lam) := by
    ext x
    simp only [horizontalShiftFn_apply, Real.cosh_eq]
    have hexp : Real.exp ((B - x) / lam) =
        Real.exp ((B - A) / lam) * Real.exp ((A - x) / lam) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [c]
    rw [hexp]
    ring
  rw [hsplit]
  have hA_top := tendsto_const_sub_div_atBot_atTop (c := A) hlam
  have hB_top := tendsto_const_sub_div_atBot_atTop (c := B) hlam
  have hlead : Tendsto (fun x ↦ c * Real.exp ((A - x) / lam)) atBot atTop :=
    (Real.tendsto_exp_atTop.comp hA_top).const_mul_atTop hc_pos
  have htailB : Tendsto (fun x ↦ Real.exp (-((B - x) / lam))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hB_top)
  have htailA : Tendsto (fun x ↦ Real.exp (-((A - x) / lam))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA_top)
  have htail : Tendsto
      (fun x ↦ (Real.exp (-((B - x) / lam)) - Real.exp (-((A - x) / lam))) / 2 - (K - H) / lam)
      atBot (𝓝 (-((K - H) / lam))) := by
    simpa using ((htailB.sub htailA).div_const 2).sub_const ((K - H) / lam)
  rw [tendsto_atTop]
  intro M
  have hev_tail : ∀ᶠ x in atBot,
      -((K - H) / lam) - 1 ≤
        (Real.exp (-((B - x) / lam)) - Real.exp (-((A - x) / lam))) / 2 - (K - H) / lam := by
    filter_upwards [htail.eventually (Ioi_mem_nhds (by linarith : -((K - H) / lam) - 1 <
      -((K - H) / lam)))] with x hx
    linarith
  have hev_lead : ∀ᶠ x in atBot,
      M - (-((K - H) / lam) - 1) ≤ c * Real.exp ((A - x) / lam) :=
    (tendsto_atTop.mp hlead) (M - (-((K - H) / lam) - 1))
  filter_upwards [hev_lead, hev_tail] with x h1 h2
  linarith

/-- As $x \to +\infty$, `horizontalShiftFn A B H K lam x` diverges to $-\infty$ when $A < B$ and
$\lambda > 0$. -/
theorem tendsto_horizontalShiftFn_atTop {A B H K lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    Tendsto (horizontalShiftFn A B H K lam) atTop atBot := by
  have hBA_pos : 0 < (B - A) / lam := div_pos (sub_pos.mpr hAB) hlam
  let c : ℝ := (Real.exp ((B - A) / lam) - 1) / 2
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith [Real.one_lt_exp_iff.mpr hBA_pos]
  have hsplit : horizontalShiftFn A B H K lam = fun x ↦
      -(c * Real.exp ((x - B) / lam)) +
        ((Real.exp ((B - x) / lam) - Real.exp ((A - x) / lam)) / 2 - (K - H) / lam) := by
    ext x
    simp only [horizontalShiftFn_apply, Real.cosh_eq]
    have hexp : Real.exp (-((A - x) / lam)) =
        Real.exp ((B - A) / lam) * Real.exp (-((B - x) / lam)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexpB : -((B - x) / lam) = (x - B) / lam := by ring
    dsimp [c]
    rw [hexp, hexpB]
    ring
  rw [hsplit]
  have hBx_bot := tendsto_const_sub_div_atTop_atBot (c := B) hlam
  have hAx_bot := tendsto_const_sub_div_atTop_atBot (c := A) hlam
  have hxB_top : Tendsto (fun x ↦ (x - B) / lam) atTop atTop := by
    have hneg : (fun x ↦ (x - B) / lam) = fun x ↦ -((B - x) / lam) := by
      ext x
      ring
    rw [hneg]
    exact tendsto_neg_atBot_atTop.comp hBx_bot
  have hlead : Tendsto (fun x ↦ -(c * Real.exp ((x - B) / lam))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((Real.tendsto_exp_atTop.comp hxB_top).const_mul_atTop hc_pos)
  have htailB : Tendsto (fun x ↦ Real.exp ((B - x) / lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hBx_bot
  have htailA : Tendsto (fun x ↦ Real.exp ((A - x) / lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hAx_bot
  have htail : Tendsto
      (fun x ↦ (Real.exp ((B - x) / lam) - Real.exp ((A - x) / lam)) / 2 - (K - H) / lam)
      atTop (𝓝 (-((K - H) / lam))) := by
    simpa using ((htailB.sub htailA).div_const 2).sub_const ((K - H) / lam)
  rw [tendsto_atBot]
  intro M
  have hev_tail : ∀ᶠ x in atTop,
      (Real.exp ((B - x) / lam) - Real.exp ((A - x) / lam)) / 2 - (K - H) / lam ≤
        -((K - H) / lam) + 1 := by
    filter_upwards [htail.eventually (Iio_mem_nhds (by linarith : -((K - H) / lam) <
      -((K - H) / lam) + 1))] with x hx
    linarith
  have hev_lead : ∀ᶠ x in atTop,
      -(c * Real.exp ((x - B) / lam)) ≤ M - (-((K - H) / lam) + 1) :=
    (tendsto_atBot.mp hlead) (M - (-((K - H) / lam) + 1))
  filter_upwards [hev_lead, hev_tail] with x h1 h2
  linarith

/-- Existence and uniqueness of the horizontal vertex coordinate $x_{\min} \in \mathbb{R}$
solving `horizontalShiftFn A B H K lam x_min = 0` when $A < B$ and $\lambda > 0$. -/
theorem existsUnique_horizontalShiftFn_root {A B H K lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    ∃! x_min, horizontalShiftFn A B H K lam x_min = 0 := by
  let g := horizontalShiftFn A B H K lam
  have hg_anti : StrictAnti g := strictAnti_horizontalShiftFn hAB hlam
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ Real.cosh ((B - x) / lam)) :=
      Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const lam)
    have h2 : Continuous (fun x ↦ Real.cosh ((A - x) / lam)) :=
      Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const lam)
    exact (h1.sub h2).sub continuous_const
  obtain ⟨x₁, hx₁⟩ := ((tendsto_atTop.mp (tendsto_horizontalShiftFn_atBot hAB hlam)) 1).exists
  obtain ⟨x₂, hx₂⟩ := ((tendsto_atBot.mp (tendsto_horizontalShiftFn_atTop hAB hlam)) (-1)).exists
  have hx₁_pos : 0 < g x₁ := by
    change (1 : ℝ) ≤ g x₁ at hx₁
    linarith
  have hx₂_neg : g x₂ < 0 := by
    change g x₂ ≤ (-1 : ℝ) at hx₂
    linarith
  have hx₁_lt_x₂ : x₁ < x₂ := by
    by_contra hge
    push Not at hge
    have : g x₁ ≤ g x₂ := hg_anti.antitone hge
    linarith
  obtain ⟨x_min, _, hx_min⟩ := intermediate_value_Icc' hx₁_lt_x₂.le hg_cont.continuousOn
    ⟨hx₂_neg.le, hx₁_pos.le⟩
  exact ⟨x_min, hx_min, fun y hy ↦ hg_anti.injective (hy.trans hx_min.symm)⟩

/-- At the midpoint $x = (A + B)/2$, the horizontal shift function evaluates to
`horizontalShiftFn A B H K lam ((A + B)/2) = -(K - H)/\lambda`. -/
theorem horizontalShiftFn_midpoint (A B H K lam : ℝ) :
    horizontalShiftFn A B H K lam ((A + B) / 2) = -((K - H) / lam) := by
  simp only [horizontalShiftFn_apply]
  have hargB : (B - (A + B) / 2) / lam = (B - A) / (2 * lam) := by ring
  have hargA : (A - (A + B) / 2) / lam = -((B - A) / (2 * lam)) := by ring
  rw [hargB, hargA, Real.cosh_neg]
  ring

/-- When $H \le K$ and $\lambda > 0$, `horizontalShiftFn A B H K lam ((A + B)/2) ≤ 0`. -/
theorem horizontalShiftFn_midpoint_nonpos {A B H K lam : ℝ}
    (hHK : H ≤ K) (hlam : 0 < lam) :
    horizontalShiftFn A B H K lam ((A + B) / 2) ≤ 0 := by
  rw [horizontalShiftFn_midpoint]
  have hnonneg : 0 ≤ (K - H) / lam := div_nonneg (sub_nonneg.mpr hHK) hlam.le
  linarith

/-- When $A < B$, $H \le K$, and $\lambda > 0$, the unique root $x_{\min}$ satisfies
$x_{\min} \le (A + B)/2$. -/
theorem horizontalShiftFn_root_le_midpoint {A B H K lam x_min : ℝ}
    (hAB : A < B) (hHK : H ≤ K) (hlam : 0 < lam)
    (hroot : horizontalShiftFn A B H K lam x_min = 0) :
    x_min ≤ (A + B) / 2 := by
  by_contra hgt
  push Not at hgt
  have hlt := strictAnti_horizontalShiftFn (A := A) (B := B) (H := H) (K := K) hAB hlam hgt
  have hmid := horizontalShiftFn_midpoint_nonpos (A := A) (B := B) hHK hlam
  linarith

/-- For $A < B$ and $\lambda > 0$, `horizontalShiftFn A B H K lam` is strictly convex on
$(-\infty, (A + B)/2)$, i.e., $g''(x) > 0$ for every $x < (A + B)/2$. -/
theorem second_deriv_horizontalShiftFn_pos {A B H K lam : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    ∀ x < (A + B) / 2, 0 < deriv (deriv (horizontalShiftFn A B H K lam)) x := by
  intro x hx
  rw [second_deriv_horizontalShiftFn]
  have hBx_pos : 0 < B - x := by linarith
  have habs : |(A - x) / lam| < |(B - x) / lam| := by
    rw [abs_div, abs_div, abs_of_pos hlam, abs_of_pos hBx_pos]
    refine div_lt_div_of_pos_right ?_ hlam
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcosh : Real.cosh ((A - x) / lam) < Real.cosh ((B - x) / lam) :=
    Real.cosh_lt_cosh.mpr habs
  exact mul_pos (one_div_pos.mpr (sq_pos_of_pos hlam)) (sub_pos.mpr hcosh)

/-- Convergence of Newton's method for `horizontalShiftFn A B H K lam` starting at the midpoint
$(A + B)/2$ to the unique root $x_{\min}$ whenever $A < B$, $H \le K$, and $\lambda > 0$. -/
theorem tendsto_newtonIter_horizontalShiftFn {A B H K lam x_min : ℝ}
    (hAB : A < B) (hHK : H ≤ K) (hlam : 0 < lam)
    (hroot : horizontalShiftFn A B H K lam x_min = 0) :
    Tendsto (newtonIter (horizontalShiftFn A B H K lam) ((A + B) / 2)) atTop (𝓝 x_min) := by
  let g := horizontalShiftFn A B H K lam
  have hle : x_min ≤ (A + B) / 2 := horizontalShiftFn_root_le_midpoint hAB hHK hlam hroot
  have hg_diff : DifferentiableOn ℝ g (Set.Iic ((A + B) / 2)) :=
    fun t _ ↦ (hasDerivAt_horizontalShiftFn A B H K lam t).differentiableAt.differentiableWithinAt
  have hg'_diff : DifferentiableOn ℝ (deriv g) (Set.Iic ((A + B) / 2)) :=
    fun t _ ↦
      (hasDerivAt_deriv_horizontalShiftFn A B H K lam t).differentiableAt.differentiableWithinAt
  have hg'_neg : ∀ t ∈ Set.Iic ((A + B) / 2), deriv g t < 0 := by
    intro t _
    rw [deriv_horizontalShiftFn]
    have hlt : (A - t) / lam < (B - t) / lam := div_lt_div_of_pos_right (by linarith) hlam
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hlam) (sub_neg.mpr (Real.sinh_lt_sinh.mpr hlt))
  exact tendsto_newtonIter_of_convex_inflection hle hroot hg_diff hg'_diff hg'_neg
    (fun t ht ↦ second_deriv_horizontalShiftFn_pos hAB hlam t ht)

/-! ### Complete asymmetric catenary existence, uniqueness, examples, and taut-cable limit -/

/-- For $A < B$ and $L > \sqrt{(B - A)^2 + (K - H)^2}$, there exists a unique parameter triple
$(\lambda, x_{\min}, y_{\min})$ with $\lambda > 0$ whose catenary curve passes through $(A, H)$
and $(B, K)$ and has arc length $L$ over $[A, B]$. -/
theorem existsUnique_asymmetric_catenary {A B H K L : ℝ}
    (hAB : A < B)
    (hL : Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L) :
    ∃! p : ℝ × ℝ × ℝ,
      0 < p.1 ∧
      catenaryCurve p.1 p.2.1 p.2.2 A = H ∧
      catenaryCurve p.1 p.2.1 p.2.2 B = K ∧
      ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve p.1 p.2.1 p.2.2) x) ^ 2) = L := by
  have hL_pos : 0 < L := (Real.sqrt_nonneg _).trans_lt hL
  obtain ⟨lam_star, ⟨hlam_star, hlam_sinh⟩, hlam_uniq⟩ :=
    existsUnique_pos_asymmetric_lambda (H := H) (K := K) hAB hL
  obtain ⟨x_star, hx_star_root, hx_star_uniq⟩ :=
    existsUnique_horizontalShiftFn_root (H := H) (K := K) hAB hlam_star
  let y_star : ℝ := K - lam_star * Real.cosh ((B - x_star) / lam_star) + lam_star
  have hcosh_star :
      Real.cosh ((B - x_star) / lam_star) - Real.cosh ((A - x_star) / lam_star) =
        (K - H) / lam_star := by
    have h0 : horizontalShiftFn A B H K lam_star x_star = 0 := hx_star_root
    simp only [horizontalShiftFn_apply] at h0
    linarith
  have hsinh_star :
      Real.sinh ((B - x_star) / lam_star) - Real.sinh ((A - x_star) / lam_star) =
        L / lam_star := by
    let u : ℝ := (B - x_star) / lam_star
    let v : ℝ := (A - x_star) / lam_star
    let s : ℝ := Real.sinh u - Real.sinh v
    have hvu : v < u := div_lt_div_of_pos_right (by linarith) hlam_star
    have hs_pos : 0 < s := sub_pos.mpr (Real.sinh_lt_sinh.mpr hvu)
    have hdec := decouple_cosh_sinh_sq (u := u) (v := v) hcosh_star rfl
    have huv : u - v = (B - A) / lam_star := by
      dsimp [u, v]
      ring
    have hcosh_lam :
        Real.cosh ((B - A) / lam_star) - 1 = (L ^ 2 - (K - H) ^ 2) / (2 * lam_star ^ 2) :=
      (asymmetric_lambda_sinh_iff hAB hlam_star hL).mpr hlam_sinh
    rw [huv, hcosh_lam] at hdec
    have hlam_ne : lam_star ≠ 0 := hlam_star.ne'
    have hs_sq : s ^ 2 = (L / lam_star) ^ 2 := by
      have hmul : 2 * ((L ^ 2 - (K - H) ^ 2) / (2 * lam_star ^ 2)) + ((K - H) / lam_star) ^ 2 =
          (L / lam_star) ^ 2 := by
        field_simp [hlam_ne]
        ring
      linarith
    have hquot_pos : 0 < L / lam_star := div_pos hL_pos hlam_star
    nlinarith
  have hsys : catenaryCurve lam_star x_star y_star A = H ∧
      catenaryCurve lam_star x_star y_star B = K ∧
      ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam_star x_star y_star) x) ^ 2) = L :=
    (asymmetric_catenary_system_iff hlam_star).mpr ⟨hcosh_star, hsinh_star, rfl⟩
  refine ⟨(lam_star, x_star, y_star), ⟨hlam_star, hsys⟩, ?_⟩
  rintro ⟨lam, x_min, y_min⟩ ⟨hlam, hA, hB, hlen⟩
  obtain ⟨hcosh_eq, hsinh_eq, hy_eq⟩ :=
    (asymmetric_catenary_system_iff hlam).mp ⟨hA, hB, hlen⟩
  have hcosh_lam : Real.cosh ((B - A) / lam) - 1 = (L ^ 2 - (K - H) ^ 2) / (2 * lam ^ 2) :=
    asymmetric_lambda_eq_of_coupled hlam hcosh_eq hsinh_eq
  have hsinh_lam : Real.sinh ((B - A) / (2 * lam)) = Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam) :=
    (asymmetric_lambda_sinh_iff hAB hlam hL).mp hcosh_lam
  have hlam_id : lam = lam_star := hlam_uniq lam ⟨hlam, hsinh_lam⟩
  have hx_root : horizontalShiftFn A B H K lam_star x_min = 0 := by
    simp only [horizontalShiftFn_apply]
    rw [← hlam_id]
    linarith
  have hx_id : x_min = x_star := hx_star_uniq x_min hx_root
  have hy_id : y_min = y_star := by
    dsimp [y_star]
    rw [← hlam_id, ← hx_id]
    exact hy_eq
  exact Prod.ext hlam_id (Prod.ext hx_id hy_id)

/-- When $A < B$, $H \le K$, and $\lambda > 0$, any catenary passing through $(A, H)$ and $(B, K)$
has its horizontal vertex coordinate at or to the left of the midpoint: $x_{\min} \le (A + B)/2$. -/
theorem asymmetric_catenary_xMin_le_midpoint {A B H K lam x_min y_min : ℝ}
    (hAB : A < B) (hHK : H ≤ K) (hlam : 0 < lam)
    (hA : catenaryCurve lam x_min y_min A = H)
    (hB : catenaryCurve lam x_min y_min B = K) :
    x_min ≤ (A + B) / 2 := by
  have hroot : horizontalShiftFn A B H K lam x_min = 0 := by
    simp only [catenaryCurve_def] at hA hB
    have hcosh : Real.cosh ((B - x_min) / lam) - Real.cosh ((A - x_min) / lam) =
        (K - H) / lam :=
      (eq_div_iff hlam.ne').mpr (by linarith)
    simp only [horizontalShiftFn_apply]
    linarith
  exact horizontalShiftFn_root_le_midpoint hAB hHK hlam hroot

/-- Existence of an asymmetric sagging catenary with $A < B$ and $H \le K$ whose lowest point
$x_{\min}$ lies strictly to the left of the left support $A$. -/
theorem exists_asymmetric_catenary_xMin_lt_left :
    ∃ A B H K L lam x_min y_min : ℝ,
      A < B ∧ H ≤ K ∧ Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L ∧
      0 < lam ∧ x_min < A ∧
      catenaryCurve lam x_min y_min A = H ∧
      catenaryCurve lam x_min y_min B = K ∧
      ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) x) ^ 2) = L := by
  let H : ℝ := catenaryCurve 1 (-1) 0 0
  let K : ℝ := catenaryCurve 1 (-1) 0 1
  let L : ℝ := Real.sinh 2 - Real.sinh 1
  refine ⟨0, 1, H, K, L, 1, -1, 0, by norm_num, ?_, ?_, by norm_num, by norm_num, rfl, rfl, ?_⟩
  · simp only [H, K, catenaryCurve_def]
    have hcosh : Real.cosh ((0 - (-1 : ℝ)) / 1) ≤ Real.cosh ((1 - (-1 : ℝ)) / 1) :=
      Real.cosh_le_cosh.mpr (by norm_num)
    linarith
  · have hdec := decouple_cosh_sinh_sq (u := (2 : ℝ)) (v := 1) rfl rfl
    have harg : (2 : ℝ) - 1 = 2 * (1 / 2) := by norm_num
    rw [harg, cosh_two_mul_sub_one] at hdec
    have hKH : K - H = Real.cosh 2 - Real.cosh 1 := by
      simp only [H, K, catenaryCurve_def]
      ring
    have hsinh_half : (1 / 2 : ℝ) < Real.sinh (1 / 2) := by
      have hcube := sinh_gt_add_cube_div_six (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hsq : ((1 : ℝ) - 0) ^ 2 + (K - H) ^ 2 < L ^ 2 := by
      have h1 : (1 : ℝ) < 4 * Real.sinh (1 / 2) ^ 2 := by nlinarith
      dsimp [L]
      rw [hKH]
      linarith
    have hL_pos : 0 < L := sub_pos.mpr (Real.sinh_lt_sinh.mpr (by norm_num))
    calc Real.sqrt (((1 : ℝ) - 0) ^ 2 + (K - H) ^ 2)
        < Real.sqrt (L ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = L := Real.sqrt_sq hL_pos.le
  · rw [catenaryCurve_arcLength zero_lt_one]
    have harg1 : (1 - (-1 : ℝ)) / 1 = 2 := by norm_num
    have harg0 : (0 - (-1 : ℝ)) / 1 = 1 := by norm_num
    rw [harg1, harg0]
    dsimp [L]
    ring

/-- Concrete non-vacuity witness for `existsUnique_asymmetric_catenary` using the Figure 6
parameters $A = 2$, $B = 5$, $H = 3$, $K = 7$, and $L = 10$, where the Euclidean chord distance
is $\sqrt{(5 - 2)^2 + (7 - 3)^2} = 5 < 10$. -/
theorem asymmetric_catenary_fig6_witness :
    ∃! p : ℝ × ℝ × ℝ,
      0 < p.1 ∧
      catenaryCurve p.1 p.2.1 p.2.2 2 = 3 ∧
      catenaryCurve p.1 p.2.1 p.2.2 5 = 7 ∧
      ∫ x in (2 : ℝ)..5, Real.sqrt (1 + (deriv (catenaryCurve p.1 p.2.1 p.2.2) x) ^ 2) = 10 := by
  refine existsUnique_asymmetric_catenary (by norm_num) ?_
  have h5 : Real.sqrt (((5 : ℝ) - 2) ^ 2 + ((7 : ℝ) - 3) ^ 2) = 5 := by
    rw [show ((5 : ℝ) - 2) ^ 2 + ((7 : ℝ) - 3) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  linarith

/-- Taut-cable asymptotics for asymmetric endpoints: as $L$ tends to the Euclidean chord distance
$D = \sqrt{(B - A)^2 + (K - H)^2}$ from above, the dimensionless parameter
$\xi(L) = (B - A)/(2\lambda(L))$ tends to $0^+$ and the shape parameter $\lambda(L)$ tends to
$+\infty$. -/
theorem tendsto_asymmetric_xi_and_lambda_as_length_tendsto_dist {A B H K : ℝ} {lam : ℝ → ℝ}
    (hAB : A < B)
    (hlam : ∀ L, Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L →
      0 < lam L ∧
        Real.sinh ((B - A) / (2 * lam L)) =
          Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam L)) :
    Tendsto (fun L ↦ (B - A) / (2 * lam L))
        (𝓝[>] (Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2))) (𝓝[>] 0) ∧
      Tendsto lam (𝓝[>] (Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2))) atTop := by
  let D : ℝ := Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2)
  let L_eff : ℝ → ℝ := fun L ↦ Real.sqrt (L ^ 2 - (K - H) ^ 2)
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hL_eff_tendsto : Tendsto L_eff (𝓝[>] D) (𝓝[>] (B - A)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within L_eff ?_ ?_
    · have hL_nhds : Tendsto (fun L : ℝ ↦ L) (𝓝[>] D) (𝓝 D) :=
        (tendsto_nhdsWithin_iff.mp tendsto_id).1
      have hsq : Tendsto (fun L : ℝ ↦ L ^ 2 - (K - H) ^ 2) (𝓝[>] D) (𝓝 (D ^ 2 - (K - H) ^ 2)) :=
        (hL_nhds.pow 2).sub_const ((K - H) ^ 2)
      have hD_sq : D ^ 2 - (K - H) ^ 2 = (B - A) ^ 2 := by
        dsimp [D]
        rw [Real.sq_sqrt (by positivity)]
        ring
      rw [hD_sq] at hsq
      have hsqrt : Tendsto L_eff (𝓝[>] D) (𝓝 (Real.sqrt ((B - A) ^ 2))) :=
        hsq.sqrt
      rwa [Real.sqrt_sq hBA.le] at hsqrt
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact span_lt_sqrt_length_sq_sub_height_sq hAB hL
  let xi_sym : ℝ → ℝ := fun L' ↦
    if hL' : B - A < L' then (existsUnique_pos_xiResidual hAB hL').choose else 1
  have hxi_sym : ∀ L', B - A < L' → 0 < xi_sym L' ∧ xiResidual A B L' (xi_sym L') = 0 := by
    intro L' hL'
    dsimp [xi_sym]
    split_ifs
    exact (existsUnique_pos_xiResidual hAB hL').choose_spec.1
  have hsym :=
    tendsto_symmetric_xi_and_lambda_as_length_tendsto_span hAB zero_lt_one zero_lt_one hxi_sym
  have hev_lam : ∀ᶠ L in 𝓝[>] D, lam L = (B - A) / (2 * xi_sym (L_eff L)) := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    have hL' : B - A < L_eff L := span_lt_sqrt_length_sq_sub_height_sq hAB hL
    obtain ⟨hlamL_pos, hlamL_eq⟩ := hlam L hL
    obtain ⟨hxi_pos, hxi_eq⟩ := hxi_sym (L_eff L) hL'
    let lam_s : ℝ := (B - A) / (2 * xi_sym (L_eff L))
    have hlam_s_pos : 0 < lam_s := by positivity
    have hinv : (B - A) / (2 * lam_s) = xi_sym (L_eff L) := by
      dsimp [lam_s]; field_simp [hBA.ne', hxi_pos.ne']
    have hlam_s_eq : Real.sinh ((B - A) / (2 * lam_s)) = L_eff L / (2 * lam_s) := by
      rw [hinv]; rw [xiResidual_apply, sub_eq_zero] at hxi_eq
      have hprod : (L_eff L / (B - A)) * ((B - A) / (2 * lam_s)) = L_eff L / (2 * lam_s) := by
        field_simp [hBA.ne', hlam_s_pos.ne']
      rw [← hprod, hinv]; exact hxi_eq
    obtain ⟨_, _, huniq⟩ := existsUnique_pos_asymmetric_lambda (H := H) (K := K) hAB hL
    exact (huniq _ ⟨hlamL_pos, hlamL_eq⟩).trans (huniq _ ⟨hlam_s_pos, hlam_s_eq⟩).symm
  have hev_xi : ∀ᶠ L in 𝓝[>] D, (B - A) / (2 * lam L) = xi_sym (L_eff L) := by
    filter_upwards [self_mem_nhdsWithin, hev_lam] with L hL hlam_eq
    have hxi_pos : 0 < xi_sym (L_eff L) :=
      (hxi_sym (L_eff L) (span_lt_sqrt_length_sq_sub_height_sq hAB hL)).1
    rw [hlam_eq]; field_simp [hBA.ne', hxi_pos.ne']
  exact ⟨(hsym.1.comp hL_eff_tendsto).congr' (hev_xi.mono fun _ h ↦ h.symm),
    (hsym.2.1.comp hL_eff_tendsto).congr' (hev_lam.mono fun _ h ↦ h.symm)⟩

/-- Taut-cable asymptotics for asymmetric endpoints: as $L$ tends to the Euclidean chord distance
$D = \sqrt{(B - A)^2 + (K - H)^2}$ from above, the unique positive shape parameter $\lambda(L)$
tends to $+\infty$. -/
theorem tendsto_asymmetric_lambda_as_length_tendsto_dist {A B H K : ℝ} {lam : ℝ → ℝ}
    (hAB : A < B)
    (hlam : ∀ L, Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2) < L →
      0 < lam L ∧
        Real.sinh ((B - A) / (2 * lam L)) =
          Real.sqrt (L ^ 2 - (K - H) ^ 2) / (2 * lam L)) :
    Tendsto lam (𝓝[>] (Real.sqrt ((B - A) ^ 2 + (K - H) ^ 2))) atTop :=
  (tendsto_asymmetric_xi_and_lambda_as_length_tendsto_dist hAB hlam).2

end Papers.arxiv_2302_09054
