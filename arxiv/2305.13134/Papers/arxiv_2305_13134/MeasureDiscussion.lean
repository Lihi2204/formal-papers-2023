module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v2),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Interval.Set.Infinite

/-!
# Measure Zero of the Algebraic Boundary, Discussion Results, and Errata Witnesses

Formalizes the Lebesgue measure-zero lemma for the algebraic boundary surface $\mathcal{T}$,
the discussion results on alternative assumptions (smooth compact-domain gradient bounds and
quadratic condition-number angle bounds, including the affine shift $+ b$ centered at the true
minimizer), the RSI / RSC function-class hierarchy and its outer-approximation extension, the
introductory non-convex-hull example, and compiled-source discrepancy counterexamples for
`arXiv:2305.13134v2` (Kuwaranancharoen and Sundaram, *The Minimizer of the Sum of Two Strongly
Convex Functions*).

## Main declarations

* `algBoundaryFiberPoly`, `volume_algBoundarySet_eq_zero`: measure zero of the algebraic
  boundary surface $\mathcal{T}$ via polynomial slicing along the first coordinate.
* `norm_gradient_le_diam_mul_max_lipschitz`, `opNorm_toEuclideanLin_transpose`,
  `cos_angle_quad_ge_inv_cond_sq`, `cos_iSup_angle_quad_ge_inv_cond_sq`,
  `gradient_quad_affine`, `cos_angle_quad_affine_ge_inv_cond_sq`,
  `cos_iSup_angle_quad_affine_ge_inv_cond_sq`, `quad_affine_shift_eq`,
  `isMinOn_quad_affine_shift`, `gradient_quad_affine_shift`,
  `cos_angle_quad_affine_shift_ge_inv_cond_sq`,
  `cos_iSup_angle_quad_affine_shift_ge_inv_cond_sq`: alternative gradient and condition-number
  bounds.
* `strongConvexClass_subset_rsc`, `rsc_imp_rsi`, `quadClass_subset_rsc`,
  `mem_outerApprox_of_satisfiesRSI_singleton`,
  `mem_outerApprox_of_isRestrictedStronglyConvex_singleton`: RSI / RSC hierarchy and outer
  approximation for functions with singleton minimizer sets.
* `introExampleF1`, `introExampleF2`, `introExampleF1_mem_strongConvexClass`,
  `introExampleF2_mem_strongConvexClass`, `introExample_sum_minimizer`,
  `introExample_minimizer_not_mem_convexHull`: introductory 2D example whose sum minimizer lies
  outside the convex hull of the individual minimizers.
* `erratum_sec31_unbounded_L_counterexample`, `erratum_sec72_quad_affine_shift_counterexample`,
  `erratum_lemmaA1_sphere_fiber_counterexample`: witnesses for compiled-source discrepancies in
  `arXiv:2305.13134v2`.

## Source correspondence

* `contents/supp-discussion.tex`: `\label{lem: measure-T}`.
* `contents/sec-discussion.tex`:
  Sections `\ref{subsec: alternative assumptions}` and `\ref{subsec: applicability}`.
* `contents/sec-intro.tex`: Section 1.3 example.
* `contents/sec-problem.tex`: Section 3.1 unbounded-$L$ remark.

## Formalization Notes

* `erratum_sec31_unbounded_L_counterexample`: in `sec-problem.tex` (`arXiv:2305.13134v2`), the
  excluded line $\mathcal{L}$ uses $k \in \mathbb{R} \setminus (-1, 1)$ rather than
  $k \in \mathbb{R} \setminus (0, 1)$, so $x = (-1, 0)$ (corresponding to $k = -1/2$) lies
  outside $\mathcal{L}$ yet belongs to $\mathcal{M}$ for no $L > 0$.
* `erratum_sec72_quad_affine_shift_counterexample`: in `sec-discussion.tex` (`arXiv:2305.13134v2`),
  Section 7.2 states that replacing $\sup_{x \neq 0} \angle(g(x), x)$ with
  $\sup_{x \neq x_*} \angle(g(x), x - x_*)$ extends the condition-number angle bound to
  $f(x) = \frac{1}{2} \|A (x - x_*) + b\|^2$ for arbitrary $x_*, b \in \mathbb{R}^d$. When
  $b \neq 0$, the minimizer is $x_{\min}^* = x_* - A^{-1} b \neq x_*$, and centering the angle
  at $x_*$ fails even for $A = I_2, x_* = 0, b = (1, 0)$, whereas centering at $x_{\min}^*$
  recovers the bound (`cos_iSup_angle_quad_affine_shift_ge_inv_cond_sq`).
* `erratum_lemmaA1_sphere_fiber_counterexample`: in `supp-discussion.tex` (`arXiv:2305.13134v2`),
  the intermediate claim $|\{x_1 \in \mathbb{R} : x \in \mathcal{T}, \|x\|^2 = c\}| \le 3$ fails
  for $r = \sigma_1 = \sigma_2 = 1$, $L = 2$, $c = 1$, where the entire open interval $(-1, 1)$
  arises as first coordinates on $\mathcal{T} \cap S^1$. `volume_algBoundarySet_eq_zero` proves
  the conclusion $\mathrm{volume}(\mathcal{T}) = 0$ unconditionally by slicing along $x_1$ for
  fixed $\tilde{\mathbf{x}}$ instead.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric InnerProductGeometry MeasureTheory
open scoped InnerProductSpace Matrix

section AlgebraicBoundaryMeasure

/-- Degree-6 fiber polynomial in $x_1$ obtained by squaring the defining equation of
$\mathcal{T}$ for fixed transverse squared norm $t = \|\tilde{\mathbf{x}}\|^2$. -/
noncomputable def algBoundaryFiberPoly (r σ₁ σ₂ L t : ℝ) : Polynomial ℝ :=
  let d1 : Polynomial ℝ := (Polynomial.X + Polynomial.C r) ^ 2 + Polynomial.C t
  let d2 : Polynomial ℝ := (Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C t
  let q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (t - r ^ 2)
  Polynomial.C (σ₁ ^ 2 / L ^ 2) * d1 ^ 2 * d2 +
    Polynomial.C (σ₂ ^ 2 / L ^ 2) * d1 * d2 ^ 2 +
    Polynomial.C (2 * σ₁ * σ₂ / L ^ 2) * q * d1 * d2 +
    q ^ 2 - d1 * d2

/-- Explicit evaluation formula for `algBoundaryFiberPoly`. -/
theorem eval_algBoundaryFiberPoly (r σ₁ σ₂ L t x₀ : ℝ) :
    (algBoundaryFiberPoly r σ₁ σ₂ L t).eval x₀ =
      (σ₁ ^ 2 / L ^ 2) * ((x₀ + r) ^ 2 + t) ^ 2 * ((x₀ - r) ^ 2 + t) +
        (σ₂ ^ 2 / L ^ 2) * ((x₀ + r) ^ 2 + t) * ((x₀ - r) ^ 2 + t) ^ 2 +
        (2 * σ₁ * σ₂ / L ^ 2) * (x₀ ^ 2 + t - r ^ 2) *
          ((x₀ + r) ^ 2 + t) * ((x₀ - r) ^ 2 + t) +
        (x₀ ^ 2 + t - r ^ 2) ^ 2 - ((x₀ + r) ^ 2 + t) * ((x₀ - r) ^ 2 + t) := by
  simp only [algBoundaryFiberPoly, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma monic_X_add_C_sq_add_C (a b : ℝ) :
    ((Polynomial.X + Polynomial.C a) ^ 2 + Polynomial.C b).Monic ∧
      ((Polynomial.X + Polynomial.C a) ^ 2 + Polynomial.C b).natDegree = 2 := by
  have hm0 : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
  have hm1 : ((Polynomial.X + Polynomial.C a) ^ 2).Monic := hm0.pow 2
  have hd1 : ((Polynomial.X + Polynomial.C a) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow' (by simp [hm0.leadingCoeff]), Polynomial.natDegree_X_add_C]
  have hlt : (Polynomial.C b).degree < ((Polynomial.X + Polynomial.C a) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide : (0 : WithBot ℕ) < (2 : ℕ))
  refine ⟨hm1.add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hd1]

/-- The degree-6 coefficient of `algBoundaryFiberPoly` is $(\sigma_1 + \sigma_2)^2 / L^2$. -/
theorem algBoundaryFiberPoly_coeff_six (r σ₁ σ₂ L t : ℝ) :
    (algBoundaryFiberPoly r σ₁ σ₂ L t).coeff 6 = (σ₁ + σ₂) ^ 2 / L ^ 2 := by
  let d1 : Polynomial ℝ := (Polynomial.X + Polynomial.C r) ^ 2 + Polynomial.C t
  let d2 : Polynomial ℝ := (Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C t
  let q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (t - r ^ 2)
  have hd1 : d1.Monic ∧ d1.natDegree = 2 := monic_X_add_C_sq_add_C r t
  have hd2_eq : d2 = (Polynomial.X + Polynomial.C (-r)) ^ 2 + Polynomial.C t := by
    simp [d2, sub_eq_add_neg]
  have hd2 : d2.Monic ∧ d2.natDegree = 2 := hd2_eq ▸ monic_X_add_C_sq_add_C (-r) t
  have hq_eq : q = (Polynomial.X + Polynomial.C 0) ^ 2 + Polynomial.C (t - r ^ 2) := by
    simp [q]
  have hq : q.Monic ∧ q.natDegree = 2 := hq_eq ▸ monic_X_add_C_sq_add_C 0 (t - r ^ 2)
  have hm_a : (d1 ^ 2 * d2).Monic := (hd1.1.pow 2).mul hd2.1
  have hn_a : (d1 ^ 2 * d2).natDegree = 6 := by
    rw [Polynomial.natDegree_mul (hd1.1.pow 2).ne_zero hd2.1.ne_zero,
      Polynomial.natDegree_pow' (by simp [hd1.1.leadingCoeff]), hd1.2, hd2.2]
  have hc_a : (d1 ^ 2 * d2).coeff 6 = 1 := by
    rw [← hn_a, ← Polynomial.leadingCoeff, hm_a.leadingCoeff]
  have hm_b : (d1 * d2 ^ 2).Monic := hd1.1.mul (hd2.1.pow 2)
  have hn_b : (d1 * d2 ^ 2).natDegree = 6 := by
    rw [Polynomial.natDegree_mul hd1.1.ne_zero (hd2.1.pow 2).ne_zero,
      Polynomial.natDegree_pow' (by simp [hd2.1.leadingCoeff]), hd1.2, hd2.2]
  have hc_b : (d1 * d2 ^ 2).coeff 6 = 1 := by
    rw [← hn_b, ← Polynomial.leadingCoeff, hm_b.leadingCoeff]
  have hm_c : (q * d1 * d2).Monic := (hq.1.mul hd1.1).mul hd2.1
  have hn_c : (q * d1 * d2).natDegree = 6 := by
    rw [Polynomial.natDegree_mul (hq.1.mul hd1.1).ne_zero hd2.1.ne_zero,
      Polynomial.natDegree_mul hq.1.ne_zero hd1.1.ne_zero, hq.2, hd1.2, hd2.2]
  have hc_c : (q * d1 * d2).coeff 6 = 1 := by
    rw [← hn_c, ← Polynomial.leadingCoeff, hm_c.leadingCoeff]
  have hc_q2 : (q ^ 2).coeff 6 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (q ^ 2).natDegree ≤ 2 * q.natDegree := Polynomial.natDegree_pow_le
      _ = 4 := by rw [hq.2]
      _ < 6 := by decide
  have hc_d12 : (d1 * d2).coeff 6 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (d1 * d2).natDegree ≤ d1.natDegree + d2.natDegree := Polynomial.natDegree_mul_le
      _ = 4 := by rw [hd1.2, hd2.2]
      _ < 6 := by decide
  have hpoly : algBoundaryFiberPoly r σ₁ σ₂ L t =
      Polynomial.C (σ₁ ^ 2 / L ^ 2) * (d1 ^ 2 * d2) +
        Polynomial.C (σ₂ ^ 2 / L ^ 2) * (d1 * d2 ^ 2) +
        Polynomial.C (2 * σ₁ * σ₂ / L ^ 2) * (q * d1 * d2) +
        q ^ 2 - d1 * d2 := by
    simp only [algBoundaryFiberPoly, d1, d2, q]
    ring
  rw [hpoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, hc_a, hc_b, hc_c, hc_q2, hc_d12]
  ring

/-- For positive parameters $\sigma_1, \sigma_2, L > 0$, the fiber polynomial
`algBoundaryFiberPoly` is nonzero for every $r, t \in \mathbb{R}$. -/
theorem algBoundaryFiberPoly_ne_zero {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (t : ℝ) :
    algBoundaryFiberPoly r σ₁ σ₂ L t ≠ 0 := by
  intro hzero
  have h6 : (algBoundaryFiberPoly r σ₁ σ₂ L t).coeff 6 = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [algBoundaryFiberPoly_coeff_six] at h6
  have hpos : 0 < (σ₁ + σ₂) ^ 2 / L ^ 2 := by positivity
  linarith

/-- Every point of the algebraic boundary surface $\mathcal{T}$ is a root of its first-coordinate
fiber polynomial `algBoundaryFiberPoly`. -/
theorem eval_algBoundaryFiberPoly_eq_zero_of_mem {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ algBoundarySet r σ₁ σ₂ L) :
    (algBoundaryFiberPoly r σ₁ σ₂ L (‖tailVec x‖ ^ 2)).eval (x 0) = 0 := by
  rcases mem_algBoundarySet_iff.mp hx with ⟨hxdom, heq⟩
  rcases mem_validDomain_iff.mp hxdom with ⟨⟨hb1, hb2⟩, hne1, hne2⟩
  rw [mem_closedBall, dist_eq_norm] at hb1 hb2
  have hd1_pos : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
  have hd2_pos : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
  have hd1_sq_pos : 0 < ‖x - canonicalX1 r‖ ^ 2 := sq_pos_of_pos hd1_pos
  have hd2_sq_pos : 0 < ‖x - canonicalX2 r‖ ^ 2 := sq_pos_of_pos hd2_pos
  have hrad1 : 0 ≤ 1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2 := by
    have hmul : σ₁ * ‖x - canonicalX1 r‖ ≤ L := (le_div_iff₀' hσ₁).mp hb1
    have hsq : σ₁ ^ 2 * ‖x - canonicalX1 r‖ ^ 2 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hmul 2
      rwa [mul_pow] at h
    have hdiv : σ₁ ^ 2 / L ^ 2 ≤ 1 / ‖x - canonicalX1 r‖ ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL) hd1_sq_pos]
      linarith
    linarith
  have hrad2 : 0 ≤ 1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2 := by
    have hmul : σ₂ * ‖x - canonicalX2 r‖ ≤ L := (le_div_iff₀' hσ₂).mp hb2
    have hsq : σ₂ ^ 2 * ‖x - canonicalX2 r‖ ^ 2 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hmul 2
      rwa [mul_pow] at h
    have hdiv : σ₂ ^ 2 / L ^ 2 ≤ 1 / ‖x - canonicalX2 r‖ ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL) hd2_sq_pos]
      linarith
    linarith
  have hsq_eq :
      ((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
          σ₁ * σ₂ / L ^ 2) ^ 2 =
        (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
          (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
    calc ((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
            σ₁ * σ₂ / L ^ 2) ^ 2
        = (Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
            Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2)) ^ 2 := by rw [heq]
      _ = Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) ^ 2 *
            Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) ^ 2 := mul_pow _ _ 2
      _ = (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
            (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
          rw [Real.sq_sqrt hrad1, Real.sq_sqrt hrad2]
  set d1s : ℝ := ‖x - canonicalX1 r‖ ^ 2
  set d2s : ℝ := ‖x - canonicalX2 r‖ ^ 2
  set q : ℝ := ‖x‖ ^ 2 - r ^ 2
  have hcleared :
      (σ₁ ^ 2 / L ^ 2) * d1s ^ 2 * d2s +
        (σ₂ ^ 2 / L ^ 2) * d1s * d2s ^ 2 +
        (2 * σ₁ * σ₂ / L ^ 2) * q * d1s * d2s +
        q ^ 2 - d1s * d2s = 0 := by
    have hdiff :
        ((q / (d1s * d2s) + σ₁ * σ₂ / L ^ 2) ^ 2 -
          (1 / d1s - σ₁ ^ 2 / L ^ 2) * (1 / d2s - σ₂ ^ 2 / L ^ 2)) = 0 :=
      sub_eq_zero.mpr hsq_eq
    have hmul_zero : (d1s * d2s) ^ 2 *
        ((q / (d1s * d2s) + σ₁ * σ₂ / L ^ 2) ^ 2 -
          (1 / d1s - σ₁ ^ 2 / L ^ 2) * (1 / d2s - σ₂ ^ 2 / L ^ 2)) = 0 := by
      rw [hdiff, mul_zero]
    have halg : (d1s * d2s) ^ 2 *
        ((q / (d1s * d2s) + σ₁ * σ₂ / L ^ 2) ^ 2 -
          (1 / d1s - σ₁ ^ 2 / L ^ 2) * (1 / d2s - σ₂ ^ 2 / L ^ 2)) =
        (σ₁ ^ 2 / L ^ 2) * d1s ^ 2 * d2s +
          (σ₂ ^ 2 / L ^ 2) * d1s * d2s ^ 2 +
          (2 * σ₁ * σ₂ / L ^ 2) * q * d1s * d2s +
          q ^ 2 - d1s * d2s := by
      field_simp [hd1_sq_pos.ne', hd2_sq_pos.ne', hL.ne']
      ring
    linarith
  rw [eval_algBoundaryFiberPoly]
  have hq_eq : q = (x 0) ^ 2 + ‖tailVec x‖ ^ 2 - r ^ 2 := by
    change ‖x‖ ^ 2 - r ^ 2 = (x 0) ^ 2 + ‖tailVec x‖ ^ 2 - r ^ 2
    rw [norm_sq_eq_first_sq_add_tailVec_sq]
  have hd1_eq : d1s = (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 := norm_sub_canonicalX1_sq r x
  have hd2_eq : d2s = (x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2 := norm_sub_canonicalX2_sq r x
  rw [← hq_eq, ← hd1_eq, ← hd2_eq]
  exact hcleared

/-- The algebraic boundary surface $\mathcal{T} \subset \mathbb{R}^n$ has $n$-dimensional
Lebesgue measure zero for all $n \ge 1$ and positive parameters $r, \sigma_1, \sigma_2, L > 0$. -/
theorem volume_algBoundarySet_eq_zero {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (_hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    MeasureTheory.volume (algBoundarySet (n := n) r σ₁ σ₂ L) = 0 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne (0 : ℕ))
  | succ m =>
    let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ (algBoundaryFiberPoly r σ₁ σ₂ L (‖tailVec x‖ ^ 2)).eval (x 0)
    let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | F x = 0}
    have hsub : algBoundarySet r σ₁ σ₂ L ⊆ S :=
      fun _ hx ↦ eval_algBoundaryFiberPoly_eq_zero_of_mem hσ₁ hσ₂ hL hx
    have hF_cont : Continuous F := by
      have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0
      have htail : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖tailVec x‖ ^ 2) := by
        have ht : Continuous (tailVec (n := m + 1)) :=
          continuous_id.sub (hx0.smul continuous_const)
        exact (continuous_norm.comp ht).pow 2
      have hFeq : F = fun x ↦
          (σ₁ ^ 2 / L ^ 2) * ((x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2) ^ 2 *
              ((x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2) +
            (σ₂ ^ 2 / L ^ 2) * ((x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2) *
              ((x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2) ^ 2 +
            (2 * σ₁ * σ₂ / L ^ 2) * ((x 0) ^ 2 + ‖tailVec x‖ ^ 2 - r ^ 2) *
              ((x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2) * ((x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2) +
            ((x 0) ^ 2 + ‖tailVec x‖ ^ 2 - r ^ 2) ^ 2 -
            ((x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2) * ((x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2) := by
        ext x
        exact eval_algBoundaryFiberPoly r σ₁ σ₂ L (‖tailVec x‖ ^ 2) (x 0)
      rw [hFeq]
      fun_prop
    have hS_meas : MeasurableSet S :=
      (isClosed_singleton.preimage hF_cont).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let S₁ : Set (Fin (m + 1) → ℝ) := WithLp.toLp 2 ⁻¹' S
    let S' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S₁
    have hmp1 : MeasurePreserving (WithLp.toLp 2 :
        (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) volume volume :=
      PiLp.volume_preserving_toLp (Fin (m + 1))
    have hmp2 : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hS₁_meas : MeasurableSet S₁ := hS_meas.preimage hmp1.measurable
    have hS'_meas : MeasurableSet S' := hS₁_meas.preimage e.symm.measurable
    have hvol1 : volume S = volume S₁ :=
      (hmp1.measure_preimage hS_meas.nullMeasurableSet).symm
    have hvol2 : volume S₁ = volume S' := by
      have hsymm : MeasurePreserving e.symm volume volume := hmp2.symm
      exact (hsymm.measure_preimage hS₁_meas.nullMeasurableSet).symm
    have hvolS' : volume S' = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin m → ℝ),
        MeasureTheory.Measure.prod_apply_symm hS'_meas]
      have hslice : ∀ y : Fin m → ℝ,
          volume ((fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' S') = 0 := by
        intro y
        let t : ℝ := ∑ j : Fin m, (y j) ^ 2
        have hslice_eq : (fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' S' =
            {x₀ : ℝ | (algBoundaryFiberPoly r σ₁ σ₂ L t).eval x₀ = 0} := by
          ext x₀
          simp only [S', S₁, S, F, Set.mem_preimage, Set.mem_ofPred_eq]
          let v : Fin (m + 1) → ℝ := e.symm (x₀, y)
          let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
          have hv0 : x 0 = x₀ := by
            change (e.symm (x₀, y)) 0 = x₀
            simp [e]
          have htail_sq : ‖tailVec x‖ ^ 2 = t := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
            simp only [tailVec_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs,
              Fin.succ_ne_zero, zero_pow (by decide : 2 ≠ 0), zero_add, t]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hvj : x j.succ = y j := by
              change (e.symm (x₀, y)) j.succ = y j
              simp [e]
            rw [hvj]
          change (algBoundaryFiberPoly r σ₁ σ₂ L (‖tailVec x‖ ^ 2)).eval (x 0) = 0 ↔ _
          rw [hv0, htail_sq]
        rw [hslice_eq]
        have hne : algBoundaryFiberPoly r σ₁ σ₂ L t ≠ 0 :=
          algBoundaryFiberPoly_ne_zero hσ₁ hσ₂ hL t
        have hfin : {x₀ : ℝ | (algBoundaryFiberPoly r σ₁ σ₂ L t).eval x₀ = 0}.Finite := by
          have hset : {x₀ : ℝ | (algBoundaryFiberPoly r σ₁ σ₂ L t).eval x₀ = 0} =
              ((algBoundaryFiberPoly r σ₁ σ₂ L t).roots.toFinset : Set ℝ) := by
            ext x₀
            simp [Polynomial.mem_roots hne, Polynomial.IsRoot]
          rw [hset]
          exact Finset.finite_toSet _
        exact hfin.measure_zero volume
      simp [hslice]
    have hvolS : volume S = 0 := by rw [hvol1, hvol2, hvolS']
    exact measure_mono_null hsub hvolS

end AlgebraicBoundaryMeasure

section AlternativeAssumptions

/-- A differentiable function on $\mathbb{R}^n$ has vanishing gradient at any global minimizer. -/
theorem gradient_eq_zero_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hmin : IsMinOn f Set.univ xStar) :
    gradient f xStar = 0 := by
  have hloc : IsLocalMin f xStar :=
    Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hfderiv : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f xStar)) xStar :=
    hasGradientAt_iff_hasFDerivAt.mp (hf xStar).hasGradientAt
  have hzero : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f xStar) = 0 :=
    hloc.hasFDerivAt_eq_zero hfderiv
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by simpa using hzero)

/-- Bounded-domain Lipschitz-gradient bound: if $f_1, f_2$ are differentiable on $\mathbb{R}^n$
with global minimizers $x_1^*, x_2^* \in \mathcal{C}$ in a bounded set $\mathcal{C}$ and
$L_i$-Lipschitz gradients on $\mathcal{C}$, then
$\|\nabla f_i(x)\| \le \mathrm{diam}(\mathcal{C}) \max(L_1, L_2)$ for all $x \in \mathcal{C}$. -/
theorem norm_gradient_le_diam_mul_max_lipschitz {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Bornology.IsBounded C)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {L₁ L₂ : ℝ}
    (hx₁ : x₁Star ∈ C) (hx₂ : x₂Star ∈ C)
    (hmin₁ : IsMinOn f₁ Set.univ x₁Star) (hmin₂ : IsMinOn f₂ Set.univ x₂Star)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hlip₁ : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f₁ x - gradient f₁ y‖ ≤ L₁ * ‖x - y‖)
    (hlip₂ : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f₂ x - gradient f₂ y‖ ≤ L₂ * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    ‖gradient f₁ x‖ ≤ Metric.diam C * max L₁ L₂ ∧
      ‖gradient f₂ x‖ ≤ Metric.diam C * max L₁ L₂ := by
  have hstep : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {xS : EuclideanSpace ℝ (Fin n)} {Li : ℝ},
      xS ∈ C → IsMinOn f Set.univ xS → Differentiable ℝ f →
      (∀ u ∈ C, ∀ v ∈ C, ‖gradient f u - gradient f v‖ ≤ Li * ‖u - v‖) →
      Li ≤ max L₁ L₂ →
      ‖gradient f x‖ ≤ Metric.diam C * max L₁ L₂ := by
    intro f xS Li hxS hmin hf hlip hLi
    have hgrad0 : gradient f xS = 0 := gradient_eq_zero_of_isMinOn hf hmin
    have h1 : ‖gradient f x‖ ≤ Li * ‖x - xS‖ := by
      simpa [hgrad0] using hlip x hx xS hxS
    by_cases hmax : 0 ≤ max L₁ L₂
    · have hdist : ‖x - xS‖ ≤ Metric.diam C := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hC hx hxS
      calc ‖gradient f x‖ ≤ Li * ‖x - xS‖ := h1
        _ ≤ max L₁ L₂ * ‖x - xS‖ :=
            mul_le_mul_of_nonneg_right hLi (norm_nonneg _)
        _ ≤ max L₁ L₂ * Metric.diam C :=
            mul_le_mul_of_nonneg_left hdist hmax
        _ = Metric.diam C * max L₁ L₂ := mul_comm _ _
    · push Not at hmax
      have hLi_neg : Li < 0 := lt_of_le_of_lt hLi hmax
      have hsubsingleton : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ 0 := by
        intro u hu v hv
        have h := hlip u hu v hv
        have hnn : 0 ≤ ‖gradient f u - gradient f v‖ := norm_nonneg _
        have h0 : ‖u - v‖ ≤ 0 := by nlinarith
        simpa [dist_eq_norm] using h0
      have hdiam0 : Metric.diam C = 0 :=
        le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl hsubsingleton) Metric.diam_nonneg
      have hxeq : x = xS := dist_le_zero.mp (hsubsingleton x hx xS hxS)
      rw [hxeq, hgrad0, norm_zero, hdiam0, zero_mul]
  exact ⟨hstep hx₁ hmin₁ hf₁ hlip₁ (le_max_left L₁ L₂),
    hstep hx₂ hmin₂ hf₂ hlip₂ (le_max_right L₁ L₂)⟩

/-- Spectral operator norm invariance under matrix transpose on real Euclidean space:
$\|A^\intercal\|_2 = \|A\|_2$. -/
theorem opNorm_toEuclideanLin_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖(Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  have hle : ∀ B : Matrix (Fin d) (Fin d) ℝ,
      ‖(Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap‖ ≤
        ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
    intro B
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    set y := Matrix.toEuclideanLin Bᵀ x
    by_cases hy : y = 0
    · change ‖y‖ ≤ _
      rw [hy, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsq : ‖y‖ ^ 2 ≤ ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖y‖ * ‖x‖ := by
        calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
          _ = ⟪Matrix.toEuclideanLin B y, x⟫_ℝ := (inner_toEuclideanLin_left B y x).symm
          _ ≤ ‖Matrix.toEuclideanLin B y‖ * ‖x‖ := real_inner_le_norm _ _
          _ ≤ (‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖y‖) * ‖x‖ := by
              exact mul_le_mul_of_nonneg_right
                ((Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm y) (norm_nonneg x)
      have hmul :
          ‖y‖ * ‖y‖ ≤ (‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖x‖) * ‖y‖ := by
        linarith [sq ‖y‖]
      exact le_of_mul_le_mul_right hmul hypos
  exact le_antisymm (hle A) (by simpa [Matrix.transpose_transpose] using hle Aᵀ)

/-- Pointwise condition-number lower bound on the cosine of the gradient angle for the quadratic
map $g(x) = A^\intercal A x$ with invertible $A \in \mathbb{R}^{d \times d}$. -/
theorem cos_angle_quad_ge_inv_cond_sq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (angle (Matrix.toEuclideanLin (Aᵀ * A) x) x) := by
  let LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let LAi := (Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap
  let LAT := (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hAx_inv : LAi (LA x) = x := by
    change Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x) = x
    rw [← toEuclideanLin_mul_apply, hinv, toEuclideanLin_one_apply]
  have hx_le : ‖x‖ ≤ ‖LAi‖ * ‖LA x‖ := by
    simpa [hAx_inv] using LAi.le_opNorm (LA x)
  have hLAi_pos : 0 < ‖LAi‖ := by
    by_contra h
    push Not at h
    have h0 : ‖LAi‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0, zero_mul] at hx_le
    linarith
  have hAx_pos : 0 < ‖LA x‖ := by
    by_contra h
    push Not at h
    have h0 : ‖LA x‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0, mul_zero] at hx_le
    linarith
  have hAx_le : ‖LA x‖ ≤ ‖LA‖ * ‖x‖ := LA.le_opNorm x
  have hLA_pos : 0 < ‖LA‖ := by
    by_contra h
    push Not at h
    have h0 : ‖LA‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0, zero_mul] at hAx_le
    linarith
  have hinner : ⟪Matrix.toEuclideanLin (Aᵀ * A) x, x⟫_ℝ = ‖LA x‖ ^ 2 := by
    rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
    rfl
  have hATA_pos : 0 < ‖Matrix.toEuclideanLin (Aᵀ * A) x‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    rw [h0, inner_zero_left] at hinner
    have : 0 < ‖LA x‖ ^ 2 := sq_pos_of_pos hAx_pos
    linarith
  have hATA_le : ‖Matrix.toEuclideanLin (Aᵀ * A) x‖ ≤ ‖LA‖ ^ 2 * ‖x‖ := by
    calc ‖Matrix.toEuclideanLin (Aᵀ * A) x‖
        = ‖LAT (LA x)‖ := by rw [toEuclideanLin_mul_apply]; rfl
      _ ≤ ‖LAT‖ * ‖LA x‖ := LAT.le_opNorm (LA x)
      _ = ‖LA‖ * ‖LA x‖ := by rw [opNorm_toEuclideanLin_transpose A]
      _ ≤ ‖LA‖ * (‖LA‖ * ‖x‖) := mul_le_mul_of_nonneg_left hAx_le hLA_pos.le
      _ = ‖LA‖ ^ 2 * ‖x‖ := by ring
  have hAx_lb : ‖x‖ / ‖LAi‖ ≤ ‖LA x‖ := (div_le_iff₀' hLAi_pos).mpr hx_le
  have hAx_sq_lb : (‖x‖ / ‖LAi‖) ^ 2 ≤ ‖LA x‖ ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hx_pos.le hLAi_pos.le) hAx_lb 2
  rw [cos_angle, hinner]
  have hdenom_le : ‖Matrix.toEuclideanLin (Aᵀ * A) x‖ * ‖x‖ ≤ ‖LA‖ ^ 2 * ‖x‖ ^ 2 := by
    calc ‖Matrix.toEuclideanLin (Aᵀ * A) x‖ * ‖x‖
        ≤ (‖LA‖ ^ 2 * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hATA_le hx_pos.le
      _ = ‖LA‖ ^ 2 * ‖x‖ ^ 2 := by ring
  calc (‖LAi‖ * ‖LA‖)⁻¹ ^ 2
      = (‖x‖ / ‖LAi‖) ^ 2 / (‖LA‖ ^ 2 * ‖x‖ ^ 2) := by
          field_simp [hLAi_pos.ne', hLA_pos.ne', hx_pos.ne']
    _ ≤ ‖LA x‖ ^ 2 / (‖LA‖ ^ 2 * ‖x‖ ^ 2) :=
        div_le_div_of_nonneg_right hAx_sq_lb (by positivity)
    _ ≤ ‖LA x‖ ^ 2 / (‖Matrix.toEuclideanLin (Aᵀ * A) x‖ * ‖x‖) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hATA_pos hx_pos) hdenom_le

/-- Supremum condition-number angle bound for the quadratic map $g(x) = A^\intercal A x$ with
invertible $A \in \mathbb{R}^{d \times d}$ ($d \ge 1$):
$\cos\big(\sup_{x \neq 0} \angle(A^\intercal A x, x)\big) \ge (\|A^{-1}\| \|A\|)^{-2}$. -/
theorem cos_iSup_angle_quad_ge_inv_cond_sq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
        angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) := by
  let c := (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2
  have he1_ne : unitVecE1 d ≠ 0 := by
    intro h0
    have h1 := norm_unitVecE1 d
    rw [h0, norm_zero] at h1
    norm_num at h1
  have : Nonempty {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} := ⟨⟨unitVecE1 d, he1_ne⟩⟩
  have hc_le_one : c ≤ 1 := by
    have hcos1 := cos_angle_quad_ge_inv_cond_sq hA he1_ne
    exact hcos1.trans (Real.cos_le_one _)
  have hc_nn : 0 ≤ c := sq_nonneg _
  have hangle_le : ∀ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
      angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1 ≤ Real.arccos c := by
    intro x
    have hcos : Real.cos (Real.arccos c) ≤
        Real.cos (angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) := by
      rw [Real.cos_arccos (by linarith) hc_le_one]
      exact cos_angle_quad_ge_inv_cond_sq hA x.2
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp hcos
  have hsup_le :
      (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
        angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) ≤ Real.arccos c :=
    ciSup_le hangle_le
  have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
      angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) :=
    ⟨Real.arccos c, by rintro _ ⟨x, rfl⟩; exact hangle_le x⟩
  have hsup_nn : 0 ≤ ⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
      angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1 :=
    le_ciSup_of_le hbdd ⟨unitVecE1 d, he1_ne⟩ (angle_nonneg _ _)
  have hsup_mem :
      (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
        angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) ∈ Set.Icc 0 Real.pi :=
    ⟨hsup_nn, hsup_le.trans (Real.arccos_le_pi c)⟩
  have harc_mem : Real.arccos c ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  calc c = Real.cos (Real.arccos c) := (Real.cos_arccos (by linarith) hc_le_one).symm
    _ ≤ Real.cos (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0},
          angle (Matrix.toEuclideanLin (Aᵀ * A) x.1) x.1) :=
        Real.strictAntiOn_cos.antitoneOn hsup_mem harc_mem hsup_le

/-- Gradient formula for the shifted quadratic least-squares objective
$f(x) = \frac{1}{2} \|A (x - x^*)\|^2$: $\nabla f(x) = A^\intercal A (x - x^*)$. -/
theorem gradient_quad_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) x =
      Matrix.toEuclideanLin (Aᵀ * A) (x - xStar) := by
  have hsymm : (Aᵀ * A).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul]
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) =
      quadFun (Aᵀ * A) (-(Matrix.toEuclideanLin (Aᵀ * A) xStar))
        ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A xStar‖ ^ 2) := by
    ext y
    simp only [quadFun_apply]
    have hnorm : ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2 =
        ⟪Matrix.toEuclideanLin (Aᵀ * A) (y - xStar), y - xStar⟫_ℝ := by
      symm
      rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left, Matrix.transpose_transpose,
        real_inner_self_eq_norm_sq]
    have hnormStar : ‖Matrix.toEuclideanLin A xStar‖ ^ 2 =
        ⟪Matrix.toEuclideanLin (Aᵀ * A) xStar, xStar⟫_ℝ := by
      symm
      rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left, Matrix.transpose_transpose,
        real_inner_self_eq_norm_sq]
    have hsymm_inner :
        ⟪Matrix.toEuclideanLin (Aᵀ * A) y, xStar⟫_ℝ =
          ⟪Matrix.toEuclideanLin (Aᵀ * A) xStar, y⟫_ℝ := by
      rw [inner_toEuclideanLin_left, hsymm, real_inner_comm]
    rw [hnorm, hnormStar, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hsymm_inner, inner_neg_left]
    ring
  rw [hfun, gradient_quadFun hsymm, map_sub, sub_eq_add_neg]

/-- Pointwise condition-number angle bound for the shifted quadratic objective
$f(x) = \frac{1}{2} \|A (x - x^*)\|^2$. -/
theorem cos_angle_quad_affine_ge_inv_cond_sq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (xStar : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ xStar) :
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (angle
        (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) x)
        (x - xStar)) := by
  rw [gradient_quad_affine]
  exact cos_angle_quad_ge_inv_cond_sq hA (sub_ne_zero.mpr hx)

/-- Supremum condition-number angle bound for the shifted quadratic objective
$f(x) = \frac{1}{2} \|A (x - x^*)\|^2$ with invertible $A \in \mathbb{R}^{d \times d}$
($d \ge 1$). -/
theorem cos_iSup_angle_quad_affine_ge_inv_cond_sq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ xStar},
        angle
          (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) x.1)
          (x.1 - xStar)) := by
  let e : {x : EuclideanSpace ℝ (Fin d) // x ≠ xStar} ≃
      {v : EuclideanSpace ℝ (Fin d) // v ≠ 0} :=
    { toFun := fun x ↦ ⟨x.1 - xStar, sub_ne_zero.mpr x.2⟩
      invFun := fun v ↦ ⟨v.1 + xStar, fun h ↦ v.2 (by simpa using congrArg (· - xStar) h)⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 xStar)
      right_inv := fun v ↦ Subtype.ext (add_sub_cancel_right v.1 xStar) }
  have hsup :
      (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ xStar},
        angle
          (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) x.1)
          (x.1 - xStar)) =
      (⨆ v : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0},
        angle (Matrix.toEuclideanLin (Aᵀ * A) v.1) v.1) := by
    calc (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ xStar},
          angle
            (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xStar)‖ ^ 2) x.1)
            (x.1 - xStar))
        = ⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ xStar},
            angle (Matrix.toEuclideanLin (Aᵀ * A) (e x).1) (e x).1 := by
          congr 1
          ext x
          exact congrArg (fun u ↦ angle u (x.1 - xStar)) (gradient_quad_affine A xStar x.1)
      _ = ⨆ v : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0},
            angle (Matrix.toEuclideanLin (Aᵀ * A) v.1) v.1 :=
          e.surjective.iSup_comp (fun v : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0} ↦
            angle (Matrix.toEuclideanLin (Aᵀ * A) v.1) v.1)
  rw [hsup]
  exact cos_iSup_angle_quad_ge_inv_cond_sq hA

/-- For invertible $A \in \mathbb{R}^{d \times d}$ and arbitrary $x_0, b \in \mathbb{R}^d$,
the affine residual $A(y - x_0) + b$ equals $A(y - (x_0 - A^{-1} b))$. -/
theorem quad_affine_shift_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (x₀ b y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A (y - x₀) + b =
      Matrix.toEuclideanLin A (y - (x₀ - Matrix.toEuclideanLin A⁻¹ b)) := by
  have hAAinv : Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ b) = b := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hA, toEuclideanLin_one_apply]
  have hrew : y - (x₀ - Matrix.toEuclideanLin A⁻¹ b) =
      (y - x₀) + Matrix.toEuclideanLin A⁻¹ b := by abel
  rw [hrew, map_add, hAAinv]

/-- The unique global minimizer of $f(y) = \frac{1}{2} \|A (y - x_0) + b\|^2$ for invertible
$A \in \mathbb{R}^{d \times d}$ is $x_{\min}^* = x_0 - A^{-1} b$. -/
theorem isMinOn_quad_affine_shift {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (x₀ b : EuclideanSpace ℝ (Fin d)) :
    minimizerSet (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) =
      {x₀ - Matrix.toEuclideanLin A⁻¹ b} := by
  let xMin := x₀ - Matrix.toEuclideanLin A⁻¹ b
  ext y
  simp only [mem_minimizerSet_iff, isMinOn_univ_iff, mem_singleton_iff]
  have hf : ∀ z, (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (z - x₀) + b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (z - xMin)‖ ^ 2 := fun z ↦ by
    rw [quad_affine_shift_eq hA x₀ b z]
  constructor
  · intro hmin
    have hle : (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xMin)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (xMin - xMin)‖ ^ 2 := by
      simpa only [hf] using hmin xMin
    rw [sub_self, map_zero, norm_zero] at hle
    have hnorm0 : ‖Matrix.toEuclideanLin A (y - xMin)‖ = 0 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A (y - xMin))]
    have hA0 : Matrix.toEuclideanLin A (y - xMin) = 0 := norm_eq_zero.mp hnorm0
    have hsub0 : y - xMin = 0 := by
      calc y - xMin = Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (y - xMin) :=
            (toEuclideanLin_one_apply _).symm
        _ = Matrix.toEuclideanLin (A⁻¹ * A) (y - xMin) := by
            rw [Matrix.nonsing_inv_mul A hA]
        _ = Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A (y - xMin)) :=
            toEuclideanLin_mul_apply _ _ _
        _ = 0 := by rw [hA0, map_zero]
    exact sub_eq_zero.mp hsub0
  · rintro rfl z
    rw [hf, hf, sub_self, map_zero, norm_zero]
    nlinarith [sq_nonneg ‖Matrix.toEuclideanLin A (z - xMin)‖]

/-- Gradient formula for $f(y) = \frac{1}{2} \|A (y - x_0) + b\|^2$ with invertible $A$:
$\nabla f(x) = A^\intercal A (x - (x_0 - A^{-1} b))$. -/
theorem gradient_quad_affine_shift {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (x₀ b x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) x =
      Matrix.toEuclideanLin (Aᵀ * A) (x - (x₀ - Matrix.toEuclideanLin A⁻¹ b)) := by
  let xMin := x₀ - Matrix.toEuclideanLin A⁻¹ b
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) =
      (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xMin)‖ ^ 2) := by
    ext y; rw [quad_affine_shift_eq hA x₀ b y]
  rw [hfun]
  exact gradient_quad_affine A xMin x

/-- Section 7.2 (repaired pointwise condition-number angle bound for $+ b$): for invertible
$A \in \mathbb{R}^{d \times d}$ and arbitrary $x_0, b \in \mathbb{R}^d$, the angle bound holds
for $f(y) = \frac{1}{2} \|A (y - x_0) + b\|^2$ when centered at its true minimizer
$x_{\min}^* = x_0 - A^{-1} b$. -/
theorem cos_angle_quad_affine_shift_ge_inv_cond_sq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (x₀ b : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x₀ - Matrix.toEuclideanLin A⁻¹ b) :
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (angle
        (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) x)
        (x - (x₀ - Matrix.toEuclideanLin A⁻¹ b))) := by
  rw [gradient_quad_affine_shift hA x₀ b x]
  exact cos_angle_quad_ge_inv_cond_sq hA (sub_ne_zero.mpr hx)

/-- Section 7.2 (repaired supremum condition-number angle bound for $+ b$): for invertible
$A \in \mathbb{R}^{d \times d}$ ($d \ge 1$) and arbitrary $x_0, b \in \mathbb{R}^d$,
$(\|A^{-1}\| \|A\|)^{-2} \le \cos(\sup_{x \neq x_{\min}^*} \angle(\nabla f(x), x - x_{\min}^*))$
for $f(y) = \frac{1}{2} \|A (y - x_0) + b\|^2$ centered at $x_{\min}^* = x_0 - A^{-1} b$. -/
theorem cos_iSup_angle_quad_affine_shift_ge_inv_cond_sq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (x₀ b : EuclideanSpace ℝ (Fin d)) :
    let xMin := x₀ - Matrix.toEuclideanLin A⁻¹ b
    (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 ≤
      Real.cos (⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ xMin},
        angle
          (gradient (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) x.1)
          (x.1 - xMin)) := by
  intro xMin
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2) =
      (fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - xMin)‖ ^ 2) := by
    ext y; rw [quad_affine_shift_eq hA x₀ b y]
  rw [hfun]
  exact cos_iSup_angle_quad_affine_ge_inv_cond_sq hA xMin

end AlternativeAssumptions

section RSIRSCHierarchy

/-- Every strongly convex function in $\mathcal{S}(x^*, \sigma)$ with $\sigma > 0$ is restricted
strongly convex with constant $\sigma$ and has singleton minimizer set $\{x^*\}$. -/
theorem strongConvexClass_subset_rsc {n : ℕ} {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ strongConvexClass xStar σ) :
    isRestrictedStronglyConvex f σ ∧ minimizerSet f = {xStar} := by
  have hmin_set : minimizerSet f = {xStar} := by
    ext y
    simp only [mem_minimizerSet_iff, mem_singleton_iff]
    constructor
    · intro hy
      have hgrad_y : gradient f y = 0 := gradient_eq_zero_of_isMinOn hf.1 hy
      have hgrad_x : gradient f xStar = 0 :=
        gradient_eq_zero_of_mem_strongConvexClass hσ.le hf
      have hineq := inner_gradient_sub_ge_of_mem_strongConvexClass hσ.le hf y xStar
      rw [hgrad_y, hgrad_x, sub_self, inner_zero_left] at hineq
      have hsq : ‖y - xStar‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · rintro rfl
      exact hf.2.2
  refine ⟨⟨hf.2.1.convexOn (fun _ ↦ by positivity), ⟨xStar, hf.2.2⟩,
    hf.1, hσ, fun x ↦ ?_⟩, hmin_set⟩
  refine ⟨xStar, hf.2.2, ?_, inner_gradient_sub_ge_of_mem_strongConvexClass hσ.le hf x xStar⟩
  intro y hy
  have hy_eq : y = xStar := by
    rw [hmin_set, mem_singleton_iff] at hy
    exact hy
  simp [hy_eq]

/-- Every restricted strongly convex function satisfies the restricted secant inequality. -/
theorem rsc_imp_rsi {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hf : isRestrictedStronglyConvex f σ) :
    satisfiesRSI f σ :=
  hf.2.2

/-- Every positive-definite quadratic function in $\mathcal{Q}^{(n)}(x^*, \sigma)$ with
$\sigma > 0$ is restricted strongly convex with constant $\sigma$. -/
theorem quadClass_subset_rsc {n : ℕ} [NeZero n] {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ quadClass xStar σ) :
    isRestrictedStronglyConvex f σ :=
  (strongConvexClass_subset_rsc hσ (quadClass_subset_strongConvexClass hσ.le hf)).1

/-- Outer approximation for RSI functions with singleton minimizer sets: if $f_1, f_2$ satisfy
RSI with constants $\sigma_1, \sigma_2$, have unique minimizers $x_1^* \neq x_2^*$, and satisfy
$\nabla f_1(x) = -\nabla f_2(x)$ with $\|\nabla f_1(x)\| \le L$, then
$x \in \mathcal{M}^\uparrow$. -/
theorem mem_outerApprox_of_satisfiesRSI_singleton {n : ℕ}
    {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : satisfiesRSI f₁ σ₁) (hf₂ : satisfiesRSI f₂ σ₂)
    (hmin₁ : minimizerSet f₁ = {x₁Star}) (hmin₂ : minimizerSet f₂ = {x₂Star})
    (hne : x₁Star ≠ x₂Star) (hL : 0 < L)
    (hgrad : gradient f₁ x = -gradient f₂ x) (hnorm : ‖gradient f₁ x‖ ≤ L) :
    x ∈ outerApprox x₁Star x₂Star σ₁ σ₂ L := by
  have hσ₁ : 0 < σ₁ := hf₁.2.1
  have hσ₂ : 0 < σ₂ := hf₂.2.1
  have hrsi_inner : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {xS : EuclideanSpace ℝ (Fin n)} {σ : ℝ},
      satisfiesRSI f σ → minimizerSet f = {xS} →
      gradient f xS = 0 ∧ ∀ y, σ * ‖y - xS‖ ^ 2 ≤ ⟪gradient f y, y - xS⟫_ℝ := by
    intro f xS σ hrsi hms
    have hxS_min : IsMinOn f Set.univ xS := by
      have : xS ∈ minimizerSet f := by rw [hms]; exact mem_singleton xS
      exact this
    have hg0 : gradient f xS = 0 := gradient_eq_zero_of_isMinOn hrsi.1 hxS_min
    refine ⟨hg0, fun y ↦ ?_⟩
    obtain ⟨xPrj, hxPrj_mem, -, hineq⟩ := hrsi.2.2 y
    have hxPrj_eq : xPrj = xS := by
      rw [hms, mem_singleton_iff] at hxPrj_mem
      exact hxPrj_mem
    rw [hxPrj_eq, hg0, sub_zero] at hineq
    exact hineq
  obtain ⟨hg1_zero, hinner1⟩ := hrsi_inner hf₁ hmin₁
  obtain ⟨hg2_zero, hinner2⟩ := hrsi_inner hf₂ hmin₂
  have hx1_ne : x ≠ x₁Star := by
    intro h
    subst h
    have hg2_x : gradient f₂ x = 0 := by
      have h1 : gradient f₁ x = 0 := hg1_zero
      rw [h1] at hgrad
      exact neg_eq_zero.mp hgrad.symm
    have hi := hinner2 x
    rw [hg2_x, inner_zero_left] at hi
    have hsq : ‖x - x₂Star‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  have hx2_ne : x ≠ x₂Star := by
    intro h
    subst h
    have hg1_x : gradient f₁ x = 0 := by
      rw [hgrad, hg2_zero, neg_zero]
    have hi := hinner1 x
    rw [hg1_x, inner_zero_left] at hi
    have hsq : ‖x - x₁Star‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact hne.symm (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  have hnorm2 : ‖gradient f₂ x‖ ≤ L := by
    have : ‖gradient f₂ x‖ = ‖gradient f₁ x‖ := by rw [hgrad, norm_neg]
    linarith
  have hball_and_angle : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {xS : EuclideanSpace ℝ (Fin n)}
      {σ : ℝ}, 0 < σ → x ≠ xS → ‖gradient f x‖ ≤ L →
      σ * ‖x - xS‖ ^ 2 ≤ ⟪gradient f x, x - xS⟫_ℝ →
      x ∈ closedBall xS (L / σ) ∧ gradAngle f xS x ≤ phiTilde xS σ L x := by
    intro f xS σ hσ hne_x hgn hi
    have hd_pos : 0 < ‖x - xS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)
    have hcs : ⟪gradient f x, x - xS⟫_ℝ ≤ ‖gradient f x‖ * ‖x - xS‖ := real_inner_le_norm _ _
    have hgn_pos : 0 < ‖gradient f x‖ := by
      by_contra h0
      push Not at h0
      have h0' : ‖gradient f x‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h0', zero_mul] at hcs
      have hpos : 0 < σ * ‖x - xS‖ ^ 2 := by positivity
      linarith
    have hball : x ∈ closedBall xS (L / σ) := by
      rw [mem_closedBall, dist_eq_norm, le_div_iff₀' hσ]
      have hmul : σ * ‖x - xS‖ * ‖x - xS‖ ≤ L * ‖x - xS‖ := by
        calc σ * ‖x - xS‖ * ‖x - xS‖ = σ * ‖x - xS‖ ^ 2 := by ring
          _ ≤ ‖gradient f x‖ * ‖x - xS‖ := hi.trans hcs
          _ ≤ L * ‖x - xS‖ := mul_le_mul_of_nonneg_right hgn hd_pos.le
      exact le_of_mul_le_mul_right hmul hd_pos
    have hcos_le : Real.cos (phiTilde xS σ L x) ≤ Real.cos (gradAngle f xS x) := by
      rw [cos_phiTilde hσ hL hball, gradAngle_def, unitDir_def,
        angle_smul_right_of_pos _ _ (inv_pos.mpr hd_pos), cos_angle]
      have hdenom_le : ‖gradient f x‖ * ‖x - xS‖ ≤ L * ‖x - xS‖ :=
        mul_le_mul_of_nonneg_right hgn hd_pos.le
      calc σ / L * ‖x - xS‖
          = (σ * ‖x - xS‖ ^ 2) / (L * ‖x - xS‖) := by
              field_simp [hL.ne', hd_pos.ne']
        _ ≤ ⟪gradient f x, x - xS⟫_ℝ / (L * ‖x - xS‖) :=
            div_le_div_of_nonneg_right hi (mul_pos hL hd_pos).le
        _ ≤ ⟪gradient f x, x - xS⟫_ℝ / (‖gradient f x‖ * ‖x - xS‖) :=
            div_le_div_of_nonneg_left (by nlinarith) (mul_pos hgn_pos hd_pos) hdenom_le
    have hphi_mem : phiTilde xS σ L x ∈ Set.Icc 0 Real.pi := by
      have hm := phiTilde_mem_Icc hσ hL hball
      exact ⟨hm.1, hm.2.trans (by linarith [Real.pi_pos])⟩
    have hga_mem : gradAngle f xS x ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    exact ⟨hball, (Real.strictAntiOn_cos.le_iff_ge hphi_mem hga_mem).mp hcos_le⟩
  obtain ⟨hb1, hang1⟩ := hball_and_angle hσ₁ hx1_ne hnorm (hinner1 x)
  obtain ⟨hb2, hang2⟩ := hball_and_angle hσ₂ hx2_ne hnorm2 (hinner2 x)
  rw [mem_outerApprox_iff, mem_validDomain_iff]
  refine ⟨⟨⟨hb1, hb2⟩, hx1_ne, hx2_ne⟩, ?_⟩
  have hterm2 : angle (gradient f₁ x) (-unitDir x₂Star x) = gradAngle f₂ x₂Star x := by
    rw [hgrad, angle_neg_neg, gradAngle_def]
  calc psiAngle x₁Star x₂Star x
      = angle (unitDir x₁Star x) (-unitDir x₂Star x) :=
          psiAngle_eq_angle_unitDir_neg hne hx1_ne hx2_ne
    _ ≤ angle (unitDir x₁Star x) (gradient f₁ x) +
          angle (gradient f₁ x) (-unitDir x₂Star x) :=
        angle_le_angle_add_angle (unitDir x₁Star x) (gradient f₁ x) (-unitDir x₂Star x)
    _ = gradAngle f₁ x₁Star x + gradAngle f₂ x₂Star x := by
        rw [angle_comm (unitDir x₁Star x) (gradient f₁ x), gradAngle_def, hterm2]
    _ ≤ phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x := add_le_add hang1 hang2

/-- Outer approximation corollary for restricted strongly convex functions with singleton
minimizer sets. -/
theorem mem_outerApprox_of_isRestrictedStronglyConvex_singleton {n : ℕ}
    {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : isRestrictedStronglyConvex f₁ σ₁) (hf₂ : isRestrictedStronglyConvex f₂ σ₂)
    (hmin₁ : minimizerSet f₁ = {x₁Star}) (hmin₂ : minimizerSet f₂ = {x₂Star})
    (hne : x₁Star ≠ x₂Star) (hL : 0 < L)
    (hgrad : gradient f₁ x = -gradient f₂ x) (hnorm : ‖gradient f₁ x‖ ≤ L) :
    x ∈ outerApprox x₁Star x₂Star σ₁ σ₂ L :=
  mem_outerApprox_of_satisfiesRSI_singleton (rsc_imp_rsi hf₁) (rsc_imp_rsi hf₂)
    hmin₁ hmin₂ hne hL hgrad hnorm

end RSIRSCHierarchy

section IntroBenchmarkExample

/-- First strongly convex quadratic benchmark function
$f_1(x, y) = x^2 - xy + \frac{1}{2} y^2$ with minimizer $(0, 0)$. -/
noncomputable def introExampleF1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadFun !![(2 : ℝ), -1; -1, 1] 0 0

/-- Second strongly convex quadratic benchmark function
$f_2(x, y) = x^2 + xy + \frac{1}{2} y^2 - 4x - 2y$ with minimizer $(2, 0)$. -/
noncomputable def introExampleF2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadFun !![(2 : ℝ), 1; 1, 1] (WithLp.toLp 2 ![-4, -2]) 0

/-- Explicit coordinate formula for `introExampleF1`. -/
theorem introExampleF1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    introExampleF1 x = (x 0) ^ 2 - x 0 * x 1 + (1 / 2 : ℝ) * (x 1) ^ 2 := by
  simp only [introExampleF1, quadFun_apply, inner_zero_left, add_zero]
  have hinner :
      ⟪Matrix.toEuclideanLin !![(2 : ℝ), -1; -1, 1] x, x⟫_ℝ =
        (2 * x 0 - x 1) * x 0 + (-x 0 + x 1) * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    ring
  rw [hinner]
  ring

/-- Explicit coordinate formula for `introExampleF2`. -/
theorem introExampleF2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    introExampleF2 x =
      (x 0) ^ 2 + x 0 * x 1 + (1 / 2 : ℝ) * (x 1) ^ 2 - 4 * x 0 - 2 * x 1 := by
  simp only [introExampleF2, quadFun_apply, add_zero]
  have hinner :
      ⟪Matrix.toEuclideanLin !![(2 : ℝ), 1; 1, 1] x, x⟫_ℝ =
        (2 * x 0 + x 1) * x 0 + (x 0 + x 1) * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    ring
  have hlin : ⟪WithLp.toLp 2 ![-4, -2], x⟫_ℝ = -4 * x 0 - 2 * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [hinner, hlin]
  ring

/-- Positivity of the exact strong-convexity modulus $(3 - \sqrt{5}) / 2$ of the introductory
quadratic benchmark functions. -/
theorem introExample_sigma_pos : 0 < (3 - Real.sqrt 5) / 2 := by
  have hlt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
    norm_num
  linarith

/-- Membership of `introExampleF1` in $\mathcal{S}((0, 0), (3 - \sqrt{5})/2)$. -/
theorem introExampleF1_mem_strongConvexClass :
    introExampleF1 ∈
      strongConvexClass (0 : EuclideanSpace ℝ (Fin 2)) ((3 - Real.sqrt 5) / 2) := by
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), -1; -1, 1]
  have hQ₁ : Q₁.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₁]
  rw [strongConvexClass_iff_grad introExample_sigma_pos.le]
  refine ⟨differentiable_quadFun hQ₁ 0 0, fun x y ↦ ?_, ?_⟩
  · rw [introExampleF1, gradient_quadFun hQ₁, gradient_quadFun hQ₁,
      add_zero, add_zero, ← map_sub]
    set v := x - y
    have hinner : ⟪Matrix.toEuclideanLin Q₁ v, v⟫_ℝ =
        2 * (v 0) ^ 2 - 2 * v 0 * v 1 + (v 1) ^ 2 := by
      simp [Q₁, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      ring
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hpos : 0 < 1 + Real.sqrt 5 := by positivity
    have hid : 2 * (1 + Real.sqrt 5) *
        (2 * (v 0) ^ 2 - 2 * v 0 * v 1 + (v 1) ^ 2 -
          (3 - Real.sqrt 5) / 2 * ((v 0) ^ 2 + (v 1) ^ 2)) =
        ((1 + Real.sqrt 5) * v 0 - 2 * v 1) ^ 2 := by
      nlinarith [hsq5]
    nlinarith [sq_nonneg ((1 + Real.sqrt 5) * v 0 - 2 * v 1)]
  · rw [introExampleF1, gradient_quadFun hQ₁, map_zero, add_zero]

/-- Membership of `introExampleF2` in $\mathcal{S}((2, 0), (3 - \sqrt{5})/2)$. -/
theorem introExampleF2_mem_strongConvexClass :
    introExampleF2 ∈
      strongConvexClass (WithLp.toLp 2 ![(2 : ℝ), 0]) ((3 - Real.sqrt 5) / 2) := by
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 1]
  have hQ₂ : Q₂.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₂]
  rw [strongConvexClass_iff_grad introExample_sigma_pos.le]
  refine ⟨differentiable_quadFun hQ₂ _ 0, fun x y ↦ ?_, ?_⟩
  · rw [introExampleF2, gradient_quadFun hQ₂, gradient_quadFun hQ₂,
      add_sub_add_right_eq_sub, ← map_sub]
    set v := x - y
    have hinner : ⟪Matrix.toEuclideanLin Q₂ v, v⟫_ℝ =
        2 * (v 0) ^ 2 + 2 * v 0 * v 1 + (v 1) ^ 2 := by
      simp [Q₂, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      ring
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hpos : 0 < 1 + Real.sqrt 5 := by positivity
    have hid : 2 * (1 + Real.sqrt 5) *
        (2 * (v 0) ^ 2 + 2 * v 0 * v 1 + (v 1) ^ 2 -
          (3 - Real.sqrt 5) / 2 * ((v 0) ^ 2 + (v 1) ^ 2)) =
        ((1 + Real.sqrt 5) * v 0 + 2 * v 1) ^ 2 := by
      nlinarith [hsq5]
    nlinarith [sq_nonneg ((1 + Real.sqrt 5) * v 0 + 2 * v 1)]
  · rw [introExampleF2, gradient_quadFun hQ₂]
    ext i
    fin_cases i
    · simp [Q₂]; norm_num
    · simp [Q₂]

/-- The unique global minimizer of `introExampleF1 + introExampleF2` is $(1, 1)$. -/
theorem introExample_sum_minimizer :
    minimizerSet (fun x ↦ introExampleF1 x + introExampleF2 x) =
      {WithLp.toLp 2 ![(1 : ℝ), 1]} := by
  have hsum : ∀ x : EuclideanSpace ℝ (Fin 2),
      introExampleF1 x + introExampleF2 x =
        2 * (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 - 3 := by
    intro x
    rw [introExampleF1_apply, introExampleF2_apply]
    ring
  ext x
  simp only [mem_minimizerSet_iff, mem_singleton_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin (WithLp.toLp 2 ![(1 : ℝ), 1])
    rw [hsum, hsum] at hle
    have hval : 2 * ((WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 - 1) ^ 2 +
        ((WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 - 1) ^ 2 - 3 = -3 := by
      norm_num
    rw [hval] at hle
    have hx0 : x 0 = 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
    have hx1 : x 1 = 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl y
    rw [hsum, hsum]
    have hval : 2 * ((WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 - 1) ^ 2 +
        ((WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 - 1) ^ 2 - 3 = -3 := by
      norm_num
    rw [hval]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1)]

/-- The sum minimizer $(1, 1)$ does not belong to the convex hull of the individual minimizers
$\{(0, 0), (2, 0)\}$. -/
theorem introExample_minimizer_not_mem_convexHull :
    WithLp.toLp 2 ![(1 : ℝ), 1] ∉
      convexHull ℝ {(0 : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![2, 0]} := by
  rw [convexHull_pair]
  rintro ⟨a, b, _, _, _, hcomb⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
  simp at h1

end IntroBenchmarkExample

section CompiledSourceErrata

/-- Counterexample witness for the unbounded-$L$ line formula: with $x_1^* = (0, 0)$,
$x_2^* = (2, 0)$, and $x = (-1, 0)$ in $\mathbb{R}^2$, the point $x$ does not satisfy
$x - x_1^* = k (x_2^* - x_1^*)$ for any $k \notin (-1, 1)$ (its unique parameter is
$k = -1/2 \in (-1, 1)$), yet $x \notin \mathcal{M}(x_1^*, x_2^*, 1, 1, L)$ for every $L > 0$. -/
theorem erratum_sec31_unbounded_L_counterexample :
    let x₁Star : EuclideanSpace ℝ (Fin 2) := 0
    let x₂Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    (¬ ∃ k : ℝ, k ∉ Set.Ioo (-1 : ℝ) 1 ∧ x - x₁Star = k • (x₂Star - x₁Star)) ∧
      ∀ L : ℝ, 0 < L → x ∉ solutionRegion x₁Star x₂Star 1 1 L := by
  intro x₁Star x₂Star x
  constructor
  · rintro ⟨k, hk_not, heq⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [x₁Star, x₂Star, x] at h0
    have hk : k = -1 / 2 := by linarith
    apply hk_not
    rw [hk]
    constructor <;> norm_num
  · intro L _hL hx
    rcases mem_solutionRegion_iff.mp hx with ⟨f₁, hf₁, f₂, hf₂, hgrad, -, -⟩
    have hi1 := inner_gradient_ge_of_mem_strongConvexClass (by norm_num : (0 : ℝ) ≤ 1) hf₁ x
    have hi2 := inner_gradient_ge_of_mem_strongConvexClass (by norm_num : (0 : ℝ) ≤ 1) hf₂ x
    have hcol : x - x₂Star = (3 : ℝ) • (x - x₁Star) := by
      ext i
      fin_cases i
      · simp [x₁Star, x₂Star, x]; norm_num
      · simp [x₁Star, x₂Star, x]
    have hnorm1 : ‖x - x₁Star‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₁Star, x]
    have hnorm2 : ‖x - x₂Star‖ ^ 2 = 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₂Star, x]
      norm_num
    rw [hnorm1, one_mul] at hi1
    rw [hnorm2, one_mul, hcol, real_inner_smul_right] at hi2
    have hneg : ⟪gradient f₂ x, x - x₁Star⟫_ℝ = -⟪gradient f₁ x, x - x₁Star⟫_ℝ := by
      rw [hgrad, inner_neg_left, neg_neg]
    linarith

/-- Counterexample witness for the fixed-sphere fiber bound on $\mathcal{T}$: in $\mathbb{R}^2$
with $r = \sigma_1 = \sigma_2 = 1$ and $L = 2$, every $t \in (-1, 1)$ is realized as $x_1$ for
a point $x \in \mathcal{T}$ on the unit circle $\|x\|^2 = 1$, so the set of such $x_1$-values
is infinite. -/
theorem erratum_lemmaA1_sphere_fiber_counterexample :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ∃ x ∈ algBoundarySet (n := 2) 1 1 1 2, x 0 = t ∧ ‖x‖ ^ 2 = 1) ∧
      Set.Infinite {t : ℝ | ∃ x ∈ algBoundarySet (n := 2) 1 1 1 2, x 0 = t ∧ ‖x‖ ^ 2 = 1} := by
  have hall : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ∃ x ∈ algBoundarySet (n := 2) 1 1 1 2, x 0 = t ∧ ‖x‖ ^ 2 = 1 := by
    intro t ⟨ht_gt, ht_lt⟩
    have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1pt_pos : 0 < 1 + t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, Real.sqrt (1 - t ^ 2)]
    have hx0 : x 0 = t := rfl
    have hnorm_sq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1mt2_pos.le]
    have htail_sq : ‖tailVec x‖ ^ 2 = 1 - t ^ 2 := by
      have hpyth := norm_sq_eq_first_sq_add_tailVec_sq x
      rw [hnorm_sq, hx0] at hpyth
      linarith
    have hd1_sq : ‖x - canonicalX1 1‖ ^ 2 = 2 * (1 + t) := by
      rw [norm_sub_canonicalX1_sq, hx0, htail_sq]
      ring
    have hd2_sq : ‖x - canonicalX2 1‖ ^ 2 = 2 * (1 - t) := by
      rw [norm_sub_canonicalX2_sq, hx0, htail_sq]
      ring
    have hx_mem : x ∈ algBoundarySet (n := 2) 1 1 1 2 := by
      rw [mem_algBoundarySet_iff, mem_validDomain_iff, mem_closedBall, mem_closedBall,
        dist_eq_norm, dist_eq_norm]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · have hsq_le : ‖x - canonicalX1 1‖ ^ 2 ≤ (2 / 1 : ℝ) ^ 2 := by
          rw [hd1_sq]; nlinarith
        nlinarith [norm_nonneg (x - canonicalX1 1)]
      · have hsq_le : ‖x - canonicalX2 1‖ ^ 2 ≤ (2 / 1 : ℝ) ^ 2 := by
          rw [hd2_sq]; nlinarith
        nlinarith [norm_nonneg (x - canonicalX2 1)]
      · intro h
        rw [h, sub_self, norm_zero] at hd1_sq
        nlinarith
      · intro h
        rw [h, sub_self, norm_zero] at hd2_sq
        nlinarith
      · rw [hnorm_sq, hd1_sq, hd2_sq]
        have hrad1 : 1 / (2 * (1 + t)) - 1 ^ 2 / 2 ^ 2 = (1 - t) / (4 * (1 + t)) := by
          field_simp [h1pt_pos.ne']
          ring
        have hrad2 : 1 / (2 * (1 - t)) - 1 ^ 2 / 2 ^ 2 = (1 + t) / (4 * (1 - t)) := by
          field_simp [h1mt_pos.ne']
          ring
        rw [hrad1, hrad2, ← Real.sqrt_mul (div_nonneg h1mt_pos.le (by positivity))]
        have hprod : (1 - t) / (4 * (1 + t)) * ((1 + t) / (4 * (1 - t))) = (1 / 4 : ℝ) ^ 2 := by
          field_simp [h1pt_pos.ne', h1mt_pos.ne']
        rw [hprod, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
    exact ⟨x, hx_mem, hx0, hnorm_sq⟩
  refine ⟨hall, (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦ hall t ht⟩

/-- Counterexample witness for the Section 7.2 affine-shift condition-number angle claim
(`contents/sec-discussion.tex:40`): with symmetric positive definite $A = I_2$, $x_* = 0$, and
$b = (1, 0)$ in $\mathbb{R}^2$, the objective $f(y) = \frac{1}{2} \|A (y - x_*) + b\|^2$ satisfies
$\angle(\nabla f(x), x - x_*) = \pi$ at $x = (-1/2, 0) \neq x_*$ and
$\angle(\nabla f(x'), x' - x_*) = \pi/2$ at $x' = (-1/2, 1/2) \neq x_*$, so
$\cos(\sup_{x \neq x_*} \angle(\nabla f(x), x - x_*)) = -1 < 1 = (\|A^{-1}\| \cdot \|A\|)^{-2}$. -/
theorem erratum_sec72_quad_affine_shift_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := unitVecE1 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (y - x₀) + b‖ ^ 2
    let xOpp : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • unitVecE1 2
    let xOrth : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 / 2 : ℝ), 1 / 2]
    A.IsSymm ∧ (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪Matrix.toEuclideanLin A v, v⟫_ℝ) ∧
      xOpp ≠ x₀ ∧ angle (gradient f xOpp) (xOpp - x₀) = Real.pi ∧
      xOrth ≠ x₀ ∧ angle (gradient f xOrth) (xOrth - x₀) = Real.pi / 2 ∧
      Real.cos (⨆ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ x₀},
        angle (gradient f x.1) (x.1 - x₀)) <
        (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
          ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖)⁻¹ ^ 2 := by
  intro A x₀ b f xOpp xOrth
  have hA_unit : IsUnit A.det := by simp [A]
  have hA_inv : A⁻¹ = 1 := by
    have h := Matrix.mul_nonsing_inv A hA_unit
    simpa only [A, one_mul] using h
  have hA_symm : A.IsSymm := Matrix.isSymm_one
  have hA_pd : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪Matrix.toEuclideanLin A v, v⟫_ℝ := by
    intro v hv
    rw [show A = 1 from rfl, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), gradient f y = y + b := by
    intro y
    have hg := gradient_quad_affine_shift hA_unit x₀ b y
    simpa only [f, A, x₀, hA_inv, Matrix.transpose_one, mul_one, toEuclideanLin_one_apply,
      zero_sub, sub_neg_eq_add] using hg
  have hxOpp_ne : xOpp ≠ x₀ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [xOpp, x₀] at h0
  have hgrad_opp : gradient f xOpp = (1 / 2 : ℝ) • unitVecE1 2 := by
    rw [hgrad]
    ext i
    fin_cases i <;> simp [xOpp, b]; norm_num
  have hang_opp : angle (gradient f xOpp) (xOpp - x₀) = Real.pi := by
    rw [hgrad_opp, show xOpp - x₀ = -((1 / 2 : ℝ) • unitVecE1 2) by
      simp [xOpp, x₀]; norm_num, angle_neg_right,
      angle_self (by
        intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp at h0)]
    ring
  have hxOrth_ne : xOrth ≠ x₀ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [xOrth, x₀] at h0
  have hgrad_orth : gradient f xOrth = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] := by
    rw [hgrad]
    ext i
    fin_cases i <;> simp [xOrth, b]; norm_num
  have hang_orth : angle (gradient f xOrth) (xOrth - x₀) = Real.pi / 2 := by
    have hinner : ⟪gradient f xOrth, xOrth - x₀⟫_ℝ = 0 := by
      rw [hgrad_orth, show xOrth - x₀ = xOrth by simp [x₀], PiLp.inner_apply, Fin.sum_univ_two]
      simp [xOrth]
      norm_num
    rw [angle, hinner, zero_div, Real.arccos_zero]
  have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ≠ x₀} := ⟨⟨xOpp, hxOpp_ne⟩⟩
  have hsup_eq_pi :
      (⨆ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ x₀}, angle (gradient f x.1) (x.1 - x₀)) =
        Real.pi := by
    apply le_antisymm
    · exact ciSup_le fun x ↦ angle_le_pi _ _
    · have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ x₀} ↦
          angle (gradient f x.1) (x.1 - x₀)) :=
        ⟨Real.pi, by rintro _ ⟨x, rfl⟩; exact angle_le_pi _ _⟩
      exact hang_opp ▸ le_ciSup hbdd ⟨xOpp, hxOpp_ne⟩
  have hop_one : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = 1 := by
    have hlin : (Matrix.toEuclideanLin A).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext v i
      simp [A]
    rw [hlin, ContinuousLinearMap.norm_id]
  have hop_inv : ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ = 1 := by
    simpa only [hA_inv] using hop_one
  refine ⟨hA_symm, hA_pd, hxOpp_ne, hang_opp, hxOrth_ne, hang_orth, ?_⟩
  rw [hsup_eq_pi, Real.cos_pi, hop_inv, hop_one]
  norm_num

end CompiledSourceErrata

end Papers.arxiv_2305_13134
