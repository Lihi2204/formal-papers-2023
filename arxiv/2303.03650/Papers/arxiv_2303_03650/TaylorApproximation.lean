module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_03650.AlphaAndRenyiProjections

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\chi^2$-Divergence Taylor Approximation and Approximate Triangle Inequalities

Formalizes Section 3.6 (`\label{subsec:approximate}`, Theorem 3.8 `\label{eq:approxf}`) of
Michael C. H. Choi and Geoffrey Wolfer, *Systematic Approaches to Generate Reversiblizations of
Markov Chains* (`arXiv:2303.03650v4`), verified under standard Lean axioms:

* **Scalar Taylor Expansion & Cubic Remainder**: automatic vanishing $f'(1) = 0$
  (`hasDerivAt_one_eq_zero_of_nonneg`, `deriv_one_eq_zero_of_nonneg`), integral Taylor formulas
  around $1$ (`taylor_integral_one_general`, `taylor_integral_one`), and sharp cubic bounds
  (`abs_sub_secondOrderTaylor_le_abs_cube`, `abs_sub_secondOrderTaylor_le_width_cube`).
* **Off-Diagonal Extrema, Jump Flux & $1$-Anchoring**: unanchored extrema (`maxOffDiagRatio`,
  `minOffDiagRatio`, `thirdDerivSupNorm`), $1$-anchored counterparts (`anchoredMinOffDiagRatio`,
  `anchoredMaxOffDiagRatio`, `anchoredThirdDerivSupNorm`), stationary jump flux (`totalJumpFlux`),
  and equal-flux anchoring
  (`minOffDiagRatio_le_one_and_one_le_maxOffDiagRatio_of_totalJumpFlux_eq`).
* **Taylor Approximation & Approximate Triangle Inequalities**: general and strictly convex bounds
  (`genFDiv_sub_chiSqDiv_le`, `genFDiv_sub_chiSqDiv_le_of_nonneg`,
  `genFDiv_approx_chiSq_of_strictConvexOn`), unit-flux specialization
  (`genFDiv_sub_chiSqDiv_le_of_flux_le_one`), equality at $L = M$ (`genFDiv_sub_chiSqDiv_self`),
  and approximate triangle bounds around $P_2$ (`genFDiv_approx_triangle_powerMeanRev_two`) and
  $P_{-1}$ (`genFDiv_approx_triangle_powerMeanRev_neg_one`).

## Main declarations

* `hasDerivAt_one_eq_zero_of_nonneg`, `deriv_one_eq_zero_of_nonneg`,
  `taylor_integral_one_general`, `taylor_integral_one`,
  `abs_sub_secondOrderTaylor_le_abs_cube`, `abs_sub_secondOrderTaylor_le_width_cube`.
* `totalJumpFlux`, `maxOffDiagRatio`, `minOffDiagRatio`, `thirdDerivSupNorm`,
  `anchoredMinOffDiagRatio`, `anchoredMaxOffDiagRatio`, `anchoredThirdDerivSupNorm`,
  `minOffDiagRatio_le_one_and_one_le_maxOffDiagRatio_of_totalJumpFlux_eq`.
* `genFDiv_sub_chiSqDiv_le`, `genFDiv_sub_chiSqDiv_le_of_nonneg`,
  `genFDiv_approx_chiSq_of_strictConvexOn`, `genFDiv_sub_chiSqDiv_le_of_flux_le_one`,
  `genFDiv_sub_chiSqDiv_self`, `genFDiv_approx_triangle_powerMeanRev_two`,
  `genFDiv_approx_triangle_powerMeanRev_neg_one`.
* `quarticChiSqDivGen`, `uniformReversibleFinTwo`,
  `unanchored_chiSq_approx_counterexample_finTwo`,
  `unscaled_chiSq_approx_counterexample_finThree`,
  `unitFlux_nonReversible_chiSq_approx_witness_finThree`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 3.6 (`\label{subsec:approximate}`, Theorem 3.8 `\label{eq:approxf}`, lines 1219–1262):
  Taylor expansion around $1$, $\chi^2$-divergence approximation of $D_f(L \Vert M)$, equality at
  $L = M$, and approximate triangle inequalities around $P_2$ and $P_{-1}$.

## Formalization notes

* In `\label{eq:approxf}` (lines 1226–1231 and proof line 1254), the Taylor remainder around $1$
  integrates from $1$ to $x = L(x, y) / M(x, y)$, requiring the ratio interval to contain $1$
  (`unanchored_chiSq_approx_counterexample_finTwo`), and summing over $x \ne y$ against
  $\pi(x) M(x, y)$ multiplies the cubic remainder by `totalJumpFlux π M`
  (`unscaled_chiSq_approx_counterexample_finThree`). Both factors reduce to the verbatim unscaled
  formula whenever `totalJumpFlux π M ≤ 1` and $\underline{m}(L, M) \le 1 \le \overline{m}(L, M)$
  (`genFDiv_sub_chiSqDiv_le_of_flux_le_one`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2303_03650

open Matrix ProbabilityTheory

/-! ### 1. Scalar Integral Taylor Expansion and Cubic Remainder Bound around $1$ -/

section ScalarTaylor

/-- If $f \ge 0$ on $(0, \infty)$, $f(1) = 0$, and $f$ is differentiable at $1$, then
`HasDerivAt f 0 1`. -/
theorem hasDerivAt_one_eq_zero_of_nonneg {f : ℝ → ℝ} (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hf1 : f 1 = 0) (hd : DifferentiableAt ℝ f 1) : HasDerivAt f 0 1 := by
  have hmin : IsLocalMin f 1 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht; exact hf1.symm ▸ hf_nn t ht
  simpa [hmin.deriv_eq_zero] using hd.hasDerivAt

/-- If $f \ge 0$ on $(0, \infty)$, $f(1) = 0$, and $f$ is differentiable at $1$, then
`deriv f 1 = 0`. -/
theorem deriv_one_eq_zero_of_nonneg {f : ℝ → ℝ} (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hf1 : f 1 = 0) (hd : DifferentiableAt ℝ f 1) : deriv f 1 = 0 :=
  (hasDerivAt_one_eq_zero_of_nonneg hf_nn hf1 hd).deriv

private lemma continuousOn_iteratedDeriv_Ioi {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hm : (m : WithTop ℕ∞) ≤ 3) :
    ContinuousOn (iteratedDeriv m f) (Set.Ioi 0) :=
  (hf.continuousOn_iteratedDerivWithin hm isOpen_Ioi.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm

private lemma hasDerivAt_iteratedDeriv_of_pos {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hm : (m : WithTop ℕ∞) < 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) t := by
  have hdiff : DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioi 0) :=
    (hf.differentiableOn_iteratedDerivWithin hm isOpen_Ioi.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  rw [iteratedDeriv_succ]; exact ((hdiff t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt

private lemma uIcc_one_subset_Ioi {x : ℝ} (hx : 0 < x) : Set.uIcc 1 x ⊆ Set.Ioi 0 :=
  fun _ ht ↦ (lt_min zero_lt_one hx).trans_le ht.1

/-- Integral-form second-order Taylor expansion of $f \in C^3(0, \infty)$ around $1$ ($x > 0$). -/
theorem taylor_integral_one_general {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    f x = f 1 + deriv f 1 * (x - 1) + (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2 +
      (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..x, (x - t) ^ 2 * iteratedDeriv 3 f t := by
  let G : ℝ → ℝ := fun t ↦
    f t + deriv f t * (x - t) + (1 / 2 : ℝ) * iteratedDeriv 2 f t * (x - t) ^ 2
  have hsub : Set.uIcc 1 x ⊆ Set.Ioi 0 := uIcc_one_subset_Ioi hx
  have hderiv : ∀ t ∈ Set.uIcc 1 x,
      HasDerivAt G ((1 / 2 : ℝ) * ((x - t) ^ 2 * iteratedDeriv 3 f t)) t := fun t ht ↦ by
    have ht0 : 0 < t := hsub ht
    have hd0 : HasDerivAt f (deriv f t) t := by
      simpa using hasDerivAt_iteratedDeriv_of_pos hf (m := 0) (by norm_num) ht0
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      simpa using hasDerivAt_iteratedDeriv_of_pos hf (m := 1) (by norm_num) ht0
    have hd2 := hasDerivAt_iteratedDeriv_of_pos hf (m := 2) (by norm_num) ht0
    have hsub1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hsub2 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 2) (2 * (x - t) * (-1)) t := by
      simpa [pow_one] using hsub1.fun_pow 2
    convert (hd0.add (hd1.mul hsub1)).add ((hd2.const_mul (1 / 2 : ℝ)).mul hsub2) using 1; ring
  have hc3 := (continuousOn_iteratedDeriv_Ioi hf (m := 3) (by norm_num)).mono hsub
  have hint : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ((x - t) ^ 2 * iteratedDeriv 3 f t)) MeasureTheory.volume 1 x :=
    (continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).pow 2).mul hc3)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hGx : G x = f x := by simp [G]
  have hG1 : G 1 = f 1 + deriv f 1 * (x - 1) + (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2 := by
    simp only [G]; ring
  linarith

/-- Integral-form Taylor expansion around $1$ when $f(1) = f'(1) = 0$. -/
theorem taylor_integral_one {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) {x : ℝ} (hx : 0 < x) :
    f x = (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2 +
      (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..x, (x - t) ^ 2 * iteratedDeriv 3 f t := by
  have h := taylor_integral_one_general hf hx; rw [hf1, hf'1] at h; linarith

/-- For $f \in C^3(0, \infty)$ and $0 < a$, `{|f^{(3)}(t)| : t ∈ [a, b]}` is bounded above. -/
theorem bddAbove_abs_iteratedDeriv_three_image_Icc {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) :
    BddAbove ((fun t ↦ |iteratedDeriv 3 f t|) '' Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ ht ↦ ha.trans_le ht.1
  exact (isCompact_Icc.image_of_continuousOn
    (((continuousOn_iteratedDeriv_Ioi hf (m := 3) (by norm_num)).mono hsub).abs)).bddAbove

/-- Pointwise bound $|f^{(3)}(t)| \le \sup_{s \in [a, b]} |f^{(3)}(s)|$ on $[a, b] \subseteq
(0, \infty)$. -/
theorem abs_iteratedDeriv_three_le_sSup_Icc {f : ℝ → ℝ} {a b t : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (ht : t ∈ Set.Icc a b) :
    |iteratedDeriv 3 f t| ≤ sSup ((fun s ↦ |iteratedDeriv 3 f s|) '' Set.Icc a b) :=
  le_csSup (bddAbove_abs_iteratedDeriv_three_image_Icc ha hf) (Set.mem_image_of_mem _ ht)

private lemma integral_sub_sq_eq (u v : ℝ) : ∫ t in u..v, (v - t) ^ 2 = (v - u) ^ 3 / 3 := by
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun s : ℝ ↦ -((v - s) ^ 3 / 3)) ((v - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ v - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub v
    convert ((h1.fun_pow 3).div_const 3).neg using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable u v)
  simp only [sub_self] at hftc; linarith [show (0 : ℝ) ^ 3 = 0 by norm_num]

/-- Sharp cubic Taylor remainder bound around $1$ on $[a, b] \subseteq (0, \infty)$ containing
$1$: $\bigl|f(x) - \frac{f''(1)}{2}(x - 1)^2\bigr| \le
\frac{1}{6}\bigl(\sup_{t \in [a, b]} |f^{(3)}(t)|\bigr)\,|x - 1|^3$. -/
theorem abs_sub_secondOrderTaylor_le_abs_cube {f : ℝ → ℝ} {a b x : ℝ} (ha : 0 < a)
    (h1 : 1 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |f x - (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2| ≤
      (1 / 6 : ℝ) * sSup ((fun t ↦ |iteratedDeriv 3 f t|) '' Set.Icc a b) * |x - 1| ^ 3 := by
  let M : ℝ := sSup ((fun t ↦ |iteratedDeriv 3 f t|) '' Set.Icc a b)
  have hdiff : f x - (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2 =
      (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..x, (x - t) ^ 2 * iteratedDeriv 3 f t := by
    linarith [taylor_integral_one hf hf1 hf'1 (ha.trans_le hx.1)]
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsub_ab : Set.uIcc 1 x ⊆ Set.Icc a b :=
    fun _ ht ↦ ⟨(le_min h1.1 hx.1).trans ht.1, ht.2.trans (max_le h1.2 hx.2)⟩
  rcases le_total 1 x with h1x | hx1
  · have hint : IntervalIntegrable (fun t ↦ M * (x - t) ^ 2) MeasureTheory.volume 1 x :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 1 x
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t ↦ (x - t) ^ 2 * iteratedDeriv 3 f t)
      (g := fun t ↦ M * (x - t) ^ 2) h1x
      (Filter.Eventually.of_forall fun t ht ↦ by
        have htab := hsub_ab (by rw [Set.uIcc_of_le h1x]; exact ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_three_le_sSup_Icc ha hf htab)
          (sq_nonneg _)) hint
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_sub_sq_eq 1 x] at hnorm
    rw [abs_of_nonneg (sub_nonneg.mpr h1x)]; linarith
  · rw [intervalIntegral.integral_symm x 1, abs_neg]
    have hint : IntervalIntegrable (fun t ↦ M * (t - x) ^ 2) MeasureTheory.volume x 1 :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable x 1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t ↦ (x - t) ^ 2 * iteratedDeriv 3 f t)
      (g := fun t ↦ M * (t - x) ^ 2) hx1
      (Filter.Eventually.of_forall fun t ht ↦ by
        have htab := hsub_ab (by rw [Set.uIcc_comm, Set.uIcc_of_le hx1]; exact ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          show (x - t) ^ 2 = (t - x) ^ 2 by ring, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_three_le_sSup_Icc ha hf htab)
          (sq_nonneg _)) hint
    have h_int_tx : ∫ t in x..(1 : ℝ), (t - x) ^ 2 = (1 - x) ^ 3 / 3 := by
      rw [show (fun t : ℝ ↦ (t - x) ^ 2) = fun t ↦ (x - t) ^ 2 by ext t; ring,
        intervalIntegral.integral_symm 1 x, integral_sub_sq_eq 1 x]; ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, h_int_tx] at hnorm
    have habs : |x - 1| = 1 - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)]
    rw [habs]; linarith

/-- Interval-width cubic Taylor remainder bound around $1$ on $[a, b] \subseteq (0, \infty)$
containing $1$. -/
theorem abs_sub_secondOrderTaylor_le_width_cube {f : ℝ → ℝ} {a b x : ℝ} (ha : 0 < a)
    (h1 : 1 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |f x - (iteratedDeriv 2 f 1 / 2) * (x - 1) ^ 2| ≤
      (1 / 6 : ℝ) * sSup ((fun t ↦ |iteratedDeriv 3 f t|) '' Set.Icc a b) * (b - a) ^ 3 := by
  refine (abs_sub_secondOrderTaylor_le_abs_cube ha h1 hx hf hf1 hf'1).trans ?_
  have hM_nn := (abs_nonneg _).trans (abs_iteratedDeriv_three_le_sSup_Icc ha hf h1)
  have hwidth : |x - 1| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, h1.2], by linarith [hx.2, h1.1]⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwidth 3)
    (mul_nonneg (by norm_num) hM_nn)

end ScalarTaylor

/-! ### 2. Off-Diagonal Ratio Extrema, Total Jump Flux, and $1$-Anchored Intervals -/

section OffDiagExtrema

/-- Finite set of off-diagonal state pairs $\{(x, y) \in X \times X : x \ne y\}$. -/
def offDiagPairs (X : Type*) [Fintype X] [DecidableEq X] : Finset (X × X) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2
/-- Definitional expansion of `offDiagPairs`. -/
theorem offDiagPairs_def (X : Type*) [Fintype X] [DecidableEq X] :
    offDiagPairs X = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := by rfl
/-- Membership in `offDiagPairs X` holds iff the two coordinates are distinct. -/
@[simp, grind =] theorem mem_offDiagPairs {X : Type*} [Fintype X] [DecidableEq X] {p : X × X} :
    p ∈ offDiagPairs X ↔ p.1 ≠ p.2 := by simp [offDiagPairs_def]
/-- On any nontrivial finite state space `X`, `offDiagPairs X` is nonempty. -/
theorem offDiagPairs_nonempty (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    (offDiagPairs X).Nonempty :=
  let ⟨x, y, hxy⟩ := exists_pair_ne X
  ⟨(x, y), mem_offDiagPairs.mpr hxy⟩

section ExtremaDefs
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Total stationary off-diagonal jump flux $\sum_{x \in X} \pi(x) \sum_{y \ne x} M(x, y)$. -/
def totalJumpFlux (π : X → ℝ) (M : Matrix X X ℝ) : ℝ :=
  ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y
/-- Definitional expansion of `totalJumpFlux`. -/
theorem totalJumpFlux_def (π : X → ℝ) (M : Matrix X X ℝ) :
    totalJumpFlux π M = ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y := by rfl
/-- Nonnegativity of `totalJumpFlux π M` for $\pi \ge 0$ and Markov generators $M$. -/
theorem totalJumpFlux_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) : 0 ≤ totalJumpFlux π M := by
  rw [totalJumpFlux_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) <|
    Finset.sum_nonneg fun y hy ↦ hM.offDiag (Finset.ne_of_mem_erase hy).symm
/-- For any Markov generator $M$, `totalJumpFlux π M = -∑ x, π x * M x x`. -/
theorem totalJumpFlux_eq_neg_sum_diag (π : X → ℝ) {M : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) : totalJumpFlux π M = -∑ x : X, π x * M x x := by
  rw [totalJumpFlux_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have herase := Finset.add_sum_erase Finset.univ (M x) (Finset.mem_univ x)
  rw [show ∑ y ∈ Finset.univ.erase x, M x y = -M x x by linarith [hM.row_sum x]]; ring
/-- Scalar homogeneity `totalJumpFlux π (c • M) = c * totalJumpFlux π M`. -/
@[simp, grind =] theorem totalJumpFlux_smul (π : X → ℝ) (c : ℝ) (M : Matrix X X ℝ) :
    totalJumpFlux π (c • M) = c * totalJumpFlux π M := by
  simp only [totalJumpFlux_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [Nontrivial X]

/-- Maximum off-diagonal rate ratio $\overline{m}(L, M) = \max_{x \ne y} L(x, y) / M(x, y)$. -/
noncomputable def maxOffDiagRatio (L M : Matrix X X ℝ) : ℝ :=
  (offDiagPairs X).sup' (offDiagPairs_nonempty X) fun p ↦ L p.1 p.2 / M p.1 p.2
/-- Definitional expansion of `maxOffDiagRatio`. -/
theorem maxOffDiagRatio_def (L M : Matrix X X ℝ) : maxOffDiagRatio L M =
    (offDiagPairs X).sup' (offDiagPairs_nonempty X) fun p ↦ L p.1 p.2 / M p.1 p.2 := by rfl
/-- Minimum off-diagonal rate ratio $\underline{m}(L, M) = \min_{x \ne y} L(x, y) / M(x, y)$. -/
noncomputable def minOffDiagRatio (L M : Matrix X X ℝ) : ℝ :=
  (offDiagPairs X).inf' (offDiagPairs_nonempty X) fun p ↦ L p.1 p.2 / M p.1 p.2
/-- Definitional expansion of `minOffDiagRatio`. -/
theorem minOffDiagRatio_def (L M : Matrix X X ℝ) : minOffDiagRatio L M =
    (offDiagPairs X).inf' (offDiagPairs_nonempty X) fun p ↦ L p.1 p.2 / M p.1 p.2 := by rfl
/-- Unanchored third-derivative supremum $\Vert f^{(3)} \Vert_\infty(L, M)$. -/
noncomputable def thirdDerivSupNorm (f : ℝ → ℝ) (L M : Matrix X X ℝ) : ℝ :=
  sSup ((fun t ↦ |iteratedDeriv 3 f t|) '' Set.Icc (minOffDiagRatio L M) (maxOffDiagRatio L M))
/-- Definitional expansion of `thirdDerivSupNorm`. -/
theorem thirdDerivSupNorm_def (f : ℝ → ℝ) (L M : Matrix X X ℝ) : thirdDerivSupNorm f L M =
    sSup ((fun t ↦ |iteratedDeriv 3 f t|) ''
      Set.Icc (minOffDiagRatio L M) (maxOffDiagRatio L M)) := by rfl
/-- $1$-anchored lower off-diagonal rate ratio $\min(1, \underline{m}(L, M))$. -/
noncomputable def anchoredMinOffDiagRatio (L M : Matrix X X ℝ) : ℝ := min 1 (minOffDiagRatio L M)
/-- Definitional expansion of `anchoredMinOffDiagRatio`. -/
theorem anchoredMinOffDiagRatio_def (L M : Matrix X X ℝ) :
    anchoredMinOffDiagRatio L M = min 1 (minOffDiagRatio L M) := by rfl
/-- $1$-anchored upper off-diagonal rate ratio $\max(1, \overline{m}(L, M))$. -/
noncomputable def anchoredMaxOffDiagRatio (L M : Matrix X X ℝ) : ℝ := max 1 (maxOffDiagRatio L M)
/-- Definitional expansion of `anchoredMaxOffDiagRatio`. -/
theorem anchoredMaxOffDiagRatio_def (L M : Matrix X X ℝ) :
    anchoredMaxOffDiagRatio L M = max 1 (maxOffDiagRatio L M) := by rfl
/-- $1$-anchored third-derivative supremum over the $1$-anchored ratio interval. -/
noncomputable def anchoredThirdDerivSupNorm (f : ℝ → ℝ) (L M : Matrix X X ℝ) : ℝ :=
  sSup ((fun t ↦ |iteratedDeriv 3 f t|) ''
    Set.Icc (anchoredMinOffDiagRatio L M) (anchoredMaxOffDiagRatio L M))
/-- Definitional expansion of `anchoredThirdDerivSupNorm`. -/
theorem anchoredThirdDerivSupNorm_def (f : ℝ → ℝ) (L M : Matrix X X ℝ) :
    anchoredThirdDerivSupNorm f L M = sSup ((fun t ↦ |iteratedDeriv 3 f t|) ''
      Set.Icc (anchoredMinOffDiagRatio L M) (anchoredMaxOffDiagRatio L M)) := by rfl

/-- Lower bound $\underline{m}(L, M) \le L(x, y) / M(x, y)$ for $x \ne y$. -/
theorem minOffDiagRatio_le_div (L M : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    minOffDiagRatio L M ≤ L x y / M x y := by
  rw [minOffDiagRatio_def]
  exact Finset.inf'_le (f := fun p ↦ L p.1 p.2 / M p.1 p.2) (b := (x, y))
    (mem_offDiagPairs.mpr hxy)
/-- Upper bound $L(x, y) / M(x, y) \le \overline{m}(L, M)$ for $x \ne y$. -/
theorem div_le_maxOffDiagRatio (L M : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    L x y / M x y ≤ maxOffDiagRatio L M := by
  rw [maxOffDiagRatio_def]
  exact Finset.le_sup' (f := fun p ↦ L p.1 p.2 / M p.1 p.2) (b := (x, y))
    (mem_offDiagPairs.mpr hxy)
/-- Ordering $\underline{m}(L, M) \le \overline{m}(L, M)$. -/
theorem minOffDiagRatio_le_maxOffDiagRatio (L M : Matrix X X ℝ) :
    minOffDiagRatio L M ≤ maxOffDiagRatio L M :=
  let ⟨_, _, hxy⟩ := exists_pair_ne X
  (minOffDiagRatio_le_div L M hxy).trans (div_le_maxOffDiagRatio L M hxy)
/-- Strict positivity $0 < \underline{m}(L, M)$ on `HasPosOffDiag` matrices. -/
theorem minOffDiagRatio_pos {L M : Matrix X X ℝ} (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    0 < minOffDiagRatio L M := by
  rw [minOffDiagRatio_def]
  exact (Finset.lt_inf'_iff (offDiagPairs_nonempty X)).mpr fun _ hp ↦
    div_pos (hL (mem_offDiagPairs.mp hp)) (hM (mem_offDiagPairs.mp hp))
/-- Strict positivity $0 < \mathrm{anchoredMinOffDiagRatio}(L, M)$ on `HasPosOffDiag` matrices. -/
theorem anchoredMinOffDiagRatio_pos {L M : Matrix X X ℝ} (hL : HasPosOffDiag L)
    (hM : HasPosOffDiag M) : 0 < anchoredMinOffDiagRatio L M := by
  rw [anchoredMinOffDiagRatio_def]; exact lt_min zero_lt_one (minOffDiagRatio_pos hL hM)
/-- The basepoint $1$ always belongs to the anchored ratio interval. -/
theorem one_mem_Icc_anchoredOffDiagRatio (L M : Matrix X X ℝ) :
    (1 : ℝ) ∈ Set.Icc (anchoredMinOffDiagRatio L M) (anchoredMaxOffDiagRatio L M) := by
  rw [anchoredMinOffDiagRatio_def, anchoredMaxOffDiagRatio_def]
  exact ⟨min_le_left _ _, le_max_left _ _⟩
/-- Every off-diagonal ratio $L(x, y) / M(x, y)$ ($x \ne y$) belongs to the anchored interval. -/
theorem div_mem_Icc_anchoredOffDiagRatio (L M : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    L x y / M x y ∈ Set.Icc (anchoredMinOffDiagRatio L M) (anchoredMaxOffDiagRatio L M) := by
  rw [anchoredMinOffDiagRatio_def, anchoredMaxOffDiagRatio_def]
  exact ⟨(min_le_right _ _).trans (minOffDiagRatio_le_div L M hxy),
    (div_le_maxOffDiagRatio L M hxy).trans (le_max_right _ _)⟩
/-- When $\underline{m}(L, M) \le 1$, `anchoredMinOffDiagRatio L M = minOffDiagRatio L M`. -/
@[grind =] theorem anchoredMinOffDiagRatio_eq_of_le_one {L M : Matrix X X ℝ}
    (hmin : minOffDiagRatio L M ≤ 1) : anchoredMinOffDiagRatio L M = minOffDiagRatio L M := by
  rw [anchoredMinOffDiagRatio_def]; exact min_eq_right hmin
/-- When $1 \le \overline{m}(L, M)$, `anchoredMaxOffDiagRatio L M = maxOffDiagRatio L M`. -/
@[grind =] theorem anchoredMaxOffDiagRatio_eq_of_one_le {L M : Matrix X X ℝ}
    (hmax : 1 ≤ maxOffDiagRatio L M) : anchoredMaxOffDiagRatio L M = maxOffDiagRatio L M := by
  rw [anchoredMaxOffDiagRatio_def]; exact max_eq_right hmax
/-- Equals `thirdDerivSupNorm` whenever $1 \in [\underline{m}(L, M), \overline{m}(L, M)]$. -/
theorem anchoredThirdDerivSupNorm_eq_of_mem_Icc (f : ℝ → ℝ) {L M : Matrix X X ℝ}
    (hmin : minOffDiagRatio L M ≤ 1) (hmax : 1 ≤ maxOffDiagRatio L M) :
    anchoredThirdDerivSupNorm f L M = thirdDerivSupNorm f L M := by
  rw [anchoredThirdDerivSupNorm_def, thirdDerivSupNorm_def,
    anchoredMinOffDiagRatio_eq_of_le_one hmin, anchoredMaxOffDiagRatio_eq_of_one_le hmax]
private lemma totalJumpFlux_lt_of_offDiag_lt {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {A B : Matrix X X ℝ} (hlt : ∀ ⦃x y : X⦄, x ≠ y → A x y < B x y) :
    totalJumpFlux π A < totalJumpFlux π B := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  have hy₀ : y₀ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hxy₀.symm, Finset.mem_univ y₀⟩
  rw [totalJumpFlux_def, totalJumpFlux_def]
  exact Finset.sum_lt_sum
    (fun x _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun y hy ↦ (hlt (Finset.ne_of_mem_erase hy).symm).le) (hπ x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_lt_mul_of_pos_left
      (Finset.sum_lt_sum (fun y hy ↦ (hlt (Finset.ne_of_mem_erase hy).symm).le)
        ⟨y₀, hy₀, hlt hxy₀⟩) (hπ x₀)⟩
/-- Equal jump flux ($\pi > 0$) forces $\underline{m}(L, M) \le 1 \le \overline{m}(L, M)$. -/
theorem minOffDiagRatio_le_one_and_one_le_maxOffDiagRatio_of_totalJumpFlux_eq {π : X → ℝ}
    (hπ : ∀ x, 0 < π x) {L M : Matrix X X ℝ} (hM : HasPosOffDiag M)
    (hflux : totalJumpFlux π L = totalJumpFlux π M) :
    minOffDiagRatio L M ≤ 1 ∧ 1 ≤ maxOffDiagRatio L M :=
  ⟨by by_contra hgt; push Not at hgt
      exact (totalJumpFlux_lt_of_offDiag_lt hπ fun _ _ hxy ↦
        (one_lt_div (hM hxy)).mp (hgt.trans_le (minOffDiagRatio_le_div L M hxy))).ne' hflux,
   by by_contra hlt; push Not at hlt
      exact (totalJumpFlux_lt_of_offDiag_lt hπ fun _ _ hxy ↦
        (div_lt_one (hM hxy)).mp ((div_le_maxOffDiagRatio L M hxy).trans_lt hlt)).ne hflux⟩

/-- Self-comparison identity $\overline{m}(L, L) = 1$ for positive off-diagonal matrices. -/
@[grind =] theorem maxOffDiagRatio_self {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    maxOffDiagRatio L L = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine le_antisymm ?_ ((div_self (hL hxy).ne').symm.le.trans (div_le_maxOffDiagRatio L L hxy))
  rw [maxOffDiagRatio_def]
  exact Finset.sup'_le _ _ fun p hp ↦ (div_self (hL (mem_offDiagPairs.mp hp)).ne').le
/-- Self-comparison identity $\underline{m}(L, L) = 1$ for positive off-diagonal matrices. -/
@[grind =] theorem minOffDiagRatio_self {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    minOffDiagRatio L L = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine le_antisymm ((minOffDiagRatio_le_div L L hxy).trans (div_self (hL hxy).ne').le) ?_
  rw [minOffDiagRatio_def]
  exact Finset.le_inf' _ _ fun p hp ↦ (div_self (hL (mem_offDiagPairs.mp hp)).ne').symm.le
/-- Self-comparison identity `anchoredMaxOffDiagRatio L L = 1` for `HasPosOffDiag L`. -/
@[grind =] theorem anchoredMaxOffDiagRatio_self {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    anchoredMaxOffDiagRatio L L = 1 := by
  rw [anchoredMaxOffDiagRatio_def, maxOffDiagRatio_self hL, max_self]
/-- Self-comparison identity `anchoredMinOffDiagRatio L L = 1` for `HasPosOffDiag L`. -/
@[grind =] theorem anchoredMinOffDiagRatio_self {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    anchoredMinOffDiagRatio L L = 1 := by
  rw [anchoredMinOffDiagRatio_def, minOffDiagRatio_self hL, min_self]
/-- Self-comparison width `anchoredMaxOffDiagRatio L L - anchoredMinOffDiagRatio L L = 0`. -/
@[grind =] theorem anchoredOffDiagRatio_sub_self {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    anchoredMaxOffDiagRatio L L - anchoredMinOffDiagRatio L L = 0 := by
  rw [anchoredMaxOffDiagRatio_self hL, anchoredMinOffDiagRatio_self hL, sub_self]

end ExtremaDefs
end OffDiagExtrema

/-! ### 3. $\chi^2$-Divergence Taylor Approximation and Approximate Triangle Inequalities -/

section ApproxTheorems
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

/-- **Taylor $\chi^2$ approximation of generator $f$-divergences**: approximates $D_f(L \Vert M)$
by $\frac{f''(1)}{2} D_{\chi^2}(L \Vert M)$ with $1$-anchored cubic remainder weighted by
`totalJumpFlux π M`. -/
theorem genFDiv_sub_chiSqDiv_le {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| ≤
      (1 / 6 : ℝ) * totalJumpFlux π M * anchoredThirdDerivSupNorm f L M *
        (anchoredMaxOffDiagRatio L M - anchoredMinOffDiagRatio L M) ^ 3 := by
  set a := anchoredMinOffDiagRatio L M; set b := anchoredMaxOffDiagRatio L M
  set K := (1 / 6 : ℝ) * anchoredThirdDerivSupNorm f L M * (b - a) ^ 3
  have ha : 0 < a := anchoredMinOffDiagRatio_pos hL hM
  have h1 : (1 : ℝ) ∈ Set.Icc a b := one_mem_Icc_anchoredOffDiagRatio L M
  have hrewrite : genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M =
      ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x,
        M x y * (f (L x y / M x y) - (iteratedDeriv 2 f 1 / 2) * (L x y / M x y - 1) ^ 2) := by
    rw [genFDiv_def, genChiSqDiv_def, genFDiv_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (iteratedDeriv 2 f 1 / 2) (π x), mul_assoc, ← mul_sub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg (π x * ·) (Finset.sum_congr rfl fun y _ ↦ by rw [chiSqDivGen_def]; ring)
  have hpull : (1 / 6 : ℝ) * totalJumpFlux π M * anchoredThirdDerivSupNorm f L M * (b - a) ^ 3 =
      ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y * K := by
    rw [totalJumpFlux_def]
    calc (1 / 6 : ℝ) * (∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y) *
            anchoredThirdDerivSupNorm f L M * (b - a) ^ 3
        = (∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y) * K := by dsimp only [K]; ring
      _ = ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, M x y * K := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc, Finset.sum_mul]
  rw [hrewrite, hpull]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hπ x)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun y hy ↦ ?_)) (hπ x)
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  rw [abs_mul, abs_of_nonneg (hM hxy).le]
  exact mul_le_mul_of_nonneg_left (abs_sub_secondOrderTaylor_le_width_cube ha h1
    (div_mem_Icc_anchoredOffDiagRatio L M hxy) hf hf1 hf'1) (hM hxy).le

/-- Standing-hypothesis corollary deriving `deriv f 1 = 0` from $f \ge 0$ on $(0, \infty)$. -/
theorem genFDiv_sub_chiSqDiv_le_of_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hf1 : f 1 = 0) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| ≤
      (1 / 6 : ℝ) * totalJumpFlux π M * anchoredThirdDerivSupNorm f L M *
        (anchoredMaxOffDiagRatio L M - anchoredMinOffDiagRatio L M) ^ 3 :=
  genFDiv_sub_chiSqDiv_le hπ hL hM hf hf1 <| deriv_one_eq_zero_of_nonneg hf_nn hf1
    ((hf.contDiffAt (Ioi_mem_nhds zero_lt_one)).differentiableAt (by norm_num))

/-- Strictly convex $C^3$ Taylor $\chi^2$ approximation and faithfulness package. -/
theorem genFDiv_approx_chiSq_of_strictConvexOn {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L M : Matrix X X ℝ} (hL_mk : L.IsMarkovGenerator) (hM_mk : M.IsMarkovGenerator)
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hf1 : f 1 = 0) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    deriv f 1 = 0 ∧ (L ≠ M → 0 < genFDiv π f L M) ∧
      |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| ≤
        (1 / 6 : ℝ) * totalJumpFlux π M * anchoredThirdDerivSupNorm f L M *
          (anchoredMaxOffDiagRatio L M - anchoredMinOffDiagRatio L M) ^ 3 := by
  have hf'0 := hasDerivAt_one_eq_zero_of_nonneg hf_nn hf1
    ((hf.contDiffAt (Ioi_mem_nhds zero_lt_one)).differentiableAt (by norm_num))
  refine ⟨hf'0.deriv, fun hne ↦ lt_of_le_of_ne
    (genFDiv_nonneg_of_posOffDiag (fun x ↦ (hπ x).le) hL hM hf_nn)
    (Ne.symm <| mt (genFDiv_eq_zero_iff_of_posOffDiag hπ hL_mk hM_mk hL hM hf1
      (fun _ ht ht1 ↦ pos_of_strictConvexOn_Ioi_hasDerivAt_one hf_sc hf1 hf'0 ht ht1)).mp hne),
    genFDiv_sub_chiSqDiv_le (fun x ↦ (hπ x).le) hL hM hf hf1 hf'0.deriv⟩

/-- **Unit-flux Taylor $\chi^2$ approximation**: holds without extra prefactors when
`totalJumpFlux π M ≤ 1` and $\underline{m}(L, M) \le 1 \le \overline{m}(L, M)$. -/
theorem genFDiv_sub_chiSqDiv_le_of_flux_le_one {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L M : Matrix X X ℝ} (hL : HasPosOffDiag L) (hM : HasPosOffDiag M)
    (hflux : totalJumpFlux π M ≤ 1) (hmin : minOffDiagRatio L M ≤ 1)
    (hmax : 1 ≤ maxOffDiagRatio L M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| ≤
      (1 / 6 : ℝ) * thirdDerivSupNorm f L M *
        (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 := by
  have hgen := genFDiv_sub_chiSqDiv_le hπ hL hM hf hf1 hf'1
  rw [anchoredThirdDerivSupNorm_eq_of_mem_Icc f hmin hmax,
    anchoredMinOffDiagRatio_eq_of_le_one hmin, anchoredMaxOffDiagRatio_eq_of_one_le hmax] at hgen
  have hsup_nn : 0 ≤ thirdDerivSupNorm f L M := by
    rw [thirdDerivSupNorm_def]; exact (abs_nonneg _).trans
      (abs_iteratedDeriv_three_le_sSup_Icc (minOffDiagRatio_pos hL hM) hf ⟨hmin, hmax⟩)
  have h16 : (1 / 6 : ℝ) * totalJumpFlux π M ≤ 1 / 6 := by linarith
  exact hgen.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h16 hsup_nn)
    (pow_nonneg (sub_nonneg.mpr (minOffDiagRatio_le_maxOffDiagRatio L M)) 3)

/-- Equality at $L = M$: both the approximation error and the cubic remainder vanish. -/
theorem genFDiv_sub_chiSqDiv_self (π : X → ℝ) {L : Matrix X X ℝ} (hL : HasPosOffDiag L)
    {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    |genFDiv π f L L - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L L| = 0 ∧
      (1 / 6 : ℝ) * totalJumpFlux π L * anchoredThirdDerivSupNorm f L L *
        (anchoredMaxOffDiagRatio L L - anchoredMinOffDiagRatio L L) ^ 3 = 0 ∧
      (1 / 6 : ℝ) * thirdDerivSupNorm f L L *
        (maxOffDiagRatio L L - minOffDiagRatio L L) ^ 3 = 0 := by
  refine ⟨?_, by rw [anchoredOffDiagRatio_sub_self hL]; ring,
    by rw [maxOffDiagRatio_self hL, minOffDiagRatio_self hL, sub_self]; ring⟩
  rw [genFDiv_self π hf1 L, genChiSqDiv_def, genFDiv_self π chiSqDivGen_one L]; norm_num

private lemma abs_sub_add_le_three_errors (d1 d2 d3 c q1 q2 q3 e1 e2 e3 : ℝ) (hpy : q1 = q2 + q3)
    (h1 : |d1 - c * q1| ≤ e1) (h2 : |d2 - c * q2| ≤ e2) (h3 : |d3 - c * q3| ≤ e3) :
    |d1 - (d2 + d3)| ≤ e1 + e2 + e3 := by
  rw [show d1 - (d2 + d3) = (d1 - c * q1) - (d2 - c * q2) - (d3 - c * q3) by rw [hpy]; ring]
  linarith [abs_sub (d1 - c * q1 - (d2 - c * q2)) (d3 - c * q3),
    abs_sub (d1 - c * q1) (d2 - c * q2)]

/-- **Approximate triangle inequality around the quadratic reversiblization $P_2$**. -/
theorem genFDiv_approx_triangle_powerMeanRev_two {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |genFDiv π f L Mbar -
        (genFDiv π f L (powerMeanRev π 2 L) + genFDiv π f (powerMeanRev π 2 L) Mbar)| ≤
      (1 / 6 : ℝ) * totalJumpFlux π Mbar * anchoredThirdDerivSupNorm f L Mbar *
          (anchoredMaxOffDiagRatio L Mbar - anchoredMinOffDiagRatio L Mbar) ^ 3 +
        (1 / 6 : ℝ) * totalJumpFlux π (powerMeanRev π 2 L) *
          anchoredThirdDerivSupNorm f L (powerMeanRev π 2 L) *
          (anchoredMaxOffDiagRatio L (powerMeanRev π 2 L) -
            anchoredMinOffDiagRatio L (powerMeanRev π 2 L)) ^ 3 +
        (1 / 6 : ℝ) * totalJumpFlux π Mbar *
          anchoredThirdDerivSupNorm f (powerMeanRev π 2 L) Mbar *
          (anchoredMaxOffDiagRatio (powerMeanRev π 2 L) Mbar -
            anchoredMinOffDiagRatio (powerMeanRev π 2 L) Mbar) ^ 3 := by
  have hπ_nn : ∀ x, 0 ≤ π x := fun x ↦ (hπ x).le
  have hP2_pos := hasPosOffDiag_powerMeanRev hπ 2 hL_pos
  exact abs_sub_add_le_three_errors _ _ _ (iteratedDeriv 2 f 1 / 2) _ _ _ _ _ _
    (genChiSqDiv_pythagorean_fStar hπ hL hL_pos hMbar)
    (genFDiv_sub_chiSqDiv_le hπ_nn hL_pos hMbar.hasPosOffDiag hf hf1 hf'1)
    (genFDiv_sub_chiSqDiv_le hπ_nn hL_pos hP2_pos hf hf1 hf'1)
    (genFDiv_sub_chiSqDiv_le hπ_nn hP2_pos hMbar.hasPosOffDiag hf hf1 hf'1)

/-- **Approximate triangle inequality around the Barker harmonic reversiblization $P_{-1}$**. -/
theorem genFDiv_approx_triangle_powerMeanRev_neg_one {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hf1 : f 1 = 0) (hf'1 : deriv f 1 = 0) :
    |genFDiv π f Mbar L -
        (genFDiv π f (powerMeanRev π (-1) L) L + genFDiv π f Mbar (powerMeanRev π (-1) L))| ≤
      (1 / 6 : ℝ) * totalJumpFlux π L * anchoredThirdDerivSupNorm f Mbar L *
          (anchoredMaxOffDiagRatio Mbar L - anchoredMinOffDiagRatio Mbar L) ^ 3 +
        (1 / 6 : ℝ) * totalJumpFlux π L *
          anchoredThirdDerivSupNorm f (powerMeanRev π (-1) L) L *
          (anchoredMaxOffDiagRatio (powerMeanRev π (-1) L) L -
            anchoredMinOffDiagRatio (powerMeanRev π (-1) L) L) ^ 3 +
        (1 / 6 : ℝ) * totalJumpFlux π (powerMeanRev π (-1) L) *
          anchoredThirdDerivSupNorm f Mbar (powerMeanRev π (-1) L) *
          (anchoredMaxOffDiagRatio Mbar (powerMeanRev π (-1) L) -
            anchoredMinOffDiagRatio Mbar (powerMeanRev π (-1) L)) ^ 3 := by
  have hπ_nn : ∀ x, 0 ≤ π x := fun x ↦ (hπ x).le
  have hPm1_pos := hasPosOffDiag_powerMeanRev hπ (-1) hL_pos
  have hpy : genChiSqDiv π Mbar L =
      genChiSqDiv π (powerMeanRev π (-1) L) L + genChiSqDiv π Mbar (powerMeanRev π (-1) L) := by
    linarith [genChiSqDiv_pythagorean_f hπ hL hL_pos hMbar]
  exact abs_sub_add_le_three_errors _ _ _ (iteratedDeriv 2 f 1 / 2) _ _ _ _ _ _ hpy
    (genFDiv_sub_chiSqDiv_le hπ_nn hMbar.hasPosOffDiag hL_pos hf hf1 hf'1)
    (genFDiv_sub_chiSqDiv_le hπ_nn hPm1_pos hL_pos hf hf1 hf'1)
    (genFDiv_sub_chiSqDiv_le hπ_nn hMbar.hasPosOffDiag hPm1_pos hf hf1 hf'1)

end ApproxTheorems

/-! ### 4. Compiling Real-Carrier Counterexamples and Intended-Domain Non-Vacuity -/

section CounterexamplesAndWitnesses

/-- Smooth strictly convex polynomial generator $f(t) = (t - 1)^2 + (t - 1)^4$. -/
def quarticChiSqDivGen (t : ℝ) : ℝ := (t - 1) ^ 2 + (t - 1) ^ 4
/-- Definitional expansion of `quarticChiSqDivGen`. -/
theorem quarticChiSqDivGen_def (t : ℝ) :
    quarticChiSqDivGen t = (t - 1) ^ 2 + (t - 1) ^ 4 := by rfl
/-- At $t = 1$, `quarticChiSqDivGen 1 = 0`. -/
@[simp, grind =] theorem quarticChiSqDivGen_one : quarticChiSqDivGen 1 = 0 := by
  simp [quarticChiSqDivGen_def]
/-- Global nonnegativity $0 \le \mathrm{quarticChiSqDivGen}(t)$. -/
theorem quarticChiSqDivGen_nonneg (t : ℝ) : 0 ≤ quarticChiSqDivGen t := by
  rw [quarticChiSqDivGen_def]; positivity
/-- Smoothness `ContDiff ℝ ⊤ quarticChiSqDivGen`. -/
theorem contDiff_quarticChiSqDivGen : ContDiff ℝ ⊤ quarticChiSqDivGen := by
  unfold quarticChiSqDivGen; fun_prop

private lemma hasDerivAt_quarticChiSqDivGen (t : ℝ) :
    HasDerivAt quarticChiSqDivGen (2 * (t - 1) + 4 * (t - 1) ^ 3) t := by
  unfold quarticChiSqDivGen
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  convert (hsub.fun_pow 2).add (hsub.fun_pow 4) using 1; ring

/-- First derivative formula `deriv quarticChiSqDivGen t = 2 * (t - 1) + 4 * (t - 1) ^ 3`. -/
theorem deriv_quarticChiSqDivGen (t : ℝ) :
    deriv quarticChiSqDivGen t = 2 * (t - 1) + 4 * (t - 1) ^ 3 :=
  (hasDerivAt_quarticChiSqDivGen t).deriv
/-- Vanishing first derivative `deriv quarticChiSqDivGen 1 = 0`. -/
@[simp, grind =] theorem deriv_quarticChiSqDivGen_one : deriv quarticChiSqDivGen 1 = 0 := by
  rw [deriv_quarticChiSqDivGen]; norm_num
/-- Second derivative formula `iteratedDeriv 2 quarticChiSqDivGen t = 2 + 12 * (t - 1) ^ 2`. -/
theorem iteratedDeriv_two_quarticChiSqDivGen (t : ℝ) :
    iteratedDeriv 2 quarticChiSqDivGen t = 2 + 12 * (t - 1) ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    funext deriv_quarticChiSqDivGen]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  exact (show HasDerivAt (fun s : ℝ ↦ 2 * (s - 1) + 4 * (s - 1) ^ 3) (2 + 12 * (t - 1) ^ 2) t by
    convert (hsub.const_mul 2).add ((hsub.fun_pow 3).const_mul 4) using 1; ring).deriv
/-- Second derivative at $1$: `iteratedDeriv 2 quarticChiSqDivGen 1 = 2`. -/
@[simp, grind =] theorem iteratedDeriv_two_quarticChiSqDivGen_one :
    iteratedDeriv 2 quarticChiSqDivGen 1 = 2 := by
  rw [iteratedDeriv_two_quarticChiSqDivGen]; norm_num
/-- Third derivative formula `iteratedDeriv 3 quarticChiSqDivGen t = 24 * (t - 1)`. -/
theorem iteratedDeriv_three_quarticChiSqDivGen (t : ℝ) :
    iteratedDeriv 3 quarticChiSqDivGen t = 24 * (t - 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    funext iteratedDeriv_two_quarticChiSqDivGen]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  exact (show HasDerivAt (fun s : ℝ ↦ 2 + 12 * (s - 1) ^ 2) (24 * (t - 1)) t by
    convert ((hsub.fun_pow 2).const_mul 12).const_add 2 using 1; ring).deriv
/-- Strict convexity of `quarticChiSqDivGen` on $(0, \infty)$. -/
theorem strictConvexOn_Ioi_quarticChiSqDivGen :
    StrictConvexOn ℝ (Set.Ioi 0) quarticChiSqDivGen := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    contDiff_quarticChiSqDivGen.continuous.continuousOn fun x _ y _ hxy ↦ ?_
  rw [deriv_quarticChiSqDivGen, deriv_quarticChiSqDivGen]
  linarith [Odd.strictMono_pow (n := 3) (by decide) (sub_lt_sub_right hxy 1)]

/-- Symmetric unit-flux Markov generator on `Fin 2` with jump rates $1$ and diagonal $-1$. -/
def uniformReversibleFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun x y ↦ if x = y then -1 else 1
/-- Definitional expansion of `uniformReversibleFinTwo`. -/
theorem uniformReversibleFinTwo_def :
    uniformReversibleFinTwo = Matrix.of fun x y : Fin 2 ↦ if x = y then -1 else 1 := by rfl

private lemma cyclicGeneratorFinThree_eq : cyclicGeneratorFinThree =
    Matrix.of fun x y : Fin 3 ↦ if x = y then -3 else if y = x + 1 then 2 else 1 := rfl
private lemma sum_erase_eq_sum_sub {Y : Type*} [Fintype Y] [DecidableEq Y] (x : Y)
    (g : Y → ℝ) : ∑ y ∈ Finset.univ.erase x, g y = (∑ y : Y, g y) - g x := by
  linarith [Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)]

private lemma minMaxOffDiagRatio_eq {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    {L M : Matrix Y Y ℝ} {lo hi : ℝ}
    (hb : ∀ p ∈ offDiagPairs Y, lo ≤ L p.1 p.2 / M p.1 p.2 ∧ L p.1 p.2 / M p.1 p.2 ≤ hi)
    {x₁ y₁ x₂ y₂ : Y} (hne₁ : x₁ ≠ y₁) (hlo : L x₁ y₁ / M x₁ y₁ ≤ lo)
    (hne₂ : x₂ ≠ y₂) (hhi : hi ≤ L x₂ y₂ / M x₂ y₂) :
    minOffDiagRatio L M = lo ∧ maxOffDiagRatio L M = hi :=
  ⟨le_antisymm ((minOffDiagRatio_le_div L M hne₁).trans hlo)
    (by rw [minOffDiagRatio_def]; exact Finset.le_inf' _ _ fun p hp ↦ (hb p hp).1),
   le_antisymm (by rw [maxOffDiagRatio_def]; exact Finset.sup'_le _ _ fun p hp ↦ (hb p hp).2)
    (hhi.trans (div_le_maxOffDiagRatio L M hne₂))⟩

private lemma isPosReversibleGenerator_uniformReversibleFinThree :
    IsPosReversibleGenerator (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) uniformReversibleFinThree := by
  have hpos : HasPosOffDiag uniformReversibleFinThree := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      first | exact (hxy rfl).elim | norm_num [uniformReversibleFinThree_def]
  exact ⟨⟨⟨hpos.isMetzler, fun x ↦ by
      fin_cases x <;> norm_num [Fin.sum_univ_three, uniformReversibleFinThree_def]⟩,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [uniformReversibleFinThree_def]⟩, hpos⟩

/-- **Counterexample 1 (Unanchored interval $[\underline{m}, \overline{m}]$ fails when
$1 \notin [\underline{m}, \overline{m}]$)**: on `Fin 2` with $\pi = (1/2, 1/2)$,
$M = \mathrm{uniformReversibleFinTwo}$ (`totalJumpFlux π M = 1`), and $L = 2 M$,
$\underline{m} = \overline{m} = 2$, so unanchored RHS $= 0$ while LHS $= 1 > 0$. -/
theorem unanchored_chiSq_approx_counterexample_finTwo :
    let π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let M := uniformReversibleFinTwo; let L := (2 : ℝ) • M; let f := quarticChiSqDivGen
    IsProbDist π ∧ IsPosReversibleGenerator π L ∧ IsPosReversibleGenerator π M ∧
      totalJumpFlux π M = 1 ∧ StrictConvexOn ℝ (Set.Ioi 0) f ∧ ContDiffOn ℝ 3 f (Set.Ioi 0) ∧
      minOffDiagRatio L M = 2 ∧ maxOffDiagRatio L M = 2 ∧
      (1 / 6 : ℝ) * thirdDerivSupNorm f L M * (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 =
        0 ∧
      |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| = 1 ∧
      (1 / 6 : ℝ) * thirdDerivSupNorm f L M * (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 <
        |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| := by
  let π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let M := uniformReversibleFinTwo; let L := (2 : ℝ) • M
  have hM_pos : HasPosOffDiag M := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      first | exact (hxy rfl).elim | norm_num [M, uniformReversibleFinTwo_def]
  have hM : IsPosReversibleGenerator π M :=
    ⟨⟨⟨hM_pos.isMetzler, fun x ↦ by
        fin_cases x <;> norm_num [Fin.sum_univ_two, M, uniformReversibleFinTwo_def]⟩,
      fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [π, M, uniformReversibleFinTwo_def]⟩,
      hM_pos⟩
  have hflux : totalJumpFlux π M = 1 := by
    simp_rw [totalJumpFlux_def, sum_erase_eq_sum_sub]
    norm_num [Fin.sum_univ_two, π, M, uniformReversibleFinTwo_def]
  obtain ⟨hmin, hmax⟩ := minMaxOffDiagRatio_eq (L := L) (M := M) (lo := 2) (hi := 2)
    (fun ⟨x, y⟩ hp ↦ by
      have hxy := mem_offDiagPairs.mp hp; fin_cases x <;> fin_cases y <;>
        first | exact (hxy rfl).elim | norm_num [L, M, uniformReversibleFinTwo_def])
    (by decide : (0 : Fin 2) ≠ 1) (by norm_num [L, M, uniformReversibleFinTwo_def])
    (by decide : (0 : Fin 2) ≠ 1) (by norm_num [L, M, uniformReversibleFinTwo_def])
  have hrhs : (1 / 6 : ℝ) * thirdDerivSupNorm quarticChiSqDivGen L M *
      (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 = 0 := by rw [hmin, hmax]; ring
  have hlhs : |genFDiv π quarticChiSqDivGen L M -
      (iteratedDeriv 2 quarticChiSqDivGen 1 / 2) * genChiSqDiv π L M| = 1 := by
    rw [iteratedDeriv_two_quarticChiSqDivGen_one]
    simp_rw [genChiSqDiv_def, genFDiv_def, sum_erase_eq_sum_sub]
    norm_num [Fin.sum_univ_two, π, L, M, uniformReversibleFinTwo_def, quarticChiSqDivGen_def,
      chiSqDivGen_def]
  exact ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, hM.smul two_pos, hM, hflux,
    strictConvexOn_Ioi_quarticChiSqDivGen,
    (contDiff_quarticChiSqDivGen.of_le le_top).contDiffOn, hmin, hmax, hrhs, hlhs, by linarith⟩

/-- **Counterexample 2 (Omitted `totalJumpFlux π M` factor fails even when
$1 \in [\underline{m}, \overline{m}]$)**: on `Fin 3` with uniform $\pi$,
$L = 5 \cdot \mathrm{cyclicGeneratorFinThree}$, and
$M = 5 \cdot \mathrm{uniformReversibleFinThree}$, $\underline{m} = 1 \le 1 \le 2 = \overline{m}$
and unscaled RHS $= 4$, whereas LHS $= 5 > 4$. -/
theorem unscaled_chiSq_approx_counterexample_finThree :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ); let f := quarticChiSqDivGen
    let L := (5 : ℝ) • cyclicGeneratorFinThree; let M := (5 : ℝ) • uniformReversibleFinThree
    IsProbDist π ∧ L.IsMarkovGenerator ∧ HasPosOffDiag L ∧ π ᵥ* L = 0 ∧
      IsPosReversibleGenerator π M ∧ StrictConvexOn ℝ (Set.Ioi 0) f ∧
      ContDiffOn ℝ 3 f (Set.Ioi 0) ∧ minOffDiagRatio L M = 1 ∧ maxOffDiagRatio L M = 2 ∧
      thirdDerivSupNorm f L M = 24 ∧
      (1 / 6 : ℝ) * thirdDerivSupNorm f L M * (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 =
        4 ∧
      |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| = 5 ∧
      (1 / 6 : ℝ) * thirdDerivSupNorm f L M * (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 <
        |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| := by
  obtain ⟨hπ_prob, _, hC_mk, hC_pos, hC_stat, _, _⟩ := cyclicGeneratorFinThree_properties
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let L := (5 : ℝ) • cyclicGeneratorFinThree; let M := (5 : ℝ) • uniformReversibleFinThree
  have hL_stat : π ᵥ* L = 0 := by
    ext y; have hy : (π ᵥ* cyclicGeneratorFinThree) y = 0 := congrFun hC_stat y
    simp only [L, Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul] at hy ⊢
    calc ∑ x : Fin 3, π x * (5 * cyclicGeneratorFinThree x y)
        = 5 * ∑ x : Fin 3, π x * cyclicGeneratorFinThree x y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hy, mul_zero]
  obtain ⟨hmin, hmax⟩ := minMaxOffDiagRatio_eq (L := L) (M := M) (lo := 1) (hi := 2)
    (fun ⟨x, y⟩ hp ↦ by
      have hxy := mem_offDiagPairs.mp hp; fin_cases x <;> fin_cases y <;> first
        | exact (hxy rfl).elim
        | norm_num [L, M, cyclicGeneratorFinThree_eq, uniformReversibleFinThree_def])
    (by decide : (1 : Fin 3) ≠ 0)
    (by norm_num [L, M, cyclicGeneratorFinThree_eq, uniformReversibleFinThree_def])
    (by decide : (0 : Fin 3) ≠ 1)
    (by norm_num [L, M, cyclicGeneratorFinThree_eq, uniformReversibleFinThree_def])
  have hsup : thirdDerivSupNorm quarticChiSqDivGen L M = 24 := by
    rw [thirdDerivSupNorm_def, hmin, hmax]
    refine IsGreatest.csSup_eq ⟨⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
    · dsimp only; rw [iteratedDeriv_three_quarticChiSqDivGen]; norm_num
    · rintro _ ⟨t, ht, rfl⟩; dsimp only
      rw [iteratedDeriv_three_quarticChiSqDivGen,
        abs_of_nonneg (by linarith [ht.1] : 0 ≤ 24 * (t - 1))]; linarith [ht.2]
  have hrhs : (1 / 6 : ℝ) * thirdDerivSupNorm quarticChiSqDivGen L M *
      (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 = 4 := by rw [hsup, hmin, hmax]; norm_num
  have hlhs : |genFDiv π quarticChiSqDivGen L M -
      (iteratedDeriv 2 quarticChiSqDivGen 1 / 2) * genChiSqDiv π L M| = 5 := by
    rw [iteratedDeriv_two_quarticChiSqDivGen_one]
    simp_rw [genChiSqDiv_def, genFDiv_def, sum_erase_eq_sum_sub]
    norm_num [Fin.sum_univ_three, π, L, M, cyclicGeneratorFinThree_eq,
      uniformReversibleFinThree_def, quarticChiSqDivGen_def, chiSqDivGen_def]
  exact ⟨hπ_prob, hC_mk.smul (by norm_num), hC_pos.smul (by norm_num), hL_stat,
    isPosReversibleGenerator_uniformReversibleFinThree.smul (by norm_num),
    strictConvexOn_Ioi_quarticChiSqDivGen,
    (contDiff_quarticChiSqDivGen.of_le le_top).contDiffOn, hmin, hmax, hsup, hrhs, hlhs,
    by linarith⟩

/-- **Joint intended-domain non-vacuity witness**: non-reversible unit-flux generators on `Fin 3`
jointly inhabiting `genFDiv_sub_chiSqDiv_le_of_flux_le_one` and both approximate triangle
inequalities. -/
theorem unitFlux_nonReversible_chiSq_approx_witness_finThree :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ); let f := quarticChiSqDivGen
    let L := (1 / 3 : ℝ) • cyclicGeneratorFinThree
    let M := (1 / 2 : ℝ) • uniformReversibleFinThree
    IsProbDist π ∧ L.IsMarkovGenerator ∧ HasPosOffDiag L ∧ ¬ IsReversibleGenerator π L ∧
      IsPosReversibleGenerator π M ∧ totalJumpFlux π L = 1 ∧ totalJumpFlux π M = 1 ∧
      minOffDiagRatio L M ≤ 1 ∧ 1 ≤ maxOffDiagRatio L M ∧ 0 < genFDiv π f L M ∧
      |genFDiv π f L M - (iteratedDeriv 2 f 1 / 2) * genChiSqDiv π L M| ≤
        (1 / 6 : ℝ) * thirdDerivSupNorm f L M *
          (maxOffDiagRatio L M - minOffDiagRatio L M) ^ 3 := by
  obtain ⟨hπ_prob, hπ_pos, hC_mk, hC_pos, _, hC_notrev, _⟩ := cyclicGeneratorFinThree_properties
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let L := (1 / 3 : ℝ) • cyclicGeneratorFinThree; let M := (1 / 2 : ℝ) • uniformReversibleFinThree
  have hL_mk : L.IsMarkovGenerator := hC_mk.smul (by norm_num)
  have hL_pos : HasPosOffDiag L := hC_pos.smul (by norm_num)
  have hL_notrev : ¬ IsReversibleGenerator π L := fun hrev ↦ hC_notrev <| by
    have h3L : (3 : ℝ) • L = cyclicGeneratorFinThree := by
      ext x y; simp [L, Matrix.smul_apply, smul_eq_mul]
    exact h3L ▸ hrev.smul (c := 3) (by norm_num)
  have hM : IsPosReversibleGenerator π M :=
    isPosReversibleGenerator_uniformReversibleFinThree.smul (c := 1 / 2) (by norm_num)
  have hfluxL : totalJumpFlux π L = 1 := by
    simp_rw [totalJumpFlux_def, sum_erase_eq_sum_sub]
    norm_num [Fin.sum_univ_three, π, L, cyclicGeneratorFinThree_eq]
  have hfluxM : totalJumpFlux π M = 1 := by
    simp_rw [totalJumpFlux_def, sum_erase_eq_sum_sub]
    norm_num [Fin.sum_univ_three, π, M, uniformReversibleFinThree_def]
  obtain ⟨hmin, hmax⟩ := minOffDiagRatio_le_one_and_one_le_maxOffDiagRatio_of_totalJumpFlux_eq
    hπ_pos hM.hasPosOffDiag (hfluxL.trans hfluxM.symm)
  have hf_c3 : ContDiffOn ℝ 3 quarticChiSqDivGen (Set.Ioi 0) :=
    (contDiff_quarticChiSqDivGen.of_le le_top).contDiffOn
  have hpkg := genFDiv_approx_chiSq_of_strictConvexOn hπ_pos hL_mk hM.isMarkovGenerator
    hL_pos hM.hasPosOffDiag strictConvexOn_Ioi_quarticChiSqDivGen hf_c3 quarticChiSqDivGen_one
    (fun t _ ↦ quarticChiSqDivGen_nonneg t)
  exact ⟨hπ_prob, hL_mk, hL_pos, hL_notrev, hM, hfluxL, hfluxM, hmin, hmax,
    hpkg.2.1 (fun heq ↦ hL_notrev (heq ▸ hM.isReversibleGenerator)),
    genFDiv_sub_chiSqDiv_le_of_flux_le_one (fun x ↦ (hπ_pos x).le) hL_pos hM.hasPosOffDiag
      hfluxM.le hmin hmax hf_c3 quarticChiSqDivGen_one deriv_quarticChiSqDivGen_one⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2303_03650
