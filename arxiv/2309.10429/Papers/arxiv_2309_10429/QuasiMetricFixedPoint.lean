module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran D. Mitrovic, Ivan D. Arandjelovic,
   "Some fixed points results for extended nonlinear contractions defined on $d-CS$ spaces",
   arXiv:2309.10429, https://arxiv.org/abs/2309.10429. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10429.ComparisonFunctions
public import Papers.arxiv_2309_10429.DCSpaces

import Mathlib.Tactic

/-!
# Fixed Point Results for Extended Nonlinear Contractions on Quasi-Metric Spaces

This module formalizes under standard Lean axioms Section 5 of Aranđelović and Mitrović
(`arXiv:2309.10429`), establishing fixed-point existence, uniqueness, and global Picard-iterate
convergence for extended nonlinear contractions governed by comparison functions in $\Phi$ on
complete quasi-metric spaces.

Because an asymmetric quasi-metric space $(X, d)$ satisfies only the oriented triangle inequality
$d(x, y) \le d(x, z) + d(z, y)$ and need not satisfy `(JMS)`, the quasi-metric fixed-point theorem
requires a direct oriented-triangle analysis of both forward steps $d(x_n, x_{n+1})$ and backward
steps $d(x_{n+1}, x_n)$, combined with a two-step contraction bound controlled by
$\limsup_{t \to \varepsilon^+} \phi^2(t) < \varepsilon$ for a monotone envelope $\phi \in \Phi$.

## Main declarations

* `Papers.arxiv_2309_10429.halfPhi`: the linear comparison function $t \mapsto t / 2$ in $\Phi$.
* `Papers.arxiv_2309_10429.satisfiesW3_of_quasiMetric_le_mul`,
  `satisfiesW3_wilsonQuasiMetric`, `satisfiesW3_of_isMetricDist`: criteria ensuring sequential
  $d$-limit uniqueness `(W3)` on quasi-symmetric quasi-metrics (including Wilson's asymmetric
  quasi-metric on $\mathbb{R}$) and metric distances.
* `Papers.arxiv_2309_10429.tendsto_picardIter_succ_zero_of_quasiMetric_extended_memPhi`,
  `tendsto_picardIter_pred_zero_of_quasiMetric_extended_memPhi`,
  `isLeftCauchy_picardIter_of_quasiMetric_extended_memPhi`,
  `tendsto_dist_picardIter_zero_of_quasiMetric_extended_memPhi`,
  `subsingleton_fixedPt_of_quasiMetric_extended_memPhi`: orbit step decay, left Cauchy property,
  asymptotic orbit coalescence, and fixed-point uniqueness on any quasi-metric space.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi`:
  repaired extended nonlinear contraction fixed-point theorem on nonempty left-complete
  quasi-metric spaces satisfying `(W3)`.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_completeQuasiMetric_single_memPhi`,
  `existsUnique_fixedPt_of_completeQuasiMetric_nonlinear_memPhi`,
  `existsUnique_fixedPt_of_completeQuasiMetric_contraction`,
  `existsUnique_fixedPt_of_completeQuasiMetric_iterate_extended_memPhi`: specializations to single
  comparison functions, nonlinear contractions, Banach contractions, and positive iterates.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_wilsonQuasiMetric_extended_memPhi`,
  `existsUnique_fixedPt_of_quasiSymmetric_completeQuasiMetric_extended_memPhi`,
  `existsUnique_fixedPt_of_completeMetricSpace_extended_memPhi`: Pasicki-type continuity-free
  fixed-point theorems on quasi-symmetric complete quasi-metric spaces and complete metric spaces.
* `Papers.arxiv_2309_10429.iocWilsonQuasiMetric`,
  `errata_thm5_1_incomplete_counterexample`: counterexample on $(0, 1]$ with Wilson's quasi-metric
  showing necessity of left completeness.
* `Papers.arxiv_2309_10429.natTailQuasiMetric`,
  `errata_thm5_1_complete_not_w3_counterexample`: counterexample on $\mathbb{N}$ showing necessity
  of `(W3)` even on a left-complete quasi-metric space with a left sequentially $d$-continuous
  Banach contraction.
* `Papers.arxiv_2309_10429.wilsonExtendedMap`,
  `exists_wilsonQuasiMetric_extended_contraction_witness`: concrete asymmetric witness on
  $(\mathbb{R}, d_{\mathrm{Wilson}})$ with `truncatedHalfPhi` satisfying all hypotheses of the
  repaired theorem while strictly violating `IsNonlinearContraction`.

## Source correspondence

* Section 5, Theorem 5.1:
  `tendsto_picardIter_succ_zero_of_quasiMetric_extended_memPhi`,
  `tendsto_picardIter_pred_zero_of_quasiMetric_extended_memPhi`,
  `isLeftCauchy_picardIter_of_quasiMetric_extended_memPhi`,
  `tendsto_dist_picardIter_zero_of_quasiMetric_extended_memPhi`,
  `subsingleton_fixedPt_of_quasiMetric_extended_memPhi`,
  `existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi`,
  `errata_thm5_1_incomplete_counterexample`,
  `errata_thm5_1_complete_not_w3_counterexample`.
* Section 5, Remark 5.2 (Pasicki extensions `\cite{LP1}`, `\cite{LP2}`):
  `existsUnique_fixedPt_of_quasiSymmetric_completeQuasiMetric_extended_memPhi`,
  `existsUnique_fixedPt_of_wilsonQuasiMetric_extended_memPhi`,
  `existsUnique_fixedPt_of_completeMetricSpace_extended_memPhi`,
  `exists_wilsonQuasiMetric_extended_contraction_witness`.

## Formalization Notes

* Section 5, Theorem 5.1 (`\label{T5.1}`, `arXiv:2309.10429`, lines 540–548 and 625):
  1. Line 540 states `"Let (X, d) be a quasi-metric space"`, omitting left completeness, which is
     explicitly used on line 625 (`"It is convergent because (X, d) is complete"`). On $(0, 1]$
     with `iocWilsonQuasiMetric`, $f(x) = x / 2$ satisfies all stated hypotheses (plus `(W3)`)
     with $\psi_1 = \psi_2 = \psi_3 = (\cdot / 2) \in \Phi$ and has no fixed point
     (`errata_thm5_1_incomplete_counterexample`).
  2. Line 625 deduces $f(y) = y$ from $\lim^d x_n = y$ via left sequential $d$-continuity, which
     yields $\lim^d x_{n+1} = f(y)$ alongside $\lim^d x_{n+1} = y$; identifying $f(y)$ with $y$
     requires sequential limit uniqueness `(W3)`. On $\mathbb{N}$ with
     $d(x, y) = 2^{-x}$ for $x \ne y$ (`natTailQuasiMetric`), $(\mathbb{N}, d)$ is a left-complete
     quasi-metric space and $f(x) = x + 1$ is a left sequentially $d$-continuous $1/2$-contraction
     with no fixed point (`errata_thm5_1_complete_not_w3_counterexample`). Adding
     `IsCompleteQuasiMetric d` and `SatisfiesW3 d` (or quasi-symmetry $d(y, x) \le C d(x, y)$,
     which implies `(W3)` and removes the continuity hypothesis) makes Theorem 5.1 valid.
-/

@[expose] public section

open scoped NNReal Topology
open Filter Set Function

namespace Papers.arxiv_2309_10429

/-! ### Linear comparison function `halfPhi` and quasi-metric `(W3)` criteria -/

/-- The linear comparison function `t ↦ t / 2` on `ℝ≥0`. -/
noncomputable def halfPhi (t : ℝ≥0) : ℝ≥0 :=
  t / 2

/-- Definitional unfolding of `halfPhi`. -/
theorem halfPhi_def (t : ℝ≥0) : halfPhi t = t / 2 :=
  rfl

/-- Evaluation of `halfPhi`. -/
@[simp, grind =]
theorem halfPhi_apply (t : ℝ≥0) : halfPhi t = t / 2 :=
  rfl

/-- `halfPhi` is monotone non-decreasing on `ℝ≥0`. -/
theorem monotone_halfPhi : Monotone halfPhi :=
  fun _ _ hab ↦ div_le_div_of_nonneg_right hab zero_le

/-- `halfPhi` is a comparison function. -/
theorem isComparisonFun_halfPhi : IsComparisonFun halfPhi := by
  rw [isComparisonFun_iff]
  exact ⟨by simp, fun r hr ↦ NNReal.half_lt_self hr.ne'⟩

/-- `halfPhi` belongs to the comparison-function class `Φ` (`MemPhi`). -/
theorem memPhi_halfPhi : MemPhi halfPhi := by
  refine MemPhi.of_isComparisonFun isComparisonFun_halfPhi
    (fun r hr ↦
      (leftLimsup_le_of_monotone monotone_halfPhi hr).trans_lt (isComparisonFun_halfPhi.lt_self hr))
    fun s hs hlim ↦ ?_
  have hcont : ContinuousWithinAt halfPhi (Ioi s) s :=
    (continuous_id.div_const (2 : ℝ≥0)).continuousWithinAt
  rw [rightLimsup_eq_of_continuousWithinAt hcont] at hlim
  exact absurd hlim (isComparisonFun_halfPhi.lt_self hs).ne

/-- Any quasi-metric space satisfying a reverse linear bound `d y x ≤ C * d x y`
automatically satisfies sequential limit uniqueness `(W3)`. -/
theorem satisfiesW3_of_quasiMetric_le_mul {X : Type*} {d : X → X → ℝ} (hd : IsQuasiMetric d)
    {C : ℝ} (hle : ∀ x y : X, d y x ≤ C * d x y) :
    SatisfiesW3 d := by
  rw [satisfiesW3_iff]
  intro u x y hux huy
  rw [dConvergesTo_iff] at hux huy
  have hzero : Tendsto (fun n ↦ C * d (u n) x + d (u n) y) atTop (𝓝 0) := by
    simpa using (hux.const_mul C).add huy
  have hbound : ∀ n : ℕ, d x y ≤ C * d (u n) x + d (u n) y := by
    intro n
    have htri : d x y ≤ d x (u n) + d (u n) y := hd.a3 x y (u n)
    linarith [hle (u n) x]
  have hle0 : d x y ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hbound
  have heq0 : d x y = 0 := le_antisymm hle0 (hd.nonneg x y)
  exact (hd.a1 x y).mp heq0

/-- Every metric distance satisfies `(W3)`. -/
theorem satisfiesW3_of_isMetricDist {X : Type*} {d : X → X → ℝ} (hd : IsMetricDist d) :
    SatisfiesW3 d := by
  refine satisfiesW3_of_quasiMetric_le_mul hd.isQuasiMetric (C := 1) fun x y ↦ ?_
  have hsymm : d y x = d x y := hd.2.2.1 y x
  linarith

/-- Reversed-argument linear bound for Wilson's asymmetric quasi-metric:
`wilsonQuasiMetric y x ≤ 3 * wilsonQuasiMetric x y`. -/
theorem wilsonQuasiMetric_symm_le (x y : ℝ) :
    wilsonQuasiMetric y x ≤ 3 * wilsonQuasiMetric x y := by
  have h1 : wilsonQuasiMetric y x ≤ (3 / 2 : ℝ) * |x - y| :=
    wilsonQuasiMetric_le_three_div_two_mul_abs_sub y x
  have h2 : |y - x| ≤ 2 * wilsonQuasiMetric x y :=
    abs_sub_le_two_mul_wilsonQuasiMetric x y
  rw [abs_sub_comm] at h1
  linarith

/-- Wilson's asymmetric quasi-metric on `ℝ` satisfies `(W3)`. -/
theorem satisfiesW3_wilsonQuasiMetric : SatisfiesW3 wilsonQuasiMetric :=
  satisfiesW3_of_quasiMetric_le_mul isQuasiMetric_wilsonQuasiMetric wilsonQuasiMetric_symm_le

/-! ### Internal `ℝ≥0` envelope and orbit estimates for extended `Φ`-contractions -/

section InternalHelpers

variable {X : Type*} {d : X → X → ℝ}

private noncomputable def nnDist (d : X → X → ℝ) (x y : X) : ℝ≥0 :=
  Real.toNNReal (d x y)

private lemma coe_nnDist (hd : IsNonnegDist d) (x y : X) :
    (nnDist d x y : ℝ) = d x y :=
  Real.coe_toNNReal (d x y) (hd x y)

private lemma nnDist_self_of_a1 (ha1 : SatisfiesA1 d) (x : X) :
    nnDist d x x = 0 := by
  simp [nnDist, ha1.self x]

private lemma nnDist_triangle (hd : IsNonnegDist d) (ha3 : SatisfiesA3 d) (x y z : X) :
    nnDist d x y ≤ nnDist d x z + nnDist d z y := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnDist hd, coe_nnDist hd, coe_nnDist hd]
  exact ha3 x y z

private lemma tendsto_dist_zero_iff_nnDist (hd : IsNonnegDist d) {u v : ℕ → X} :
    Tendsto (fun n ↦ d (u n) (v n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ nnDist d (u n) (v n)) atTop (𝓝 0) := by
  have hfun : (fun n ↦ d (u n) (v n)) = fun n ↦ (nnDist d (u n) (v n) : ℝ) := by
    funext n
    exact (coe_nnDist hd (u n) (v n)).symm
  have hcoe : Tendsto (fun n ↦ (nnDist d (u n) (v n) : ℝ)) atTop (𝓝 ((0 : ℝ≥0) : ℝ)) ↔
      Tendsto (fun n ↦ nnDist d (u n) (v n)) atTop (𝓝 0) :=
    NNReal.tendsto_coe
  rw [hfun, NNReal.coe_zero] at *
  exact hcoe

private lemma exists_monotone_envelope_of_extended_memPhi {f : X → X}
    {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0} (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    ∃ ϕ : ℝ≥0 → ℝ≥0, Monotone ϕ ∧ MemPhi ϕ ∧ ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))) := by
  obtain ⟨ϕ, hmono, hϕ, hdom⟩ := exists_monotone_memPhi_le_three hψ₁ hψ₂ hψ₃
  refine ⟨ϕ, hmono, hϕ, fun x y ↦ ?_⟩
  rw [nnDist, Real.toNNReal_le_iff_le_coe]
  have h1 := (hdom (nnDist d x y)).1
  have h2 := (hdom (nnDist d x (f x))).2.1
  have h3 := (hdom (nnDist d y (f y))).2.2
  have hmax :
      max (ψ₁ (nnDist d x y) : ℝ) (max (ψ₂ (nnDist d x (f x)) : ℝ) (ψ₃ (nnDist d y (f y)) : ℝ)) ≤
        ((max (ϕ (nnDist d x y))
          (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))) : ℝ≥0) : ℝ) := by
    push_cast
    exact max_le_max (NNReal.coe_le_coe.mpr h1)
      (max_le_max (NNReal.coe_le_coe.mpr h2) (NNReal.coe_le_coe.mpr h3))
  exact (hcontr x y).trans hmax

private lemma nnDist_step_le_apply {f : X → X} {ϕ : ℝ≥0 → ℝ≥0} (hϕ : IsComparisonFun ϕ)
    (hD : ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))))
    (z : X) :
    nnDist d (f z) (f (f z)) ≤ ϕ (nnDist d z (f z)) := by
  have h := hϕ.le_of_le_max_three_right (hD z (f z))
  rwa [max_self] at h

private lemma nnDist_picardIter_succ_le_iterate {f : X → X} {ϕ : ℝ≥0 → ℝ≥0}
    (hmono : Monotone ϕ) (hϕ : IsComparisonFun ϕ)
    (hD : ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))))
    (x₀ : X) (n : ℕ) :
    nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) ≤
      ϕ^[n] (nnDist d x₀ (f x₀)) := by
  induction n with
  | zero =>
    rw [picardIter_zero, picardIter_succ, picardIter_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [picardIter_succ f x₀ (n + 1), picardIter_succ f x₀ n, Function.iterate_succ_apply']
    have ih' : nnDist d (picardIter f x₀ n) (f (picardIter f x₀ n)) ≤
        ϕ^[n] (nnDist d x₀ (f x₀)) := by
      rwa [← picardIter_succ f x₀ n]
    exact (nnDist_step_le_apply hϕ hD (picardIter f x₀ n)).trans (hmono ih')

private lemma tendsto_nnDist_picardIter_succ_zero {f : X → X} {ϕ : ℝ≥0 → ℝ≥0}
    (hmono : Monotone ϕ) (hϕ : MemPhi ϕ)
    (hD : ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))))
    (x₀ : X) :
    Tendsto (fun n ↦ nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hϕ.tendsto_iterate_zero (nnDist d x₀ (f x₀)))
    (fun _ ↦ bot_le)
    (nnDist_picardIter_succ_le_iterate hmono hϕ.isComparisonFun hD x₀)

private lemma tendsto_nnDist_picardIter_pred_zero {f : X → X} {ϕ : ℝ≥0 → ℝ≥0}
    (hmono : Monotone ϕ) (hϕ : MemPhi ϕ)
    (hD : ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))))
    (x₀ : X) :
    Tendsto (fun n ↦ nnDist d (picardIter f x₀ (n + 1)) (picardIter f x₀ n)) atTop (𝓝 0) := by
  let M : ℕ → ℝ≥0 := fun n ↦
    max (nnDist d (picardIter f x₀ (n + 1)) (picardIter f x₀ n))
      (nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)))
  have hM_step : ∀ n : ℕ, M (n + 1) ≤ ϕ (M n) := by
    intro n
    let z := picardIter f x₀ n
    have hz1 : picardIter f x₀ (n + 1) = f z := picardIter_succ f x₀ n
    have hz2 : picardIter f x₀ (n + 2) = f (f z) := by
      rw [picardIter_succ f x₀ (n + 1), hz1]
    have hM_eq : M n = max (nnDist d (f z) z) (nnDist d z (f z)) := by
      change max (nnDist d (picardIter f x₀ (n + 1)) z)
        (nnDist d z (picardIter f x₀ (n + 1))) = _
      rw [hz1]
    have hfwd : nnDist d (f z) (f (f z)) ≤ ϕ (nnDist d z (f z)) :=
      nnDist_step_le_apply hϕ.isComparisonFun hD z
    have hfwd_M : nnDist d (f z) (f (f z)) ≤ ϕ (M n) := by
      rw [hM_eq]
      exact hfwd.trans (hmono (le_max_right _ _))
    have hbwd : nnDist d (f (f z)) (f z) ≤ ϕ (M n) := by
      have h1 := hD (f z) z
      have h2 : ϕ (nnDist d (f z) (f (f z))) ≤ ϕ (nnDist d z (f z)) :=
        hmono (hfwd.trans (hϕ.isComparisonFun.le_self _))
      have h3 : max (ϕ (nnDist d (f z) (f (f z)))) (ϕ (nnDist d z (f z))) = ϕ (nnDist d z (f z)) :=
        max_eq_right h2
      rw [h3] at h1
      rw [hM_eq]
      exact h1.trans (max_le (hmono (le_max_left _ _)) (hmono (le_max_right _ _)))
    change max (nnDist d (picardIter f x₀ (n + 2)) (picardIter f x₀ (n + 1)))
      (nnDist d (picardIter f x₀ (n + 1)) (picardIter f x₀ (n + 2))) ≤ ϕ (M n)
    rw [hz1, hz2]
    exact max_le hbwd hfwd_M
  have hM_iter : ∀ n : ℕ, M n ≤ ϕ^[n] (M 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hM_step n).trans (hmono ih)
  have hM_zero : Tendsto M atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hϕ.tendsto_iterate_zero (M 0)) (fun _ ↦ bot_le) hM_iter
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_zero
    (fun _ ↦ bot_le) (fun n ↦ le_max_left _ _)

private lemma nnDist_two_step_le {f : X → X} {ϕ : ℝ≥0 → ℝ≥0}
    (hmono : Monotone ϕ) (hϕ : IsComparisonFun ϕ)
    (hD : ∀ x y : X,
      nnDist d (f x) (f y) ≤
        max (ϕ (nnDist d x y)) (max (ϕ (nnDist d x (f x))) (ϕ (nnDist d y (f y)))))
    (u v : X) :
    nnDist d (f (f u)) (f (f v)) ≤
      max (ϕ^[2] (nnDist d u v))
        (max (ϕ^[2] (nnDist d u (f u))) (ϕ^[2] (nnDist d v (f v)))) := by
  have hfu : ϕ (nnDist d (f u) (f (f u))) ≤ ϕ^[2] (nnDist d u (f u)) := by
    simpa [Function.iterate_succ_apply'] using hmono (nnDist_step_le_apply hϕ hD u)
  have hfv : ϕ (nnDist d (f v) (f (f v))) ≤ ϕ^[2] (nnDist d v (f v)) := by
    simpa [Function.iterate_succ_apply'] using hmono (nnDist_step_le_apply hϕ hD v)
  have hfuv : ϕ (nnDist d (f u) (f v)) ≤
      max (ϕ^[2] (nnDist d u v))
        (max (ϕ^[2] (nnDist d u (f u))) (ϕ^[2] (nnDist d v (f v)))) := by
    have hm := hmono (hD u v)
    rw [hmono.map_max, hmono.map_max] at hm
    simpa [Function.iterate_succ_apply'] using hm
  refine (hD (f u) (f v)).trans (max_le hfuv ?_)
  exact (max_le_max hfu hfv).trans (le_max_right _ _)

end InternalHelpers

/-! ### Orbit decay, left Cauchy property, and uniqueness on general quasi-metric spaces -/

/-- Forward adjacent Picard steps decay to `0` for any extended `Φ`-contraction on a quasi-metric
space `(X, d)`. -/
theorem tendsto_picardIter_succ_zero_of_quasiMetric_extended_memPhi {X : Type*}
    {d : X → X → ℝ} (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ)))
    (x₀ : X) :
    Tendsto (fun n ↦ d (picardIter f x₀ n) (picardIter f x₀ (n + 1))) atTop (𝓝 0) := by
  obtain ⟨ϕ, hmono, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  rw [tendsto_dist_zero_iff_nnDist hd.nonneg]
  exact tendsto_nnDist_picardIter_succ_zero hmono hϕ hD x₀

/-- Backward adjacent Picard steps `d (f^[n+1] x₀) (f^[n] x₀)` decay to `0` for any extended
`Φ`-contraction on a quasi-metric space `(X, d)`. -/
theorem tendsto_picardIter_pred_zero_of_quasiMetric_extended_memPhi {X : Type*}
    {d : X → X → ℝ} (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ)))
    (x₀ : X) :
    Tendsto (fun n ↦ d (picardIter f x₀ (n + 1)) (picardIter f x₀ n)) atTop (𝓝 0) := by
  obtain ⟨ϕ, hmono, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  rw [tendsto_dist_zero_iff_nnDist hd.nonneg]
  exact tendsto_nnDist_picardIter_pred_zero hmono hϕ hD x₀

/-- Every sequence of Picard iterates of an extended `Φ`-contraction on a quasi-metric space is a
left Cauchy sequence. -/
theorem isLeftCauchy_picardIter_of_quasiMetric_extended_memPhi {X : Type*}
    {d : X → X → ℝ} (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ)))
    (x₀ : X) :
    IsLeftCauchy d (picardIter f x₀) := by
  classical
  obtain ⟨ϕ, hmono, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  let x : ℕ → X := picardIter f x₀
  let A : ℕ → ℝ≥0 := fun n ↦ nnDist d (x n) (x (n + 1))
  let C : ℕ → ℝ≥0 := fun n ↦ nnDist d (x (n + 1)) (x n)
  have hA : Tendsto A atTop (𝓝 0) := tendsto_nnDist_picardIter_succ_zero hmono hϕ hD x₀
  have hC : Tendsto C atTop (𝓝 0) := tendsto_nnDist_picardIter_pred_zero hmono hϕ hD x₀
  by_contra hnot
  rw [isLeftCauchy_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  let ε₀ : ℝ≥0 := Real.toNNReal ε
  have hε₀ : 0 < ε₀ := Real.toNNReal_pos.mpr hε
  have hex_nn : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∃ m : ℕ, n < m ∧ ε₀ ≤ nnDist d (x n) (x m) := by
    intro k
    obtain ⟨n, m, hkn, hnm, hge⟩ := hex k
    refine ⟨n, hkn, m, hnm, ?_⟩
    rw [nnDist]
    exact (Real.toNNReal_le_toNNReal_iff (hd.nonneg (x n) (x m))).mpr hge
  choose nSeq hn_ge hex_m using hex_nn
  let mSeq : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
  have hm_spec : ∀ k : ℕ, nSeq k < mSeq k ∧ ε₀ ≤ nnDist d (x (nSeq k)) (x (mSeq k)) :=
    fun k ↦ Nat.find_spec (hex_m k)
  have hm_min : ∀ k j : ℕ, j < mSeq k → ¬ (nSeq k < j ∧ ε₀ ≤ nnDist d (x (nSeq k)) (x j)) :=
    fun k j hj ↦ Nat.find_min (hex_m k) hj
  let H : ℕ → ℝ≥0 := fun k ↦ nnDist d (x (nSeq k)) (x (mSeq k))
  have hn_top : Tendsto nSeq atTop atTop := tendsto_atTop_mono hn_ge tendsto_id
  have hm_ge : ∀ k : ℕ, k ≤ mSeq k := fun k ↦ (hn_ge k).trans (hm_spec k).1.le
  have hm_top : Tendsto mSeq atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
  have hm_sub_top : Tendsto (fun k ↦ mSeq k - 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      change k ≤ mSeq k - 1
      have := hn_ge k
      have := (hm_spec k).1
      omega) tendsto_id
  have hH_tendsto : Tendsto H atTop (𝓝 ε₀) := by
    have hupper_ev : ∀ᶠ k in atTop, H k ≤ ε₀ + A (mSeq k - 1) := by
      filter_upwards [(hA.comp hn_top).eventually (Iio_mem_nhds hε₀)] with k hk_lt
      have hlt_succ : nSeq k + 1 < mSeq k := by
        have h1 := (hm_spec k).1
        have h2 := (hm_spec k).2
        by_contra hle
        have heq : mSeq k = nSeq k + 1 := by omega
        have hlt' : nnDist d (x (nSeq k)) (x (nSeq k + 1)) < ε₀ := hk_lt
        rw [← heq] at hlt'
        exact not_lt_of_ge h2 hlt'
      have hpred_gt : nSeq k < mSeq k - 1 := by omega
      have hpred_lt : mSeq k - 1 < mSeq k := by omega
      have hmin_pred : nnDist d (x (nSeq k)) (x (mSeq k - 1)) < ε₀ := by
        have hnot_ge := hm_min k (mSeq k - 1) hpred_lt
        by_contra hge
        exact hnot_ge ⟨hpred_gt, not_lt.mp hge⟩
      have htri : H k ≤ nnDist d (x (nSeq k)) (x (mSeq k - 1)) +
          nnDist d (x (mSeq k - 1)) (x (mSeq k)) :=
        nnDist_triangle hd.nonneg hd.a3 (x (nSeq k)) (x (mSeq k)) (x (mSeq k - 1))
      have hm_eq : mSeq k - 1 + 1 = mSeq k := by omega
      have hA_eq : nnDist d (x (mSeq k - 1)) (x (mSeq k)) = A (mSeq k - 1) := by
        simp [A, hm_eq]
      rw [hA_eq] at htri
      exact htri.trans (add_le_add hmin_pred.le le_rfl)
    have hsum_tendsto : Tendsto (fun k ↦ ε₀ + A (mSeq k - 1)) atTop (𝓝 ε₀) := by
      simpa using tendsto_const_nhds.add (hA.comp hm_sub_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
      (Eventually.of_forall fun k ↦ (hm_spec k).2) hupper_ev
  let ψ₂ : ℝ≥0 → ℝ≥0 := ϕ^[2]
  have hψ₂_comp : IsComparisonFun ψ₂ := hϕ.isComparisonFun.iterate (by decide : 0 < 2)
  have hψ₂_lim : rightLimsup ψ₂ ε₀ < ε₀ :=
    hϕ.rightLimsup_iterate_lt_of_two_le (by decide : 2 ≤ 2) hε₀
  obtain ⟨c, hc_lt, δ, hδ, hIoo⟩ :=
    exists_Ioo_le_of_rightLimsup_lt (hψ₂_comp.isBoundedUnder_nhdsGT ε₀) hψ₂_lim
  let γ : ℝ≥0 := max (ψ₂ ε₀) c
  have hγ_lt : γ < ε₀ := max_lt (hψ₂_comp.lt_self hε₀) hc_lt
  have hψ₂_ev : ∀ᶠ k in atTop, ψ₂ (H k) ≤ γ := by
    filter_upwards [hH_tendsto.eventually (Iio_mem_nhds (lt_add_of_pos_right ε₀ hδ))] with k hk
    rcases eq_or_lt_of_le (hm_spec k).2 with heq | hgt
    · change ε₀ = H k at heq
      rw [← heq]
      exact le_max_left _ _
    · exact (hIoo (H k) ⟨hgt, hk⟩).trans (le_max_right _ _)
  let R : ℕ → ℝ≥0 := fun k ↦
    A (nSeq k) + A (nSeq k + 1) + (γ + A (nSeq k) + A (mSeq k)) + C (mSeq k + 1) + C (mSeq k)
  have hH_le_R : ∀ᶠ k in atTop, H k ≤ R k := by
    filter_upwards [hψ₂_ev] with k hk_γ
    have t1 := nnDist_triangle hd.nonneg hd.a3 (x (nSeq k)) (x (mSeq k)) (x (nSeq k + 1))
    have t2 := nnDist_triangle hd.nonneg hd.a3 (x (nSeq k + 1)) (x (mSeq k)) (x (nSeq k + 2))
    have t3 := nnDist_triangle hd.nonneg hd.a3 (x (nSeq k + 2)) (x (mSeq k)) (x (mSeq k + 2))
    have t4 := nnDist_triangle hd.nonneg hd.a3 (x (mSeq k + 2)) (x (mSeq k)) (x (mSeq k + 1))
    have hmid : nnDist d (x (nSeq k + 2)) (x (mSeq k + 2)) ≤ γ + A (nSeq k) + A (mSeq k) := by
      have hx_n2 : x (nSeq k + 2) = f (f (x (nSeq k))) := by
        change picardIter f x₀ (nSeq k + 2) = f (f (picardIter f x₀ (nSeq k)))
        rw [picardIter_succ, picardIter_succ]
      have hx_m2 : x (mSeq k + 2) = f (f (x (mSeq k))) := by
        change picardIter f x₀ (mSeq k + 2) = f (f (picardIter f x₀ (mSeq k)))
        rw [picardIter_succ, picardIter_succ]
      rw [hx_n2, hx_m2]
      have h2 := nnDist_two_step_le hmono hϕ.isComparisonFun hD (x (nSeq k)) (x (mSeq k))
      have hAn : ψ₂ (nnDist d (x (nSeq k)) (f (x (nSeq k)))) ≤ A (nSeq k) := by
        change _ ≤ nnDist d (x (nSeq k)) (picardIter f x₀ (nSeq k + 1))
        rw [picardIter_succ]
        exact hψ₂_comp.le_self _
      have hAm : ψ₂ (nnDist d (x (mSeq k)) (f (x (mSeq k)))) ≤ A (mSeq k) := by
        change _ ≤ nnDist d (x (mSeq k)) (picardIter f x₀ (mSeq k + 1))
        rw [picardIter_succ]
        exact hψ₂_comp.le_self _
      have hmax_le : max (ψ₂ (H k))
          (max (ψ₂ (nnDist d (x (nSeq k)) (f (x (nSeq k)))))
            (ψ₂ (nnDist d (x (mSeq k)) (f (x (mSeq k)))))) ≤ γ + A (nSeq k) + A (mSeq k) := by
        refine max_le ((hk_γ.trans le_self_add).trans le_self_add) (max_le ?_ ?_)
        · exact (hAn.trans le_add_self).trans le_self_add
        · exact hAm.trans le_add_self
      exact h2.trans hmax_le
    calc
      H k ≤ A (nSeq k) + nnDist d (x (nSeq k + 1)) (x (mSeq k)) := t1
      _ ≤ A (nSeq k) + (A (nSeq k + 1) + nnDist d (x (nSeq k + 2)) (x (mSeq k))) :=
        add_le_add le_rfl t2
      _ ≤ A (nSeq k) + (A (nSeq k + 1) +
            (nnDist d (x (nSeq k + 2)) (x (mSeq k + 2)) +
              nnDist d (x (mSeq k + 2)) (x (mSeq k)))) :=
        add_le_add le_rfl (add_le_add le_rfl t3)
      _ ≤ A (nSeq k) + (A (nSeq k + 1) +
            ((γ + A (nSeq k) + A (mSeq k)) + (C (mSeq k + 1) + C (mSeq k)))) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add hmid t4))
      _ = R k := by simp [R, add_assoc]
  have hR_tendsto : Tendsto R atTop (𝓝 γ) := by
    have hn1 : Tendsto (fun k ↦ nSeq k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hn_top
    have hm1 : Tendsto (fun k ↦ mSeq k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hm_top
    have hsum :=
      ((((hA.comp hn_top).add (hA.comp hn1)).add
          (((tendsto_const_nhds (x := γ)).add (hA.comp hn_top)).add (hA.comp hm_top))).add
        (hC.comp hm1)).add (hC.comp hm_top)
    simpa [R] using hsum
  obtain ⟨k, hk_le, hk_lt⟩ :=
    (hH_le_R.and (hR_tendsto.eventually (Iio_mem_nhds hγ_lt))).exists
  exact not_lt_of_ge (hm_spec k).2 (hk_le.trans_lt hk_lt)

/-- Asymptotic coalescence of Picard orbits: for any extended `Φ`-contraction on a quasi-metric
space `(X, d)` and any `x₀, y₀ : X`, `d (picardIter f x₀ n) (picardIter f y₀ n) → 0`. -/
theorem tendsto_dist_picardIter_zero_of_quasiMetric_extended_memPhi {X : Type*}
    {d : X → X → ℝ} (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ)))
    (x₀ y₀ : X) :
    Tendsto (fun n ↦ d (picardIter f x₀ n) (picardIter f y₀ n)) atTop (𝓝 0) := by
  obtain ⟨ϕ, hmono, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  rw [tendsto_dist_zero_iff_nnDist hd.nonneg]
  let U : ℕ → ℝ≥0 := fun n ↦ nnDist d (picardIter f x₀ n) (picardIter f y₀ n)
  let A : ℕ → ℝ≥0 := fun n ↦ nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1))
  let B : ℕ → ℝ≥0 := fun n ↦ nnDist d (picardIter f y₀ n) (picardIter f y₀ (n + 1))
  have hA : Tendsto A atTop (𝓝 0) := tendsto_nnDist_picardIter_succ_zero hmono hϕ hD x₀
  have hB : Tendsto B atTop (𝓝 0) := tendsto_nnDist_picardIter_succ_zero hmono hϕ hD y₀
  have hAB : Tendsto (fun n ↦ max (A n) (B n)) atTop (𝓝 0) := by
    simpa using hA.max hB
  refine tendsto_order.mpr ⟨fun b hb ↦ absurd hb (not_lt_of_ge bot_le), fun ε hε ↦ ?_⟩
  let δ : ℝ≥0 := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := NNReal.half_lt_self hε.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAB.eventually (Iio_mem_nhds hδ))
  have hU_iter : ∀ k : ℕ, U (N + k) ≤ max (ϕ^[k] (U N)) δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : U (N + k + 1) ≤ max (ϕ (U (N + k))) (max (A (N + k)) (B (N + k))) := by
        have h1 := hD (picardIter f x₀ (N + k)) (picardIter f y₀ (N + k))
        have hAx : ϕ (nnDist d (picardIter f x₀ (N + k)) (f (picardIter f x₀ (N + k)))) ≤
            A (N + k) := by
          change _ ≤ nnDist d (picardIter f x₀ (N + k)) (picardIter f x₀ (N + k + 1))
          rw [picardIter_succ]
          exact hϕ.isComparisonFun.le_self _
        have hBy : ϕ (nnDist d (picardIter f y₀ (N + k)) (f (picardIter f y₀ (N + k)))) ≤
            B (N + k) := by
          change _ ≤ nnDist d (picardIter f y₀ (N + k)) (picardIter f y₀ (N + k + 1))
          rw [picardIter_succ]
          exact hϕ.isComparisonFun.le_self _
        change nnDist d (picardIter f x₀ (N + k + 1)) (picardIter f y₀ (N + k + 1)) ≤ _
        rw [picardIter_succ, picardIter_succ]
        exact h1.trans (max_le_max le_rfl (max_le_max hAx hBy))
      have hϕ_ih : ϕ (U (N + k)) ≤ max (ϕ^[k + 1] (U N)) δ := by
        have hm := hmono ih
        rw [hmono.map_max] at hm
        rw [Function.iterate_succ_apply']
        exact hm.trans (max_le_max le_rfl (hϕ.isComparisonFun.le_self δ))
      have hAB_le : max (A (N + k)) (B (N + k)) ≤ δ :=
        (hN (N + k) (Nat.le_add_right N k)).le
      exact hstep.trans (max_le hϕ_ih (hAB_le.trans (le_max_right _ _)))
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp ((hϕ.tendsto_iterate_zero (U N)).eventually (Iio_mem_nhds hδ))
  refine eventually_atTop.mpr ⟨N + K, fun n hn ↦ ?_⟩
  have hn_eq : N + (n - N) = n := by omega
  have hk_ge : K ≤ n - N := by omega
  have hle_δ : U n ≤ δ := by
    rw [← hn_eq]
    exact (hU_iter (n - N)).trans (max_le (hK (n - N) hk_ge).le le_rfl)
  exact hle_δ.trans_lt hδ_lt

/-- Uniqueness of fixed points for any extended `Φ`-contraction on a quasi-metric space `(X, d)`.
-/
theorem eq_of_isFixedPt_of_quasiMetric_extended_memPhi {X : Type*} {d : X → X → ℝ}
    (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ)))
    {p q : X} (hp : IsFixedPt f p) (hq : IsFixedPt f q) :
    p = q := by
  obtain ⟨ϕ, _, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  have h1 := hD p q
  rw [hp.eq, hq.eq, nnDist_self_of_a1 hd.a1 p, nnDist_self_of_a1 hd.a1 q,
    hϕ.isComparisonFun.map_zero, max_self, max_eq_left zero_le] at h1
  have hzero : nnDist d p q = 0 := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ nnDist d p q) with h0 | hpos
    · exact h0.symm
    · exact absurd (h1.trans_lt (hϕ.isComparisonFun.lt_self hpos)) (lt_irrefl _)
  have hd_zero : d p q = 0 := by
    rw [← coe_nnDist hd.nonneg p q, hzero, NNReal.coe_zero]
  exact (hd.a1 p q).mp hd_zero

/-- The fixed-point set of an extended `Φ`-contraction on a quasi-metric space is a subsingleton.
-/
theorem subsingleton_fixedPt_of_quasiMetric_extended_memPhi {X : Type*} {d : X → X → ℝ}
    (hd : IsQuasiMetric d) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    Set.Subsingleton {p : X | IsFixedPt f p} :=
  fun _ hp _ hq ↦
    eq_of_isFixedPt_of_quasiMetric_extended_memPhi hd hψ₁ hψ₂ hψ₃ hcontr hp hq

/-! ### Main fixed-point theorem and specializations on complete quasi-metric spaces -/

/-- Extended nonlinear contraction fixed-point theorem on left-complete quasi-metric spaces: if
`(X, d)` is a nonempty complete quasi-metric space satisfying `(W3)`, `f : X → X` is left
sequentially `d`-continuous, and `ψ₁, ψ₂, ψ₃ ∈ Φ` satisfy
`d (f x) (f y) ≤ max (ψ₁ (d x y)) (max (ψ₂ (d x (f x))) (ψ₃ (d y (f y))))` for all `x, y : X`,
then `f` has a unique fixed point `y : X`, and for every `x : X` the sequence `picardIter f x`
converges to `y` both in `d` and in the topology `dcTopology d`. -/
theorem existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi {X : Type*} [Nonempty X]
    {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) (hw3 : SatisfiesW3 d) {f : X → X}
    (hf_cont : IsLeftSeqContinuous d f) {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) := by
  rw [isCompleteQuasiMetric_iff] at hd
  rcases hd with ⟨hqm, hcomp⟩
  have x₀ : X := Classical.arbitrary X
  have hcauchy₀ : IsLeftCauchy d (picardIter f x₀) :=
    isLeftCauchy_picardIter_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr x₀
  obtain ⟨y, hy_conv⟩ := hcomp (picardIter f x₀) hcauchy₀
  have hy_shift : DConvergesTo d (fun n ↦ picardIter f x₀ (n + 1)) y :=
    hy_conv.shift 1
  have hy_f : DConvergesTo d (fun n ↦ picardIter f x₀ (n + 1)) (f y) := by
    have hfun : (fun n ↦ picardIter f x₀ (n + 1)) = fun n ↦ f (picardIter f x₀ n) :=
      funext (picardIter_succ f x₀)
    rw [hfun]
    exact isLeftSeqContinuous_iff.mp hf_cont hy_conv
  have hy_fix : IsFixedPt f y :=
    satisfiesW3_iff.mp hw3 hy_f hy_shift
  have hy_uniq : ∀ z : X, IsFixedPt f z → z = y :=
    fun z hz ↦ eq_of_isFixedPt_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr hz hy_fix
  have hy_all : ∀ x : X, DConvergesTo d (picardIter f x) y := by
    intro x
    have hcoal : Tendsto (fun n ↦ d (picardIter f x n) (picardIter f x₀ n)) atTop (𝓝 0) :=
      tendsto_dist_picardIter_zero_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr x x₀
    rw [dConvergesTo_iff] at hy_conv ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcoal.add hy_conv)
      (fun n ↦ hqm.nonneg (picardIter f x n) y)
      (fun n ↦ hqm.a3 (picardIter f x n) y (picardIter f x₀ n))
  exact ⟨y, hy_fix, hy_uniq, hy_all,
    fun x ↦ hqm.tendsto_dcTopology_iff_dConvergesTo.mpr (hy_all x)⟩

/-- Single comparison-function specialization on complete quasi-metric spaces satisfying `(W3)`. -/
theorem existsUnique_fixedPt_of_completeQuasiMetric_single_memPhi {X : Type*} [Nonempty X]
    {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) (hw3 : SatisfiesW3 d) {f : X → X}
    (hf_cont : IsLeftSeqContinuous d f) {ψ : ℝ≥0 → ℝ≥0} (hψ : MemPhi ψ)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ (Real.toNNReal (d x (f x))) : ℝ) (ψ (Real.toNNReal (d y (f y))) : ℝ))) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) :=
  existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi hd hw3 hf_cont hψ hψ hψ hcontr

/-- Every nonlinear contraction governed by a comparison function on a nonnegative distance is
automatically left sequentially `d`-continuous. -/
theorem isLeftSeqContinuous_of_nonlinear_isComparisonFun {X : Type*} {d : X → X → ℝ}
    (hd : IsNonnegDist d) {f : X → X} {ψ : ℝ≥0 → ℝ≥0} (hψ : IsComparisonFun ψ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (ψ (Real.toNNReal (d x y)) : ℝ)) :
    IsLeftSeqContinuous d f := by
  rw [isLeftSeqContinuous_iff]
  intro u x hu
  rw [dConvergesTo_iff] at hu ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ hd (f (u n)) (f x)) fun n ↦ ?_
  have hle : (ψ (Real.toNNReal (d (u n) x)) : ℝ) ≤ d (u n) x := by
    have h := NNReal.coe_le_coe.mpr (hψ.le_self (Real.toNNReal (d (u n) x)))
    rwa [Real.coe_toNNReal _ (hd (u n) x)] at h
  exact (hcontr (u n) x).trans hle

/-- Nonlinear `Φ`-contraction fixed-point corollary on complete quasi-metric spaces satisfying
`(W3)` (left sequential `d`-continuity holds automatically). -/
theorem existsUnique_fixedPt_of_completeQuasiMetric_nonlinear_memPhi {X : Type*} [Nonempty X]
    {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) (hw3 : SatisfiesW3 d) {f : X → X}
    {ψ : ℝ≥0 → ℝ≥0} (hψ : MemPhi ψ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (ψ (Real.toNNReal (d x y)) : ℝ)) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) := by
  have hqm : IsQuasiMetric d := (isCompleteQuasiMetric_iff.mp hd).1
  have hf_cont : IsLeftSeqContinuous d f :=
    isLeftSeqContinuous_of_nonlinear_isComparisonFun hqm.nonneg hψ.isComparisonFun hcontr
  refine existsUnique_fixedPt_of_completeQuasiMetric_single_memPhi hd hw3 hf_cont hψ fun x y ↦ ?_
  exact (hcontr x y).trans (le_max_left _ _)

/-- Banach contraction fixed-point corollary on complete quasi-metric spaces satisfying `(W3)`. -/
theorem existsUnique_fixedPt_of_completeQuasiMetric_contraction {X : Type*} [Nonempty X]
    {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) (hw3 : SatisfiesW3 d) {f : X → X}
    (hf : IsContraction d f) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) := by
  have hqm : IsQuasiMetric d := (isCompleteQuasiMetric_iff.mp hd).1
  rw [isContraction_iff] at hf
  rcases hf with ⟨α, hα₀, hα₁, hcontr⟩
  let α₀ : ℝ≥0 := Real.toNNReal α
  have hα_lt : α₀ < 1 := by
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg hα₀).mpr hα₁
  let ψ : ℝ≥0 → ℝ≥0 := fun t ↦ α₀ * t
  have hψ_comp : IsComparisonFun ψ := by
    rw [isComparisonFun_iff]
    refine ⟨by simp [ψ], fun r hr ↦ ?_⟩
    simpa [ψ] using mul_lt_mul_of_pos_right hα_lt hr
  have hψ_mono : Monotone ψ := fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab bot_le
  have hψ_phi : MemPhi ψ := by
    refine MemPhi.of_isComparisonFun hψ_comp
      (fun r hr ↦ (leftLimsup_le_of_monotone hψ_mono hr).trans_lt (hψ_comp.lt_self hr))
      fun s hs hlim ↦ ?_
    have hcont : ContinuousWithinAt ψ (Ioi s) s :=
      (continuous_const.mul continuous_id).continuousWithinAt
    rw [rightLimsup_eq_of_continuousWithinAt hcont] at hlim
    exact absurd hlim (hψ_comp.lt_self hs).ne
  refine existsUnique_fixedPt_of_completeQuasiMetric_nonlinear_memPhi hd hw3 hψ_phi fun x y ↦ ?_
  change d (f x) (f y) ≤ ((α₀ * Real.toNNReal (d x y) : ℝ≥0) : ℝ)
  rw [NNReal.coe_mul, Real.coe_toNNReal α hα₀, Real.coe_toNNReal (d x y) (hqm.nonneg x y)]
  exact hcontr x y

/-- Positive-iterate extension: if a positive iterate `f^[l]` (`0 < l`) is left sequentially
`d`-continuous and satisfies the extended `Φ`-contraction inequality on a complete quasi-metric
space with `(W3)`, then `f` itself has a unique fixed point and every Picard-iterate sequence of
`f` converges to it in both `d` and `dcTopology d`. -/
theorem existsUnique_fixedPt_of_completeQuasiMetric_iterate_extended_memPhi {X : Type*}
    [Nonempty X] {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) (hw3 : SatisfiesW3 d)
    {f : X → X} {l : ℕ} (hl : 0 < l) (hfl_cont : IsLeftSeqContinuous d (f^[l]))
    {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0} (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f^[l] x) (f^[l] y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f^[l] x))) : ℝ)
          (ψ₃ (Real.toNNReal (d y (f^[l] y))) : ℝ))) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) := by
  have hqm : IsQuasiMetric d := (isCompleteQuasiMetric_iff.mp hd).1
  obtain ⟨y, hy_fix_l, hy_uniq_l, _, hy_top_l⟩ :=
    existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi hd hw3 hfl_cont hψ₁ hψ₂ hψ₃ hcontr
  have hiff_l : ∀ z : X, IsFixedPt (f^[l]) z ↔ z = y :=
    fun z ↦ ⟨hy_uniq_l z, fun h ↦ h ▸ hy_fix_l⟩
  let _top : TopologicalSpace X := dcTopology d
  obtain ⟨hiff_f, hconv_top⟩ :=
    unique_fixedPt_and_tendsto_picardIter_of_iterate (X := X) hl hiff_l hy_top_l
  exact ⟨y, (hiff_f y).mpr rfl, fun z hz ↦ (hiff_f z).mp hz,
    fun x ↦ hqm.tendsto_dcTopology_iff_dConvergesTo.mp (hconv_top x), hconv_top⟩

/-! ### Pasicki-type continuity-free extensions on quasi-symmetric and metric spaces -/

/-- Continuity-free extended `Φ`-contraction theorem on quasi-symmetric complete quasi-metric
spaces (`d y x ≤ C * d x y`): neither `(W3)` nor sequential continuity of `f` is required. -/
theorem existsUnique_fixedPt_of_quasiSymmetric_completeQuasiMetric_extended_memPhi {X : Type*}
    [Nonempty X] {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) {C : ℝ}
    (hqs : ∀ x y : X, d y x ≤ C * d x y) {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      d (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (d x (f x))) : ℝ) (ψ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, DConvergesTo d (picardIter f x) y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) := by
  rw [isCompleteQuasiMetric_iff] at hd
  rcases hd with ⟨hqm, hcomp⟩
  obtain ⟨ϕ, hmono, hϕ, hD⟩ :=
    exists_monotone_envelope_of_extended_memPhi hψ₁ hψ₂ hψ₃ hcontr
  have x₀ : X := Classical.arbitrary X
  obtain ⟨y, hy_conv⟩ :=
    hcomp (picardIter f x₀)
      (isLeftCauchy_picardIter_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr x₀)
  have hy_nn : Tendsto (fun n ↦ nnDist d (picardIter f x₀ n) y) atTop (𝓝 0) :=
    (tendsto_dist_zero_iff_nnDist hqm.nonneg).mp (dConvergesTo_iff.mp hy_conv)
  have hy_right_real : Tendsto (fun n ↦ d y (picardIter f x₀ (n + 1))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ d (picardIter f x₀ (n + 1)) y) atTop (𝓝 0) :=
      dConvergesTo_iff.mp (hy_conv.shift 1)
    have hmul : Tendsto (fun n ↦ C * d (picardIter f x₀ (n + 1)) y) atTop (𝓝 0) := by
      simpa using hshift.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun n ↦ hqm.nonneg y (picardIter f x₀ (n + 1)))
      (fun n ↦ hqs (picardIter f x₀ (n + 1)) y)
  have hy_right_nn : Tendsto (fun n ↦ nnDist d y (picardIter f x₀ (n + 1))) atTop (𝓝 0) :=
    (tendsto_dist_zero_iff_nnDist hqm.nonneg).mp hy_right_real
  have hstep_nn : Tendsto (fun n ↦ nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)))
      atTop (𝓝 0) :=
    tendsto_nnDist_picardIter_succ_zero hmono hϕ hD x₀
  have hfy_le : nnDist d y (f y) ≤ ϕ (nnDist d y (f y)) := by
    have hbound : ∀ n : ℕ, nnDist d y (f y) ≤
        nnDist d y (picardIter f x₀ (n + 1)) + nnDist d (picardIter f x₀ n) y +
          nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) + ϕ (nnDist d y (f y)) := by
      intro n
      have htri : nnDist d y (f y) ≤
          nnDist d y (picardIter f x₀ (n + 1)) + nnDist d (picardIter f x₀ (n + 1)) (f y) :=
        nnDist_triangle hqm.nonneg hqm.a3 y (f y) (picardIter f x₀ (n + 1))
      have hstep : nnDist d (picardIter f x₀ (n + 1)) (f y) ≤
          nnDist d (picardIter f x₀ n) y +
            nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) + ϕ (nnDist d y (f y)) := by
        have hc := hD (picardIter f x₀ n) y
        rw [← picardIter_succ f x₀ n] at hc
        have h1 : ϕ (nnDist d (picardIter f x₀ n) y) ≤ nnDist d (picardIter f x₀ n) y :=
          hϕ.isComparisonFun.le_self _
        have h2 : ϕ (nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1))) ≤
            nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) :=
          hϕ.isComparisonFun.le_self _
        refine hc.trans (max_le ((h1.trans le_self_add).trans le_self_add) (max_le ?_ ?_))
        · calc
            ϕ (nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1))) ≤
                nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) := h2
            _ ≤ nnDist d (picardIter f x₀ n) y +
                  nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) := le_add_self
            _ ≤ nnDist d (picardIter f x₀ n) y +
                  nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) +
                  ϕ (nnDist d y (f y)) := le_self_add
        · exact le_add_self
      calc
        nnDist d y (f y) ≤
            nnDist d y (picardIter f x₀ (n + 1)) + nnDist d (picardIter f x₀ (n + 1)) (f y) := htri
        _ ≤ nnDist d y (picardIter f x₀ (n + 1)) +
              (nnDist d (picardIter f x₀ n) y +
                nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) +
                ϕ (nnDist d y (f y))) := add_le_add le_rfl hstep
        _ = nnDist d y (picardIter f x₀ (n + 1)) + nnDist d (picardIter f x₀ n) y +
              nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) +
              ϕ (nnDist d y (f y)) := by simp [add_assoc]
    have hlim : Tendsto
        (fun n ↦ nnDist d y (picardIter f x₀ (n + 1)) + nnDist d (picardIter f x₀ n) y +
          nnDist d (picardIter f x₀ n) (picardIter f x₀ (n + 1)) + ϕ (nnDist d y (f y)))
        atTop (𝓝 (ϕ (nnDist d y (f y)))) := by
      simpa using ((hy_right_nn.add hy_nn).add hstep_nn).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  have hy_fix : IsFixedPt f y := by
    have hzero : nnDist d y (f y) = 0 := by
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ nnDist d y (f y)) with h0 | hpos
      · exact h0.symm
      · exact absurd (hfy_le.trans_lt (hϕ.isComparisonFun.lt_self hpos)) (lt_irrefl _)
    have hd_zero : d y (f y) = 0 := by
      rw [← coe_nnDist hqm.nonneg y (f y), hzero, NNReal.coe_zero]
    exact ((hqm.a1 y (f y)).mp hd_zero).symm
  have hy_uniq : ∀ z : X, IsFixedPt f z → z = y :=
    fun z hz ↦ eq_of_isFixedPt_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr hz hy_fix
  have hy_all : ∀ x : X, DConvergesTo d (picardIter f x) y := by
    intro x
    have hcoal : Tendsto (fun n ↦ d (picardIter f x n) (picardIter f x₀ n)) atTop (𝓝 0) :=
      tendsto_dist_picardIter_zero_of_quasiMetric_extended_memPhi hqm hψ₁ hψ₂ hψ₃ hcontr x x₀
    rw [dConvergesTo_iff] at hy_conv ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcoal.add hy_conv)
      (fun n ↦ hqm.nonneg (picardIter f x n) y)
      (fun n ↦ hqm.a3 (picardIter f x n) y (picardIter f x₀ n))
  exact ⟨y, hy_fix, hy_uniq, hy_all,
    fun x ↦ hqm.tendsto_dcTopology_iff_dConvergesTo.mpr (hy_all x)⟩

/-- Continuity-free extended `Φ`-contraction fixed-point theorem on `(ℝ, wilsonQuasiMetric)`. -/
theorem existsUnique_fixedPt_of_wilsonQuasiMetric_extended_memPhi {f : ℝ → ℝ}
    {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0} (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : ℝ,
      wilsonQuasiMetric (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (wilsonQuasiMetric x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (wilsonQuasiMetric x (f x))) : ℝ)
          (ψ₃ (Real.toNNReal (wilsonQuasiMetric y (f y))) : ℝ))) :
    ∃ y : ℝ,
      IsFixedPt f y ∧
      (∀ z : ℝ, IsFixedPt f z → z = y) ∧
      (∀ x : ℝ, DConvergesTo wilsonQuasiMetric (picardIter f x) y) ∧
      (∀ x : ℝ, Tendsto (picardIter f x) atTop (@nhds ℝ (dcTopology wilsonQuasiMetric) y)) :=
  existsUnique_fixedPt_of_quasiSymmetric_completeQuasiMetric_extended_memPhi
    isCompleteQuasiMetric_wilsonQuasiMetric wilsonQuasiMetric_symm_le
    hψ₁ hψ₂ hψ₃ hcontr

/-- Pasicki-type continuity-free extended `Φ`-contraction fixed-point theorem on any nonempty
complete `MetricSpace`. -/
theorem existsUnique_fixedPt_of_completeMetricSpace_extended_memPhi {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {f : X → X} {ψ₁ ψ₂ ψ₃ : ℝ≥0 → ℝ≥0}
    (hψ₁ : MemPhi ψ₁) (hψ₂ : MemPhi ψ₂) (hψ₃ : MemPhi ψ₃)
    (hcontr : ∀ x y : X,
      dist (f x) (f y) ≤ max (ψ₁ (Real.toNNReal (dist x y)) : ℝ)
        (max (ψ₂ (Real.toNNReal (dist x (f x))) : ℝ)
          (ψ₃ (Real.toNNReal (dist y (f y))) : ℝ))) :
    ∃ y : X,
      IsFixedPt f y ∧
      (∀ z : X, IsFixedPt f z → z = y) ∧
      (∀ x : X, Tendsto (picardIter f x) atTop (𝓝 y)) := by
  have hd_comp : IsCompleteQuasiMetric (dist : X → X → ℝ) := by
    rw [isCompleteQuasiMetric_iff]
    refine ⟨isMetricDist_dist.isQuasiMetric, fun u hu ↦ ?_⟩
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := isLeftCauchy_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact hN hm hlt
      · simpa using hε
      · rw [dist_comm]
        exact hN hn hgt
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨x, dConvergesTo_iff.mpr (tendsto_iff_dist_tendsto_zero.mp hx)⟩
  obtain ⟨y, hy_fix, hy_uniq, hy_d, _⟩ :=
    existsUnique_fixedPt_of_quasiSymmetric_completeQuasiMetric_extended_memPhi hd_comp (C := 1)
      (fun x y ↦ by rw [dist_comm, one_mul]) hψ₁ hψ₂ hψ₃ hcontr
  exact ⟨y, hy_fix, hy_uniq,
    fun x ↦ tendsto_iff_dist_tendsto_zero.mpr (dConvergesTo_iff.mp (hy_d x))⟩

/-! ### Counterexamples for omitted hypotheses and concrete intended-domain witness -/

/-- Restriction of Wilson's asymmetric quasi-metric to `(0, 1]`. -/
noncomputable def iocWilsonQuasiMetric (x y : Set.Ioc (0 : ℝ) 1) : ℝ :=
  wilsonQuasiMetric x y

/-- Definitional unfolding of `iocWilsonQuasiMetric`. -/
theorem iocWilsonQuasiMetric_def (x y : Set.Ioc (0 : ℝ) 1) :
    iocWilsonQuasiMetric x y = wilsonQuasiMetric x y :=
  rfl

/-- Evaluation of `iocWilsonQuasiMetric`. -/
@[simp, grind =]
theorem iocWilsonQuasiMetric_apply (x y : Set.Ioc (0 : ℝ) 1) :
    iocWilsonQuasiMetric x y = wilsonQuasiMetric x y :=
  rfl

/-- Counterexample showing left completeness cannot be omitted from the quasi-metric fixed-point
theorem: on `(0, 1]` equipped with `iocWilsonQuasiMetric`, `x ↦ x / 2` satisfies `(W3)`, left
sequential `d`-continuity, and the extended `Φ`-contraction inequality with `halfPhi`, while
`(X, d)` is an asymmetric incomplete quasi-metric space and `f` has no fixed point. -/
theorem errata_thm5_1_incomplete_counterexample :
    let f : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1 :=
      fun x ↦ ⟨(x : ℝ) / 2, half_pos x.2.1, by linarith [x.2.2]⟩
    IsQuasiMetric iocWilsonQuasiMetric ∧
      ¬ SatisfiesA2 iocWilsonQuasiMetric ∧
      SatisfiesW3 iocWilsonQuasiMetric ∧
      ¬ IsCompleteQuasiMetric iocWilsonQuasiMetric ∧
      IsLeftSeqContinuous iocWilsonQuasiMetric f ∧
      MemPhi halfPhi ∧
      (∀ x y : Set.Ioc (0 : ℝ) 1,
        iocWilsonQuasiMetric (f x) (f y) ≤
          max (halfPhi (Real.toNNReal (iocWilsonQuasiMetric x y)) : ℝ)
            (max (halfPhi (Real.toNNReal (iocWilsonQuasiMetric x (f x))) : ℝ)
              (halfPhi (Real.toNNReal (iocWilsonQuasiMetric y (f y))) : ℝ))) ∧
      ∀ x : Set.Ioc (0 : ℝ) 1, ¬ IsFixedPt f x := by
  intro f
  have hqm : IsQuasiMetric iocWilsonQuasiMetric := by
    rw [isQuasiMetric_iff]
    refine ⟨fun x y ↦ isQuasiMetric_wilsonQuasiMetric.nonneg x y, fun x y ↦ ?_,
      fun x y z ↦ isQuasiMetric_wilsonQuasiMetric.a3 x y z⟩
    rw [iocWilsonQuasiMetric_apply, isQuasiMetric_wilsonQuasiMetric.a1, Subtype.ext_iff]
  have hnotA2 : ¬ SatisfiesA2 iocWilsonQuasiMetric := by
    rw [satisfiesA2_iff]
    intro hsym
    have h := hsym ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
    norm_num [iocWilsonQuasiMetric_apply, wilsonQuasiMetric_apply] at h
  have hw3 : SatisfiesW3 iocWilsonQuasiMetric :=
    satisfiesW3_of_quasiMetric_le_mul hqm fun x y ↦ wilsonQuasiMetric_symm_le x y
  have hnotComp : ¬ IsCompleteQuasiMetric iocWilsonQuasiMetric := by
    rw [isCompleteQuasiMetric_iff]
    rintro ⟨_, hcomp⟩
    let u : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦
      ⟨1 / ((n : ℝ) + 1), by positivity, by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hu_zero : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_cauchy : IsLeftCauchy iocWilsonQuasiMetric u := by
      rw [isLeftCauchy_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_zero (ε / 3) (by positivity)
      refine ⟨N, fun n m hn hnm ↦ ?_⟩
      have hn' := hN n hn
      have hm' := hN m (hn.trans hnm.le)
      rw [Real.dist_eq, sub_zero] at hn' hm'
      have habs : |(u m : ℝ) - (u n : ℝ)| ≤ |(u m : ℝ)| + |(u n : ℝ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (u m : ℝ) (-(u n : ℝ))
      have hbound := wilsonQuasiMetric_le_three_div_two_mul_abs_sub (u n : ℝ) (u m : ℝ)
      rw [iocWilsonQuasiMetric_apply]
      linarith
    obtain ⟨p, hp⟩ := hcomp u hu_cauchy
    rw [dConvergesTo_iff] at hp
    have hp_real : Tendsto (fun n ↦ |(p : ℝ) - (u n : ℝ)|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hp.const_mul (2 : ℝ))
        (fun n ↦ abs_nonneg _)
        (fun n ↦ abs_sub_le_two_mul_wilsonQuasiMetric (u n : ℝ) (p : ℝ))
    have hp_tendsto : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (p : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_real ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _), abs_sub_comm] at h
      rwa [Real.dist_eq]
    have hp0 : (p : ℝ) = 0 := tendsto_nhds_unique hp_tendsto hu_zero
    exact p.2.1.ne' hp0
  have hf_scale : ∀ x y : Set.Ioc (0 : ℝ) 1,
      iocWilsonQuasiMetric (f x) (f y) = iocWilsonQuasiMetric x y / 2 := by
    intro x y
    simp only [f, iocWilsonQuasiMetric_apply, wilsonQuasiMetric_apply]
    have hsub : (y : ℝ) / 2 - (x : ℝ) / 2 = ((y : ℝ) - (x : ℝ)) / 2 := by ring
    rw [hsub, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    ring
  have hf_cont : IsLeftSeqContinuous iocWilsonQuasiMetric f := by
    rw [isLeftSeqContinuous_iff]
    intro u p hu
    rw [dConvergesTo_iff] at hu ⊢
    have hfun : (fun n ↦ iocWilsonQuasiMetric (f (u n)) (f p)) =
        fun n ↦ iocWilsonQuasiMetric (u n) p / 2 :=
      funext fun n ↦ hf_scale (u n) p
    rw [hfun]
    simpa only [zero_div] using hu.div_const (2 : ℝ)
  have hf_contr : ∀ x y : Set.Ioc (0 : ℝ) 1,
      iocWilsonQuasiMetric (f x) (f y) ≤
        max (halfPhi (Real.toNNReal (iocWilsonQuasiMetric x y)) : ℝ)
          (max (halfPhi (Real.toNNReal (iocWilsonQuasiMetric x (f x))) : ℝ)
            (halfPhi (Real.toNNReal (iocWilsonQuasiMetric y (f y))) : ℝ)) := by
    intro x y
    have h1 : iocWilsonQuasiMetric (f x) (f y) =
        (halfPhi (Real.toNNReal (iocWilsonQuasiMetric x y)) : ℝ) := by
      rw [hf_scale x y, halfPhi_apply, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (hqm.nonneg x y)]
    exact h1.le.trans (le_max_left _ _)
  have hnofix : ∀ x : Set.Ioc (0 : ℝ) 1, ¬ IsFixedPt f x := by
    intro x hx
    have hval : (x : ℝ) / 2 = (x : ℝ) := congrArg Subtype.val hx.eq
    linarith [x.2.1]
  exact ⟨hqm, hnotA2, hw3, hnotComp, hf_cont, memPhi_halfPhi, hf_contr, hnofix⟩

/-- Asymmetric tail quasi-metric on `ℕ`: `natTailQuasiMetric x y = 0` for `x = y` and `(1/2)^x`
for `x ≠ y`. -/
noncomputable def natTailQuasiMetric (x y : ℕ) : ℝ :=
  if x = y then 0 else (1 / 2 : ℝ) ^ x

/-- Definitional unfolding of `natTailQuasiMetric`. -/
theorem natTailQuasiMetric_def (x y : ℕ) :
    natTailQuasiMetric x y = if x = y then 0 else (1 / 2 : ℝ) ^ x :=
  rfl

/-- Diagonal vanishing of `natTailQuasiMetric`. -/
@[simp, grind =]
theorem natTailQuasiMetric_self (x : ℕ) : natTailQuasiMetric x x = 0 := by
  simp [natTailQuasiMetric_def]

/-- Off-diagonal formula for `natTailQuasiMetric`. -/
theorem natTailQuasiMetric_of_ne {x y : ℕ} (hxy : x ≠ y) :
    natTailQuasiMetric x y = (1 / 2 : ℝ) ^ x := by
  rw [natTailQuasiMetric_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy

/-- `(ℕ, natTailQuasiMetric)` is a left-complete asymmetric quasi-metric space violating `(W3)`. -/
theorem isCompleteQuasiMetric_natTailQuasiMetric :
    IsCompleteQuasiMetric natTailQuasiMetric ∧
      ¬ SatisfiesA2 natTailQuasiMetric ∧
      ¬ SatisfiesW3 natTailQuasiMetric := by
  have hnonneg : IsNonnegDist natTailQuasiMetric := by
    rw [isNonnegDist_iff]
    intro x y
    by_cases h : x = y
    · simp [h]
    · rw [natTailQuasiMetric_of_ne h]
      positivity
  have ha1 : SatisfiesA1 natTailQuasiMetric := by
    rw [satisfiesA1_iff]
    intro x y
    by_cases h : x = y
    · simp [h]
    · rw [natTailQuasiMetric_of_ne h]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ x := by positivity
      exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun hxy ↦ absurd hxy h⟩
  have ha3 : SatisfiesA3 natTailQuasiMetric := by
    rw [satisfiesA3_iff]
    intro x y z
    by_cases hxy : x = y
    · rw [hxy, natTailQuasiMetric_self]
      linarith [hnonneg y z, hnonneg z y]
    · by_cases hxz : x = z
      · rw [hxz, natTailQuasiMetric_self, zero_add]
      · rw [natTailQuasiMetric_of_ne hxy, natTailQuasiMetric_of_ne hxz]
        linarith [hnonneg z y]
  have hqm : IsQuasiMetric natTailQuasiMetric :=
    isQuasiMetric_iff.mpr ⟨hnonneg, ha1, ha3⟩
  have hcomp : IsCompleteQuasiMetric natTailQuasiMetric := by
    rw [isCompleteQuasiMetric_iff]
    refine ⟨hqm, fun u hu ↦ ?_⟩
    by_cases hev : ∃ c : ℕ, ∀ᶠ n in atTop, u n = c
    · obtain ⟨c, hc⟩ := hev
      refine ⟨c, (dConvergesTo_iff_eps hnonneg).mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp hc
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hN n hn, natTailQuasiMetric_self]
      exact hε
    · refine ⟨0, (dConvergesTo_iff_eps hnonneg).mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := isLeftCauchy_iff.mp hu ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hex_diff : ∃ m > n, u m ≠ u n := by
        by_contra hall
        push Not at hall
        exact hev ⟨u n, eventually_atTop.mpr ⟨n + 1, fun m hm ↦ hall m (by omega)⟩⟩
      obtain ⟨m, hnm, hne⟩ := hex_diff
      have hlt : (1 / 2 : ℝ) ^ (u n) < ε := by
        have h1 := hN hn hnm
        rwa [natTailQuasiMetric_of_ne hne.symm] at h1
      by_cases hu0 : u n = 0
      · rw [hu0, natTailQuasiMetric_self]
        exact hε
      · rwa [natTailQuasiMetric_of_ne hu0]
  have hnotA2 : ¬ SatisfiesA2 natTailQuasiMetric := by
    rw [satisfiesA2_iff]
    intro hsym
    have h := hsym 0 1
    norm_num [natTailQuasiMetric_def] at h
  have hnotW3 : ¬ SatisfiesW3 natTailQuasiMetric := by
    rw [satisfiesW3_iff]
    intro hw3
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hconv : ∀ y : ℕ, DConvergesTo natTailQuasiMetric id y := by
      intro y
      rw [dConvergesTo_iff]
      have hev : (fun n : ℕ ↦ natTailQuasiMetric n y) =ᶠ[atTop] fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
        filter_upwards [eventually_gt_atTop y] with n hn
        exact natTailQuasiMetric_of_ne hn.ne'
      exact hpow.congr' hev.symm
    exact Nat.zero_ne_one (hw3 (hconv 0) (hconv 1))
  exact ⟨hcomp, hnotA2, hnotW3⟩

/-- Counterexample showing `(W3)` cannot be omitted even on a left-complete quasi-metric space:
on `(ℕ, natTailQuasiMetric)`, the successor map `n ↦ n + 1` is left sequentially `d`-continuous
and satisfies both `IsContraction` (with factor `1 / 2`) and the extended `Φ`-contraction
inequality with `halfPhi`, yet has no fixed point in `ℕ`. -/
theorem errata_thm5_1_complete_not_w3_counterexample :
    IsCompleteQuasiMetric natTailQuasiMetric ∧
      ¬ SatisfiesW3 natTailQuasiMetric ∧
      IsLeftSeqContinuous natTailQuasiMetric (· + 1) ∧
      IsContraction natTailQuasiMetric (· + 1) ∧
      MemPhi halfPhi ∧
      (∀ x y : ℕ,
        natTailQuasiMetric (x + 1) (y + 1) ≤
          max (halfPhi (Real.toNNReal (natTailQuasiMetric x y)) : ℝ)
            (max (halfPhi (Real.toNNReal (natTailQuasiMetric x (x + 1))) : ℝ)
              (halfPhi (Real.toNNReal (natTailQuasiMetric y (y + 1))) : ℝ))) ∧
      ∀ x : ℕ, ¬ IsFixedPt (· + 1) x := by
  obtain ⟨hcomp, _, hnotW3⟩ := isCompleteQuasiMetric_natTailQuasiMetric
  have hqm : IsQuasiMetric natTailQuasiMetric := (isCompleteQuasiMetric_iff.mp hcomp).1
  have hscale : ∀ x y : ℕ,
      natTailQuasiMetric (x + 1) (y + 1) = (1 / 2 : ℝ) * natTailQuasiMetric x y := by
    intro x y
    by_cases h : x = y
    · simp [h]
    · have h1 : x + 1 ≠ y + 1 := by omega
      rw [natTailQuasiMetric_of_ne h1, natTailQuasiMetric_of_ne h, pow_succ']
  have hcont : IsLeftSeqContinuous natTailQuasiMetric (· + 1) := by
    rw [isLeftSeqContinuous_iff]
    intro u p hu
    rw [dConvergesTo_iff] at hu ⊢
    simpa [hscale] using hu.const_mul (1 / 2 : ℝ)
  have hbanach : IsContraction natTailQuasiMetric (· + 1) := by
    rw [isContraction_iff]
    exact ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ (hscale x y).le⟩
  have hcontr : ∀ x y : ℕ,
      natTailQuasiMetric (x + 1) (y + 1) ≤
        max (halfPhi (Real.toNNReal (natTailQuasiMetric x y)) : ℝ)
          (max (halfPhi (Real.toNNReal (natTailQuasiMetric x (x + 1))) : ℝ)
            (halfPhi (Real.toNNReal (natTailQuasiMetric y (y + 1))) : ℝ)) := by
    intro x y
    have h1 : natTailQuasiMetric (x + 1) (y + 1) =
        (halfPhi (Real.toNNReal (natTailQuasiMetric x y)) : ℝ) := by
      rw [hscale x y, halfPhi_apply, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (hqm.nonneg x y)]
      ring
    exact h1.le.trans (le_max_left _ _)
  exact ⟨hcomp, hnotW3, hcont, hbanach, memPhi_halfPhi, hcontr,
    fun x hx ↦ by change x + 1 = x at hx; omega⟩

/-- Piecewise-linear map `x ↦ max 0 (min (2 * (x - 4)) (1 / 5))` on `ℝ`, witnessing genuine
extended `Φ`-contraction behavior on `(ℝ, wilsonQuasiMetric)` without being a nonlinear
contraction. -/
noncomputable def wilsonExtendedMap (x : ℝ) : ℝ :=
  max 0 (min (2 * (x - 4)) (1 / 5))

/-- Definitional unfolding of `wilsonExtendedMap`. -/
theorem wilsonExtendedMap_def (x : ℝ) :
    wilsonExtendedMap x = max 0 (min (2 * (x - 4)) (1 / 5)) :=
  rfl

/-- Evaluation of `wilsonExtendedMap`. -/
@[simp, grind =]
theorem wilsonExtendedMap_apply (x : ℝ) :
    wilsonExtendedMap x = max 0 (min (2 * (x - 4)) (1 / 5)) :=
  rfl

private lemma abs_min_const_sub_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  rcases le_total u c with hu | hu <;> rcases le_total v c with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv, abs_le]
    exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
      by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
  · rw [min_eq_right hu, min_eq_left hv, abs_le]
    exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
      by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
  · rw [min_eq_right hu, min_eq_right hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_max_const_sub_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_le]
    exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
      by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
  · rw [max_eq_left hu, max_eq_right hv, abs_le]
    exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
      by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_wilsonExtendedMap_sub_le (x y : ℝ) :
    |wilsonExtendedMap y - wilsonExtendedMap x| ≤ 2 * |y - x| := by
  rw [wilsonExtendedMap_apply, wilsonExtendedMap_apply]
  have h1 := abs_max_const_sub_le 0 (min (2 * (y - 4)) (1 / 5)) (min (2 * (x - 4)) (1 / 5))
  have h2 := abs_min_const_sub_le (2 * (y - 4)) (2 * (x - 4)) (1 / 5)
  have h3 : |2 * (y - 4) - 2 * (x - 4)| = 2 * |y - x| := by
    have hsub : 2 * (y - 4) - 2 * (x - 4) = 2 * (y - x) := by ring
    rw [hsub, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  linarith

/-- Non-degenerate intended-domain witness on `(ℝ, wilsonQuasiMetric)` with `truncatedHalfPhi`:
`wilsonExtendedMap` satisfies every hypothesis of the repaired quasi-metric fixed-point theorem
(asymmetric complete quasi-metric with `(W3)`, left sequential `d`-continuity, non-Boyd–Wong
`truncatedHalfPhi ∈ Φ`, and unique fixed point `0`), while strictly violating
`IsNonlinearContraction wilsonQuasiMetric wilsonExtendedMap`. -/
theorem exists_wilsonQuasiMetric_extended_contraction_witness :
    IsCompleteQuasiMetric wilsonQuasiMetric ∧
      ¬ SatisfiesA2 wilsonQuasiMetric ∧
      SatisfiesW3 wilsonQuasiMetric ∧
      MemPhi truncatedHalfPhi ∧
      rightLimsup truncatedHalfPhi (1 / 2) = 1 / 2 ∧
      IsLeftSeqContinuous wilsonQuasiMetric wilsonExtendedMap ∧
      ¬ IsNonlinearContraction wilsonQuasiMetric wilsonExtendedMap ∧
      (∀ x y : ℝ,
        wilsonQuasiMetric (wilsonExtendedMap x) (wilsonExtendedMap y) ≤
          max (truncatedHalfPhi (Real.toNNReal (wilsonQuasiMetric x y)) : ℝ)
            (max
              (truncatedHalfPhi
                (Real.toNNReal (wilsonQuasiMetric x (wilsonExtendedMap x))) : ℝ)
              (truncatedHalfPhi
                (Real.toNNReal (wilsonQuasiMetric y (wilsonExtendedMap y))) : ℝ))) ∧
      IsFixedPt wilsonExtendedMap 0 ∧
      (∀ z : ℝ, IsFixedPt wilsonExtendedMap z → z = 0) ∧
      (∀ x : ℝ, DConvergesTo wilsonQuasiMetric (picardIter wilsonExtendedMap x) 0) := by
  have hrange : ∀ x : ℝ, 0 ≤ wilsonExtendedMap x ∧ wilsonExtendedMap x ≤ 1 / 5 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcont : IsLeftSeqContinuous wilsonQuasiMetric wilsonExtendedMap := by
    rw [isLeftSeqContinuous_iff]
    intro u p hu
    rw [dConvergesTo_iff] at hu ⊢
    have hmul : Tendsto (fun n ↦ 6 * wilsonQuasiMetric (u n) p) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (6 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun n ↦ isQuasiMetric_wilsonQuasiMetric.nonneg _ _) fun n ↦ ?_
    have h1 := wilsonQuasiMetric_le_three_div_two_mul_abs_sub
      (wilsonExtendedMap (u n)) (wilsonExtendedMap p)
    have h2 := abs_wilsonExtendedMap_sub_le (u n) p
    have h3 := abs_sub_le_two_mul_wilsonQuasiMetric (u n) p
    linarith
  have hnot_nonlin : ¬ IsNonlinearContraction wilsonQuasiMetric wilsonExtendedMap := by
    rw [isNonlinearContraction_iff]
    rintro ⟨φ, hφ, hle⟩
    have h4 : wilsonExtendedMap 4 = 0 := by norm_num [wilsonExtendedMap_apply]
    have h41 : wilsonExtendedMap (41 / 10) = 1 / 5 := by norm_num [wilsonExtendedMap_apply]
    have hd_in : wilsonQuasiMetric 4 (41 / 10) = 3 / 20 := by
      norm_num [wilsonQuasiMetric_apply]
    have hd_out :
        wilsonQuasiMetric (wilsonExtendedMap 4) (wilsonExtendedMap (41 / 10)) = 3 / 10 := by
      rw [h4, h41]
      norm_num [wilsonQuasiMetric_apply]
    have hstep := hle 4 (41 / 10)
    rw [hd_in, hd_out] at hstep
    have hpos : (0 : ℝ≥0) < Real.toNNReal (3 / 20 : ℝ) := by
      rw [Real.toNNReal_pos]
      norm_num
    have hlt : (φ (Real.toNNReal (3 / 20 : ℝ)) : ℝ) < 3 / 20 := by
      have h := NNReal.coe_lt_coe.mpr (hφ _ hpos)
      rwa [Real.coe_toNNReal _ (by norm_num)] at h
    linarith
  have htrunc_of_gt : ∀ z : ℝ, 3 < z →
      (truncatedHalfPhi (Real.toNNReal (wilsonQuasiMetric z (wilsonExtendedMap z))) : ℝ) =
        1 / 2 := by
    intro z hz
    have hz_f : wilsonExtendedMap z ≤ 1 / 5 := (hrange z).2
    have hsub : wilsonExtendedMap z - z < 0 := by linarith
    have hval : 1 / 2 < wilsonQuasiMetric z (wilsonExtendedMap z) := by
      rw [wilsonQuasiMetric_apply, abs_of_neg hsub]
      linarith
    have h12 : (1 / 2 : ℝ≥0) = Real.toNNReal (1 / 2 : ℝ) := by
      ext; norm_num
    have hgt : (1 / 2 : ℝ≥0) < Real.toNNReal (wilsonQuasiMetric z (wilsonExtendedMap z)) := by
      rw [h12]
      exact (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr hval
    rw [truncatedHalfPhi_of_lt hgt]
    norm_num
  have hlhs_le : ∀ x y : ℝ,
      wilsonQuasiMetric (wilsonExtendedMap x) (wilsonExtendedMap y) ≤ 1 / 2 := by
    intro x y
    have habs : |wilsonExtendedMap y - wilsonExtendedMap x| ≤ 1 / 5 :=
      abs_sub_le_iff.mpr
        ⟨by linarith [(hrange x).1, (hrange y).2],
         by linarith [(hrange y).1, (hrange x).2]⟩
    linarith [wilsonQuasiMetric_le_three_div_two_mul_abs_sub
      (wilsonExtendedMap x) (wilsonExtendedMap y)]
  have hcontr : ∀ x y : ℝ,
      wilsonQuasiMetric (wilsonExtendedMap x) (wilsonExtendedMap y) ≤
        max (truncatedHalfPhi (Real.toNNReal (wilsonQuasiMetric x y)) : ℝ)
          (max
            (truncatedHalfPhi
              (Real.toNNReal (wilsonQuasiMetric x (wilsonExtendedMap x))) : ℝ)
            (truncatedHalfPhi
              (Real.toNNReal (wilsonQuasiMetric y (wilsonExtendedMap y))) : ℝ)) := by
    intro x y
    by_cases hx3 : x ≤ 3
    · by_cases hy3 : y ≤ 3
      · have hfx : wilsonExtendedMap x = 0 :=
          max_eq_left ((min_le_left _ _).trans (by linarith))
        have hfy : wilsonExtendedMap y = 0 :=
          max_eq_left ((min_le_left _ _).trans (by linarith))
        rw [hfx, hfy, isQuasiMetric_wilsonQuasiMetric.self 0]
        exact le_max_of_le_left (by positivity)
      · refine (hlhs_le x y).trans ?_
        rw [← htrunc_of_gt y (lt_of_not_ge hy3)]
        exact (le_max_right _ _).trans (le_max_right _ _)
    · refine (hlhs_le x y).trans ?_
      rw [← htrunc_of_gt x (lt_of_not_ge hx3)]
      exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨y, hy_fix, hy_uniq, hy_conv, _⟩ :=
    existsUnique_fixedPt_of_completeQuasiMetric_extended_memPhi
      isCompleteQuasiMetric_wilsonQuasiMetric satisfiesW3_wilsonQuasiMetric hcont
      memPhi_truncatedHalfPhi memPhi_truncatedHalfPhi memPhi_truncatedHalfPhi hcontr
  have hfix0 : IsFixedPt wilsonExtendedMap 0 := by
    change wilsonExtendedMap 0 = 0
    norm_num [wilsonExtendedMap_apply]
  have hy0 : y = 0 := (hy_uniq 0 hfix0).symm
  subst hy0
  exact ⟨isCompleteQuasiMetric_wilsonQuasiMetric, not_satisfiesA2_wilsonQuasiMetric,
    satisfiesW3_wilsonQuasiMetric, memPhi_truncatedHalfPhi, rightLimsup_truncatedHalfPhi_half,
    hcont, hnot_nonlin, hcontr, hfix0, hy_uniq, hy_conv⟩

end Papers.arxiv_2309_10429
