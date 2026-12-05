module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreRegularizer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.Framework

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharpness Counterexamples for the Section 3.1 SIR Generation Framework

This module formalizes under standard Lean axioms the two counterexamples demonstrating the exact
domain and monotonicity hypotheses required in Theorem 1 (Eq. (8), `\label{Pro_Ope}`) and
Proposition 1(iii) (`\label{solution-proximal}`) of Zhi-Yong Wang and Hing Cheung So,
*"A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion"*
(`arXiv:2310.04954v1`):

1. `theorem1_eq8_counterexample`: using `cubicCounterexampleH`, $\phi_{h,1} \in C^1(\mathbb{R})$,
   $g$ is convex on $\mathbb{R}$, and all Legendre conjugate suprema are finite, yet at $x = 1/2$
   the true proximity operator is $0$ whereas $\max\{0, |x| - a h'(|x|)\}\,\mathrm{sign}(x) = 1/4$.
2. `proposition1_iii_counterexample`: using `quadCounterexampleH`, $\phi_{h,1} \in C^1(\mathbb{R})$,
   $g$ is convex on $\mathbb{R}$, $\phi_{h,1}$ is strictly concave on $(1, \infty)$, and all
   Legendre conjugate suprema are finite, yet at $x = 3$ we have $3 - g'(3) = -3$, so
   $|3 - g'(3)| = 3 > 1$.

## Main declarations

- `Papers.«arxiv-2310.04954».cubicCounterexampleH`,
  `Papers.«arxiv-2310.04954».cubicCounterexampleH_def`,
  `Papers.«arxiv-2310.04954».theorem1_eq8_counterexample`.
- `Papers.«arxiv-2310.04954».quadCounterexampleH`,
  `Papers.«arxiv-2310.04954».quadCounterexampleH_def`,
  `Papers.«arxiv-2310.04954».proposition1_iii_counterexample`.

## Source correspondence

- **Eq. (8) (`\label{Pro_Ope}`) domain discrepancy**: `cubicCounterexampleH`,
  `theorem1_eq8_counterexample`.
- **Proposition 1(iii) monotonicity discrepancy**: `quadCounterexampleH`,
  `proposition1_iii_counterexample`.

## Formalization notes

See `README.md#formalization-notes` (Items 1 and 2).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

private noncomputable def tailGapDeriv (q' : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 then x + q' (-x) else if x ≤ 1 then x else x - q' x

private lemma hasDerivAt_tailGap {q q' : ℝ → ℝ} (hq1 : q 1 = 0) (hq'1 : q' 1 = 0)
    (hqd : ∀ t : ℝ, HasDerivAt q (q' t) t) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z|)
      (tailGapDeriv q' x) x := by
  let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z|
  have hsq : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := fun z ↦ by
    convert (hasDerivAt_pow 2 z).div_const 2 using 1
    ring
  have hmid : ∀ z : ℝ, |z| ≤ 1 → f z = z ^ 2 / 2 := fun z hz ↦ by
    simp [f, hz]
  have hpos_ge : ∀ z : ℝ, 1 ≤ z → f z = z ^ 2 / 2 - q z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp [f, hq1]
    · dsimp only [f]
      rw [abs_of_pos (by linarith), ite_eq_right_iff.2 fun h ↦ by linarith]
  have hneg_le : ∀ z : ℝ, z ≤ -1 → f z = z ^ 2 / 2 - q (-z) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp [f, hq1]
    · dsimp only [f]
      rw [abs_of_neg (by linarith), ite_eq_right_iff.2 fun h ↦ by linarith]
  have hpos_deriv : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - q t) (z - q' z) z :=
    fun z ↦ (hsq z).sub (hqd z)
  have hneg_deriv : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - q (-t)) (z + q' (-z)) z :=
    fun z ↦ by
      have hcomp : HasDerivAt (fun t : ℝ ↦ q (-t)) (q' (-z) * -1) z :=
        (hqd (-z)).comp z (hasDerivAt_neg z)
      exact ((hsq z).sub hcomp).congr_deriv (by ring)
  rcases lt_trichotomy x (-1) with hlt_neg | rfl | hgt_neg
  · have hev : f =ᶠ[𝓝 x] fun z ↦ z ^ 2 / 2 - q (-z) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt_neg) fun z hz ↦ hneg_le z (le_of_lt hz)
    have hd : tailGapDeriv q' x = x + q' (-x) := ite_eq_left_iff.2 fun h ↦ absurd hlt_neg h
    rw [hd]
    exact (hneg_deriv x).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt f (-1) (Set.Iic (-1)) (-1) := by
      have h1 := (hneg_deriv (-1)).hasDerivWithinAt (s := Set.Iic (-1))
      have hval : (-1 : ℝ) + q' (-(-1 : ℝ)) = -1 := by
        rw [neg_neg, hq'1, add_zero]
      rw [hval] at h1
      exact h1.congr (fun z hz ↦ hneg_le z hz) (hneg_le (-1) le_rfl)
    have hright : HasDerivWithinAt f (-1) (Set.Ici (-1)) (-1) := by
      have hev : f =ᶠ[𝓝[≥] (-1 : ℝ)] fun z ↦ z ^ 2 / 2 :=
        Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1))
          fun z hz ↦ hmid z (abs_le.2 hz)
      exact (hsq (-1)).hasDerivWithinAt.congr_of_eventuallyEq hev (hmid (-1) (by simp))
    have hd : tailGapDeriv q' (-1) = -1 := by norm_num [tailGapDeriv]
    rw [hd]
    exact hasDerivWithinAt_univ.1 (by simpa only [Set.Iic_union_Ici] using hleft.union hright)
  · rcases lt_trichotomy x 1 with hlt_one | rfl | hgt_one
    · have hev : f =ᶠ[𝓝 x] fun z ↦ z ^ 2 / 2 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_neg hlt_one)
          fun z hz ↦ hmid z (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
      have hd : tailGapDeriv q' x = x := by
        rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith,
          ite_eq_left_iff.2 fun h ↦ by linarith]
      rw [hd]
      exact (hsq x).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt f 1 (Set.Iic 1) 1 := by
        have hev : f =ᶠ[𝓝[≤] (1 : ℝ)] fun z ↦ z ^ 2 / 2 :=
          Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))
            fun z hz ↦ hmid z (abs_le.2 hz)
        exact (hsq 1).hasDerivWithinAt.congr_of_eventuallyEq hev (hmid 1 (by simp))
      have hright : HasDerivWithinAt f 1 (Set.Ici 1) 1 := by
        have h1 := (hpos_deriv 1).hasDerivWithinAt (s := Set.Ici 1)
        have hval : (1 : ℝ) - q' 1 = 1 := by rw [hq'1, sub_zero]
        rw [hval] at h1
        exact h1.congr (fun z hz ↦ hpos_ge z hz) (hpos_ge 1 le_rfl)
      have hd : tailGapDeriv q' 1 = 1 := by norm_num [tailGapDeriv]
      rw [hd]
      exact hasDerivWithinAt_univ.1 (by simpa only [Set.Iic_union_Ici] using hleft.union hright)
    · have hev : f =ᶠ[𝓝 x] fun z ↦ z ^ 2 / 2 - q z :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt_one) fun z hz ↦ hpos_ge z (le_of_lt hz)
      have hd : tailGapDeriv q' x = x - q' x := by
        rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith,
          ite_eq_right_iff.2 fun h ↦ by linarith]
      rw [hd]
      exact (hpos_deriv x).congr_of_eventuallyEq hev

private lemma contDiff_one_and_convexOn_tailGap {q q' : ℝ → ℝ} (hq1 : q 1 = 0) (hq'1 : q' 1 = 0)
    (hqd : ∀ t : ℝ, HasDerivAt q (q' t) t) (hqc : Continuous q')
    (hq'nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ q' t) (hq'mono : MonotoneOn q' (Set.Ici 1)) :
    ContDiff ℝ 1 (fun z : ℝ ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z|) ∧
      ConvexOn ℝ Set.univ
        (Optimization.halfQuadResidual (fun z : ℝ ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z|)) := by
  let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z|
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (tailGapDeriv q' x) x := hasDerivAt_tailGap hq1 hq'1 hqd
  have hderiv_eq : deriv f = tailGapDeriv q' := funext fun x ↦ (hf_deriv x).deriv
  have hC1 : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hf_deriv x).differentiableAt, ?_⟩
    rw [hderiv_eq]
    have h1 : ContinuousOn (tailGapDeriv q') (Set.Iic (-1)) := by
      refine (continuous_id.add (hqc.comp continuous_neg)).continuousOn.congr
        fun x (hx : x ≤ -1) ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hlt
      · norm_num [tailGapDeriv, hq'1]
      · rw [tailGapDeriv, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
        rfl
    have h2 : ContinuousOn (tailGapDeriv q') (Set.Icc (-1) 1) := by
      refine continuousOn_id.congr fun x (hx : x ∈ Set.Icc (-1) 1) ↦ ?_
      rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith [hx.1],
        ite_eq_left_iff.2 fun h ↦ by linarith [hx.2]]
      rfl
    have h3 : ContinuousOn (tailGapDeriv q') (Set.Ici 1) := by
      refine (continuous_id.sub hqc).continuousOn.congr fun x (hx : 1 ≤ x) ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hlt
      · norm_num [tailGapDeriv, hq'1]
      · rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith,
          ite_eq_right_iff.2 fun h ↦ by linarith]
        rfl
    have h23 : ContinuousOn (tailGapDeriv q') (Set.Ici (-1)) := by
      have hunion : Set.Icc (-1 : ℝ) 1 ∪ Set.Ici 1 = Set.Ici (-1) := by
        ext x
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (⟨h1, _⟩ | h1) <;> linarith
        · intro h1
          rcases le_or_gt x 1 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h2.le
      rw [← hunion]
      exact h2.union_of_isClosed h3 isClosed_Icc isClosed_Ici
    have huniv : Set.Iic (-1 : ℝ) ∪ Set.Ici (-1) = Set.univ := Set.Iic_union_Ici
    rw [← continuousOn_univ, ← huniv]
    exact h1.union_of_isClosed h23 isClosed_Iic isClosed_Ici
  have hdiff : Differentiable ℝ f := hC1.differentiable one_ne_zero
  have hconv : ConvexOn ℝ Set.univ (Optimization.halfQuadResidual f) := by
    refine Monotone.convexOn_univ_of_deriv
      (((differentiable_id.pow 2).div_const 2).sub hdiff) ?_
    intro x y hxy
    have hdx : deriv (Optimization.halfQuadResidual f) x = x - tailGapDeriv q' x := by
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1
        ring
      exact (hsq.sub (hf_deriv x)).deriv
    have hdy : deriv (Optimization.halfQuadResidual f) y = y - tailGapDeriv q' y := by
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1
        ring
      exact (hsq.sub (hf_deriv y)).deriv
    rw [hdx, hdy]
    have hneg : ∀ z : ℝ, z < -1 → z - tailGapDeriv q' z = -q' (-z) := fun z hz ↦ by
      rw [tailGapDeriv, ite_eq_left_iff.2 fun h ↦ by linarith]
      ring
    have hmid : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → z - tailGapDeriv q' z = 0 := fun z hz1 hz2 ↦ by
      rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith,
        ite_eq_left_iff.2 fun h ↦ by linarith, sub_self]
    have hpos : ∀ z : ℝ, 1 < z → z - tailGapDeriv q' z = q' z := fun z hz ↦ by
      rw [tailGapDeriv, ite_eq_right_iff.2 fun h ↦ by linarith,
        ite_eq_right_iff.2 fun h ↦ by linarith]
      ring
    rcases lt_or_ge x (-1) with hx1 | hx1
    · rw [hneg x hx1]
      have hx_nonpos : -q' (-x) ≤ 0 := neg_nonpos.2 (hq'nonneg (-x) (by linarith))
      rcases lt_or_ge y (-1) with hy1 | hy1
      · rw [hneg y hy1]
        exact neg_le_neg (hq'mono (by change 1 ≤ -y; linarith)
          (by change 1 ≤ -x; linarith) (by linarith))
      · rcases le_or_gt y 1 with hy2 | hy2
        · rw [hmid y hy1 hy2]
          exact hx_nonpos
        · rw [hpos y hy2]
          exact hx_nonpos.trans (hq'nonneg y hy2.le)
    · rcases le_or_gt x 1 with hx2 | hx2
      · rw [hmid x hx1 hx2]
        have hy1 : -1 ≤ y := hx1.trans hxy
        rcases le_or_gt y 1 with hy2 | hy2
        · rw [hmid y hy1 hy2]
        · rw [hpos y hy2]
          exact hq'nonneg y hy2.le
      · have hy2 : 1 < y := hx2.trans_le hxy
        rw [hpos x hx2, hpos y hy2]
        exact hq'mono (by change 1 ≤ x; linarith) (by change 1 ≤ y; linarith) hxy
  exact ⟨hC1, hconv⟩

/-- Cubic tail profile $h(t) = (t - 1) + \frac{1}{2}(t - 1)^2 - \frac{1}{3}(t - 1)^3$ used to
demonstrate that `phiLoss cubicCounterexampleH 1 1 (1 / 2)` is $C^1$ with globally convex
half-quadratic residual while violating $t \le h'(t)$ on $(0, 1)$. -/
noncomputable def cubicCounterexampleH (t : ℝ) : ℝ :=
  (t - 1) + (t - 1) ^ 2 / 2 - (t - 1) ^ 3 / 3

/-- Definitional unfolding of `cubicCounterexampleH`. -/
theorem cubicCounterexampleH_def (t : ℝ) :
    cubicCounterexampleH t = (t - 1) + (t - 1) ^ 2 / 2 - (t - 1) ^ 3 / 3 := rfl

/-- Counterexample showing that the unguarded closed-form proximity formula requires
$t \le a\,h'(t)$ on $(0, \lambda]$: for `cubicCounterexampleH` at $\lambda = 1$, $a = 1$,
$b = 1/2$, `phiLoss` is $C^1$, `phiGen` is convex on $\mathbb{R}$, and all Legendre conjugate
suprema are finite, yet at $x = 1/2$ the true proximity operator is $0$ whereas
$\max\{0, |x| - a\,h'(|x|)\}\,\mathrm{sign}(x) = 1/4$. -/
theorem theorem1_eq8_counterexample :
    ContDiff ℝ 1 (phiLoss cubicCounterexampleH 1 1 (1 / 2)) ∧
      ConvexOn ℝ Set.univ (phiGen cubicCounterexampleH 1 1 (1 / 2)) ∧
      (∀ y : ℝ, BddAbove (Set.range fun x ↦
        phiLoss cubicCounterexampleH 1 1 (1 / 2) x - (x - y) ^ 2 / 2)) ∧
      deriv (phiGen cubicCounterexampleH 1 1 (1 / 2)) (1 / 2) = 0 ∧
      max 0 (|(1 / 2 : ℝ)| - 1 * deriv cubicCounterexampleH |(1 / 2 : ℝ)|) *
        Real.sign (1 / 2) = 1 / 4 := by
  let q : ℝ → ℝ := fun t ↦ (t - 1) ^ 3 / 3
  let q' : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hloss_eq : phiLoss cubicCounterexampleH 1 1 (1 / 2) =
      fun z : ℝ ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z| := by
    ext z
    by_cases hz : |z| ≤ 1
    · simp [hz]
    · simp only [phiLoss_def, cubicCounterexampleH_def, q, hz, ↓reduceIte]
      have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
      nlinarith [hz2]
  have hqd : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦
    ((((hasDerivAt_id t).sub_const 1).pow 3).div_const 3).congr_deriv (by simp [q'])
  obtain ⟨hC1, hconv⟩ := contDiff_one_and_convexOn_tailGap (by norm_num [q]) (by norm_num [q'])
    hqd (by fun_prop) (fun t _ ↦ sq_nonneg (t - 1))
    (fun x hx y hy hxy ↦ pow_le_pow_left₀ (sub_nonneg.2 hx) (sub_le_sub_right hxy 1) 2)
  rw [← hloss_eq] at hC1 hconv
  have hbdd : ∀ y : ℝ, BddAbove (Set.range fun x ↦
      phiLoss cubicCounterexampleH 1 1 (1 / 2) x - (x - y) ^ 2 / 2) := by
    intro y
    let s : ℝ := Real.sqrt (|y| + 1)
    refine ⟨max (1 / 2) (|y| + 1 + 2 * s ^ 3 / 3 - y ^ 2 / 2),
      Set.forall_mem_range.2 fun x ↦ ?_⟩
    by_cases hx : |x| ≤ 1
    · rw [phiLoss_apply_le cubicCounterexampleH hx]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
      exact le_max_of_le_left (by linarith [sq_nonneg (x - y)])
    · have hgt : 1 < |x| := lt_of_not_ge hx
      have heq : phiLoss cubicCounterexampleH 1 1 (1 / 2) x =
          x ^ 2 / 2 - (|x| - 1) ^ 3 / 3 := by
        rw [hloss_eq]
        dsimp only [q]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hx]
      rw [heq]
      let u : ℝ := |x| - 1
      have hu : 0 < u := sub_pos.2 hgt
      have hs : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = |y| + 1 := Real.sq_sqrt (by positivity)
      have hcub : 0 ≤ (u - s) ^ 2 * (u + 2 * s) := by positivity
      have hu3 : s ^ 2 * u - 2 * s ^ 3 / 3 ≤ u ^ 3 / 3 := by linarith
      have hxy : x * y ≤ |x| * |y| := le_abs_self (x * y) |>.trans_eq (abs_mul x y)
      have hquad : x ^ 2 / 2 - (x - y) ^ 2 / 2 = x * y - y ^ 2 / 2 := by ring
      have hs2u : s ^ 2 * u = (|y| + 1) * u := by rw [hs2]
      have hub : (|y| + 1) * u ≥ |x| * |y| - (|y| + 1) := by
        dsimp only [u]
        linarith
      exact le_max_of_le_right (by dsimp only [u] at hu3 hs2u ⊢; linarith)
  have hzero : deriv (phiGen cubicCounterexampleH 1 1 (1 / 2)) (1 / 2) = 0 :=
    theorem1_threshold_zero zero_lt_one (hC1.differentiable one_ne_zero) (1 / 2) (by norm_num)
  have hderiv_h : deriv cubicCounterexampleH (1 / 2) = 1 / 4 := by
    have h1 := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const 1).add
      ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const 1).pow 2).div_const 2)
    have h2 := h1.sub
      ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const 1).pow 3).div_const 3)
    have hd : HasDerivAt cubicCounterexampleH (1 / 4) (1 / 2) :=
      h2.congr_deriv (by norm_num)
    exact hd.deriv
  refine ⟨hC1, hconv, hbdd, hzero, ?_⟩
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hsign : Real.sign (1 / 2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  rw [habs, hsign, hderiv_h]
  norm_num

/-- Quadratic tail profile $h(t) = (t - 1) - (t - 1)^2$ used to show that strict concavity of
$\phi_{h,\lambda}$ on $(\lambda, \infty)$ without monotonicity on $(\lambda, \infty)$ does not
prevent $|x - g'(x)| \ge \lambda$ for large $x$. -/
noncomputable def quadCounterexampleH (t : ℝ) : ℝ :=
  (t - 1) - (t - 1) ^ 2

/-- Definitional unfolding of `quadCounterexampleH`. -/
theorem quadCounterexampleH_def (t : ℝ) :
    quadCounterexampleH t = (t - 1) - (t - 1) ^ 2 := rfl

/-- Counterexample showing that strict concavity of $\phi_{h,\lambda}$ on $(\lambda, \infty)$
alone does not yield strictly smaller bias than $\ell_1$ soft-thresholding: for
`quadCounterexampleH` at $\lambda = 1$, $a = 1$, $b = 1/2$, $\phi_{h,1}$ is $C^1$ and strictly
concave on $(1, \infty)$ with globally convex $g$ and finite Legendre conjugate suprema, yet at
$x = 3$ we have $g'(3) = 6$, so $3 - g'(3) = -3$ and $|3 - g'(3)| = 3 > 1$. -/
theorem proposition1_iii_counterexample :
    ContDiff ℝ 1 (phiLoss quadCounterexampleH 1 1 (1 / 2)) ∧
      ConvexOn ℝ Set.univ (phiGen quadCounterexampleH 1 1 (1 / 2)) ∧
      StrictConcaveOn ℝ (Set.Ioi 1) (phiLoss quadCounterexampleH 1 1 (1 / 2)) ∧
      (∀ y : ℝ, BddAbove (Set.range fun x ↦
        phiLoss quadCounterexampleH 1 1 (1 / 2) x - (x - y) ^ 2 / 2)) ∧
      deriv (phiGen quadCounterexampleH 1 1 (1 / 2)) 3 = 6 ∧
      ¬ (0 < (3 : ℝ) - deriv (phiGen quadCounterexampleH 1 1 (1 / 2)) 3) ∧
      ¬ (|(3 : ℝ) - deriv (phiGen quadCounterexampleH 1 1 (1 / 2)) 3| < 1) := by
  let q : ℝ → ℝ := fun t ↦ (3 / 2) * (t - 1) ^ 2
  let q' : ℝ → ℝ := fun t ↦ 3 * (t - 1)
  have hloss_eq : phiLoss quadCounterexampleH 1 1 (1 / 2) =
      fun z : ℝ ↦ z ^ 2 / 2 - if |z| ≤ 1 then 0 else q |z| := by
    ext z
    by_cases hz : |z| ≤ 1
    · simp [hz]
    · simp only [phiLoss_def, quadCounterexampleH_def, q, hz, ↓reduceIte]
      have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
      nlinarith [hz2]
  have hqd : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦
    ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by simp [q']; ring)
  obtain ⟨hC1, hconv⟩ := contDiff_one_and_convexOn_tailGap (by norm_num [q]) (by norm_num [q'])
    hqd (by fun_prop) (fun t ht ↦ mul_nonneg (by norm_num) (sub_nonneg.2 ht))
    (fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right hxy 1) (by norm_num))
  rw [← hloss_eq] at hC1 hconv
  have hconc : StrictConcaveOn ℝ (Set.Ioi 1) (phiLoss quadCounterexampleH 1 1 (1 / 2)) := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (1 : ℝ))
      (hC1.continuous.continuousOn) ?_
    rw [interior_Ioi]
    have hderiv_at : ∀ z : ℝ, 1 < z →
        deriv (phiLoss quadCounterexampleH 1 1 (1 / 2)) z = -2 * z + 3 := by
      intro z hz
      have hev : phiLoss quadCounterexampleH 1 1 (1 / 2) =ᶠ[𝓝 z]
          fun w ↦ -w ^ 2 + 3 * w - 3 / 2 := by
        refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) fun w (hw : 1 < w) ↦ ?_
        have habs : 1 < |w| := hw.trans_le (le_abs_self w)
        rw [phiLoss_apply_gt quadCounterexampleH habs, abs_of_pos (by linarith),
          quadCounterexampleH_def]
        ring
      have h1 := ((hasDerivAt_pow 2 z).neg).add ((hasDerivAt_id z).const_mul 3)
      have hd : HasDerivAt (fun w : ℝ ↦ -w ^ 2 + 3 * w - 3 / 2) (-2 * z + 3) z :=
        (h1.sub_const (3 / 2 : ℝ)).congr_deriv (by ring)
      exact (hd.congr_of_eventuallyEq hev).deriv
    intro x (hx : 1 < x) y (hy : 1 < y) hxy
    rw [hderiv_at x hx, hderiv_at y hy]
    linarith
  have hbdd : ∀ y : ℝ, BddAbove (Set.range fun x ↦
      phiLoss quadCounterexampleH 1 1 (1 / 2) x - (x - y) ^ 2 / 2) := by
    intro y
    refine ⟨3 / 4, Set.forall_mem_range.2 fun x ↦ ?_⟩
    have hloss_le : phiLoss quadCounterexampleH 1 1 (1 / 2) x ≤ 3 / 4 := by
      by_cases hx : |x| ≤ 1
      · rw [phiLoss_apply_le quadCounterexampleH hx]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
        linarith
      · rw [hloss_eq]
        dsimp only [q]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hx]
        have hz2 : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [sq_nonneg (|x| - 3 / 2), hz2]
    linarith [sq_nonneg (x - y)]
  have hd3 : deriv (phiGen quadCounterexampleH 1 1 (1 / 2)) 3 = 6 := by
    have hdh : DifferentiableAt ℝ quadCounterexampleH |(3 : ℝ)| := by
      change DifferentiableAt ℝ (fun t : ℝ ↦ (t - 1) - (t - 1) ^ 2) |(3 : ℝ)|
      fun_prop
    rw [theorem1_prox_gt zero_lt_one (hC1.differentiable one_ne_zero) hconv
      (by norm_num) hdh]
    have hd_quad : deriv quadCounterexampleH |(3 : ℝ)| = -3 := by
      have habs : |(3 : ℝ)| = 3 := by norm_num
      rw [habs]
      have h1 := ((hasDerivAt_id (3 : ℝ)).sub_const 1).sub
        (((hasDerivAt_id (3 : ℝ)).sub_const 1).pow 2)
      have hd : HasDerivAt quadCounterexampleH (-3) 3 :=
        h1.congr_deriv (by norm_num)
      exact hd.deriv
    have habs : |(3 : ℝ)| = 3 := by norm_num
    have hsign : Real.sign (3 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
    rw [hd_quad, habs, hsign]
    norm_num
  refine ⟨hC1, hconv, hconc, hbdd, hd3, ?_, ?_⟩ <;> rw [hd3] <;> norm_num

end Papers.arxiv_2310_04954
