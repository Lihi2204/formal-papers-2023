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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.Framework
public import Papers.arxiv_2310_04954.MoreauProximity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Quadratic-Tail Calculus for Generated Sparsity-Inducing Regularizers

This module provides shared $C^1$ regularity, half-quadratic residual convexity, conjugate
supremum attainment, nonconvexity criteria, Moreau–Fenchel duality, and strict bias reduction
theorems for even piecewise quadratic-tail losses
\[
  L(x) =
  \begin{cases}
    \frac{1}{2} x^2, & |x| \le \lambda, \\
    F(x), & |x| > \lambda,
  \end{cases}
\]
supporting the concrete HOW, HOC, and HOG instantiations in Section 3.1 of Zhi-Yong Wang and
Hing Cheung So, *"A framework to generate sparsity-inducing regularizers for enhanced low-rank
matrix completion"* (`arXiv:2310.04954v1`), under standard Lean axioms.

## Main declarations

- **Piecewise loss and derivative**: `pieceLoss`, `pieceDeriv`, `pieceLoss_def`, `pieceLoss_apply`,
  `pieceDeriv_def`, `pieceDeriv_apply`.
- **Regularity and convexity**: `contDiff_one_pieceLoss`, `convexOn_halfQuadResidual_pieceLoss`,
  `deriv_halfQuadResidual_pieceLoss`, `strictConcaveOn_pieceLoss_iff_strictAntiOn`.
- **Duality, conjugate attainment, nonconvexity, and bias**: `exists_max_conjugate_of_pieceLoss`,
  `not_convexOn_legendreRegReal_of_bounded`, `moreau_duality_of_loss`,
  `isSparsityInducing_of_loss`, `isSparsityInducingReg_of_loss`, `less_bias_of_loss`.

## Source correspondence

- Supports Section 3.1 (`\label{R-OR1MP}` and Table 1 `\label{regularization-funs}`) of
  `ICASSP2024_2.tex`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

/-- Piecewise quadratic-tail loss agreeing with $x^2 / 2$ on $|x| \le \lambda$ and with $F(x)$
on $|x| > \lambda$. -/
noncomputable def pieceLoss (lam : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 / 2 else F x

/-- Definitional unfolding of `pieceLoss`. -/
theorem pieceLoss_def (lam : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    pieceLoss lam F x = if |x| ≤ lam then x ^ 2 / 2 else F x := rfl

/-- Evaluation formula for `pieceLoss`. -/
@[simp, grind =]
theorem pieceLoss_apply (lam : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    pieceLoss lam F x = if |x| ≤ lam then x ^ 2 / 2 else F x := rfl

/-- Piecewise derivative agreeing with $x$ on $|x| \le \lambda$ and with $F'(x)$ on
$|x| > \lambda$. -/
noncomputable def pieceDeriv (lam : ℝ) (F' : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ lam then x else F' x

/-- Definitional unfolding of `pieceDeriv`. -/
theorem pieceDeriv_def (lam : ℝ) (F' : ℝ → ℝ) (x : ℝ) :
    pieceDeriv lam F' x = if |x| ≤ lam then x else F' x := rfl

/-- Evaluation formula for `pieceDeriv`. -/
@[simp, grind =]
theorem pieceDeriv_apply (lam : ℝ) (F' : ℝ → ℝ) (x : ℝ) :
    pieceDeriv lam F' x = if |x| ≤ lam then x else F' x := rfl

private lemma deriv_even_neg {F F' : ℝ → ℝ} (hFeven : ∀ x, F (-x) = F x)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (x : ℝ) :
    F' (-x) = -F' x := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (-t)) (F' (-x) * -1) x :=
    (hFd (-x)).comp x (hasDerivAt_neg x)
  have heq : (fun t : ℝ ↦ F (-t)) = F := funext hFeven
  rw [heq] at hcomp
  linarith [hcomp.deriv, (hFd x).deriv]

private lemma pieceLoss_even (lam : ℝ) {F : ℝ → ℝ} (hFeven : ∀ x, F (-x) = F x) (x : ℝ) :
    pieceLoss lam F (-x) = pieceLoss lam F x := by
  simp only [pieceLoss_apply, abs_neg, neg_sq, hFeven]

private lemma pieceDeriv_neg (lam : ℝ) {F F' : ℝ → ℝ} (hFeven : ∀ x, F (-x) = F x)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (x : ℝ) :
    pieceDeriv lam F' (-x) = -pieceDeriv lam F' x := by
  by_cases hx : |x| ≤ lam
  · simp [hx]
  · simp [abs_neg, hx, deriv_even_neg hFeven hFd x]

private lemma hasDerivAt_pieceLoss_pos {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pieceLoss lam F) (pieceDeriv lam F' x) x := by
  have hsq : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := fun z ↦ by
    convert (hasDerivAt_pow 2 z).div_const 2 using 1
    ring
  have hle : ∀ z : ℝ, |z| ≤ lam → pieceLoss lam F z = z ^ 2 / 2 := fun z hz ↦
    ite_eq_left_iff.2 fun h ↦ absurd hz h
  have hge : ∀ z : ℝ, lam ≤ z → pieceLoss lam F z = F z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · rw [hle lam (by simp [abs_of_pos hlam]), hFlam]
    · exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 (hlt.trans_le (le_abs_self z)))
  rcases lt_trichotomy x lam with hlt | h_eq | hgt
  · rw [pieceDeriv_apply, ite_eq_left_iff.2 (fun h ↦ absurd (abs_le.2 ⟨by linarith, hlt.le⟩) h)]
    exact (hsq x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx hlt)
      fun z hz ↦ hle z (abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩))
  · rw [h_eq]
    have hleft : HasDerivWithinAt (pieceLoss lam F) lam (Set.Iic lam) lam :=
      (hsq lam).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (by linarith : -lam < lam))
          fun z hz ↦ hle z (abs_le.2 hz)) (hle lam (by simp [abs_of_pos hlam]))
    have hright : HasDerivWithinAt (pieceLoss lam F) lam (Set.Ici lam) lam :=
      ((hFd lam).hasDerivWithinAt (s := Set.Ici lam)).congr_deriv hF'lam
        |>.congr (fun z hz ↦ hge z hz) (hge lam le_rfl)
    rw [pieceDeriv_apply, ite_eq_left_iff.2 (fun h ↦ absurd (by simp [abs_of_pos hlam]) h)]
    exact hasDerivWithinAt_univ.1 (by simpa only [Set.Iic_union_Ici] using hleft.union hright)
  · rw [pieceDeriv_apply,
      ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 (hgt.trans_le (le_abs_self x)))]
    exact (hFd x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z hz ↦ hge z (le_of_lt hz))

private lemma hasDerivAt_pieceLoss {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (x : ℝ) :
    HasDerivAt (pieceLoss lam F) (pieceDeriv lam F' x) x := by
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hcomp := (hasDerivAt_pieceLoss_pos hlam hFlam hF'lam hFd (neg_pos.2 hxneg)).comp
      x (hasDerivAt_neg x)
    have heq : (pieceLoss lam F ∘ Neg.neg) = pieceLoss lam F := funext (pieceLoss_even lam hFeven)
    have hd : pieceDeriv lam F' (-x) * -1 = pieceDeriv lam F' x := by
      rw [pieceDeriv_neg lam hFeven hFd x]
      ring
    rwa [heq, hd] at hcomp
  · have hev : pieceLoss lam F =ᶠ[𝓝 0] fun z ↦ z ^ 2 / 2 :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hlam) hlam) fun z hz ↦
        ite_eq_left_iff.2 fun h ↦ absurd (abs_le.2 ⟨hz.1.le, hz.2.le⟩) h
    have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).div_const 2 using 1
      ring
    rw [pieceDeriv_apply,
      ite_eq_left_iff.2 fun h ↦ absurd (by simpa using hlam.le : |(0 : ℝ)| ≤ lam) h]
    exact h0.congr_of_eventuallyEq hev
  · exact hasDerivAt_pieceLoss_pos hlam hFlam hF'lam hFd hxpos

/-- Continuous differentiability of an even piecewise quadratic-tail loss `pieceLoss lam F` when
`F` matches value `lam ^ 2 / 2` and derivative `lam` at the threshold `lam > 0`. -/
theorem contDiff_one_pieceLoss {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (hF'cont : Continuous F') :
    ContDiff ℝ 1 (pieceLoss lam F) := by
  have hd := hasDerivAt_pieceLoss hlam hFeven hFlam hF'lam hFd
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (pieceLoss lam F) = pieceDeriv lam F' from funext fun x ↦ (hd x).deriv]
  have h1 : ContinuousOn (pieceDeriv lam F') {x : ℝ | |x| ≤ lam} :=
    continuousOn_id.congr fun x (hx : |x| ≤ lam) ↦ ite_eq_left_iff.2 fun h ↦ absurd hx h
  have h2 : ContinuousOn (pieceDeriv lam F') {x : ℝ | lam ≤ |x|} := by
    refine hF'cont.continuousOn.congr fun x (hx : lam ≤ |x|) ↦ ?_
    rcases eq_or_lt_of_le hx with heq | hlt
    · rcases abs_eq hlam.le |>.1 heq.symm with rfl | rfl
      · rw [pieceDeriv_apply, ite_eq_left_iff.2 (fun h ↦ absurd heq.symm.le h), hF'lam]
      · rw [pieceDeriv_apply, ite_eq_left_iff.2 (fun h ↦ absurd heq.symm.le h),
          deriv_even_neg hFeven hFd lam, hF'lam]
    · exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hlt)
  have huniv : ({x : ℝ | |x| ≤ lam} ∪ {x : ℝ | lam ≤ |x|}) = Set.univ := by
    ext x
    simp [le_total]
  rw [← continuousOn_univ, ← huniv]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_abs continuous_const)
    (isClosed_le continuous_const continuous_abs)

private lemma deriv_halfQuadResidual_piece {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (z : ℝ) :
    deriv (Optimization.halfQuadResidual (pieceLoss lam F)) z = z - pieceDeriv lam F' z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := by
    convert (hasDerivAt_pow 2 z).div_const 2 using 1
    ring
  exact (hsq.sub (hasDerivAt_pieceLoss hlam hFeven hFlam hF'lam hFd z)).deriv

/-- Global convexity of the half-quadratic residual
`Optimization.halfQuadResidual (pieceLoss lam F)` when `t ↦ t - F' t` is nonnegative and
nondecreasing on `[lam, ∞)`. -/
theorem convexOn_halfQuadResidual_pieceLoss {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x)
    (hnonneg : ∀ t : ℝ, lam ≤ t → 0 ≤ t - F' t)
    (hmono : MonotoneOn (fun t : ℝ ↦ t - F' t) (Set.Ici lam)) :
    ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (pieceLoss lam F)) := by
  have hd := hasDerivAt_pieceLoss hlam hFeven hFlam hF'lam hFd
  refine Monotone.convexOn_univ_of_deriv
    (((differentiable_id.pow 2).div_const 2).sub fun x ↦ (hd x).differentiableAt) ?_
  intro x y hxy
  rw [deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd x,
    deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd y]
  let f : ℝ → ℝ := fun z ↦ z - pieceDeriv lam F' z
  change f x ≤ f y
  have hf_neg : ∀ z : ℝ, f (-z) = -f z := fun z ↦ by
    simp only [f, pieceDeriv_neg lam hFeven hFd z]
    ring
  have hf_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ f z := fun z hz ↦ by
    dsimp only [f, pieceDeriv]
    split_ifs with hle
    · linarith
    · exact hnonneg z (lt_of_not_ge (by rwa [abs_of_nonneg hz] at hle)).le
  have hf_mono_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    dsimp only [f, pieceDeriv]
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    rcases le_or_gt a lam with ha_le | ha_gt <;> rcases le_or_gt b lam with hb_le | hb_gt
    · simp [ha_le, hb_le]
    · simp only [ha_le, not_le.2 hb_gt, ↓reduceIte, sub_self]
      exact hnonneg b hb_gt.le
    · linarith
    · simp only [not_le.2 ha_gt, not_le.2 hb_gt, ↓reduceIte]
      exact hmono ha_gt.le hb_gt.le hab
  rcases le_total 0 x with hx | hx
  · exact hf_mono_nonneg x y hx hxy
  · rcases le_total 0 y with hy | hy
    · exact (show f x ≤ 0 by linarith [hf_neg x, hf_nonneg (-x) (neg_nonneg.2 hx)]).trans
        (hf_nonneg y hy)
    · have h1 := hf_mono_nonneg (-y) (-x) (neg_nonneg.2 hy) (neg_le_neg hxy)
      rw [hf_neg y, hf_neg x] at h1
      linarith

private lemma deriv_halfQuadResidual_pieceLoss_nonneg {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x)
    (hdom : ∀ t : ℝ, 0 < t → t ≤ lam → t ≤ F' t)
    (hnonneg : ∀ t : ℝ, lam ≤ t → 0 ≤ t - F' t) {x : ℝ} (hx : 0 ≤ x) :
    deriv (Optimization.halfQuadResidual (pieceLoss lam F)) x =
      max 0 (|x| - F' |x|) * Real.sign x := by
  rw [deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd x, abs_of_nonneg hx]
  rcases le_or_gt x lam with hle | hgt
  · rw [pieceDeriv_apply, ite_eq_left_iff.2 fun h ↦ absurd (by rwa [abs_of_nonneg hx]) h, sub_self]
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · rw [max_eq_left (sub_nonpos.2 (hdom x hxpos hle)), zero_mul]
  · have hxpos : 0 < x := hlam.trans hgt
    have hnot : ¬ |x| ≤ lam := fun h ↦ absurd (by rwa [abs_of_nonneg hx] at h) (not_le.2 hgt)
    rw [pieceDeriv_apply, ite_eq_right_iff.2 fun h ↦ absurd h hnot, Real.sign_of_pos hxpos,
      max_eq_right (hnonneg x hgt.le), mul_one]

/-- Exact global closed-form proximity operator formula for an even piecewise quadratic-tail loss
`pieceLoss lam F`. -/
theorem deriv_halfQuadResidual_pieceLoss {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x)
    (hdom : ∀ t : ℝ, 0 < t → t ≤ lam → t ≤ F' t)
    (hnonneg : ∀ t : ℝ, lam ≤ t → 0 ≤ t - F' t) (x : ℝ) :
    deriv (Optimization.halfQuadResidual (pieceLoss lam F)) x =
      max 0 (|x| - F' |x|) * Real.sign x := by
  rcases le_total 0 x with hx | hx
  · exact deriv_halfQuadResidual_pieceLoss_nonneg hlam hFeven hFlam hF'lam hFd hdom hnonneg hx
  · have h1 := deriv_halfQuadResidual_pieceLoss_nonneg hlam hFeven hFlam hF'lam hFd hdom hnonneg
      (neg_nonneg.2 hx)
    rw [deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd (-x),
      pieceDeriv_neg lam hFeven hFd x, abs_neg, Real.sign_neg] at h1
    rw [deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd x]
    linarith

/-- Equivalence between strict concavity of `pieceLoss lam F` on `(lam, ∞)` and strict
antitonicity of `F'` on `(lam, ∞)`. -/
theorem strictConcaveOn_pieceLoss_iff_strictAntiOn {lam : ℝ} {F F' : ℝ → ℝ}
    (hFd : ∀ x, HasDerivAt F (F' x) x) :
    StrictConcaveOn ℝ (Set.Ioi lam) (pieceLoss lam F) ↔ StrictAntiOn F' (Set.Ioi lam) := by
  have hgt : ∀ x : ℝ, lam < x → pieceLoss lam F x = F x := fun x hx ↦
    ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 (hx.trans_le (le_abs_self x)))
  have hcongr : StrictConcaveOn ℝ (Set.Ioi lam) (pieceLoss lam F) ↔
      StrictConcaveOn ℝ (Set.Ioi lam) F :=
    ⟨fun h ↦ h.congr hgt, fun h ↦ h.congr fun x hx ↦ (hgt x hx).symm⟩
  rw [hcongr]
  have hdiff : Differentiable ℝ F := fun x ↦ (hFd x).differentiableAt
  have hderiv : deriv F = F' := funext fun x ↦ (hFd x).deriv
  constructor
  · intro hconc
    have hmono := hconc.neg.strictMonoOn_deriv fun z _ ↦ (hdiff z).neg
    intro x hx y hy hxy
    have h := hmono (by simpa only [interior_Ioi] using hx)
      (by simpa only [interior_Ioi] using hy) hxy
    simp only [deriv.neg, hderiv] at h
    linarith
  · intro hanti
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi lam) hdiff.continuous.continuousOn ?_
    rwa [interior_Ioi, hderiv]

/-- Attainment of the Fenchel–Legendre conjugate supremum defining `Optimization.legendreRegReal`
for `pieceLoss lam F` when `x - F' x` is unbounded above on `[lam, ∞)`. -/
theorem exists_max_conjugate_of_pieceLoss {lam : ℝ} (hlam : 0 < lam) {F F' : ℝ → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hFlam : F lam = lam ^ 2 / 2) (hF'lam : F' lam = lam)
    (hFd : ∀ x, HasDerivAt F (F' x) x) (hF'cont : Continuous F')
    (hconv : ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (pieceLoss lam F)))
    (hbdd : ∀ y : ℝ, BddAbove (Set.range fun x ↦ pieceLoss lam F x - (x - y) ^ 2 / 2))
    (hunb : ∀ y : ℝ, 0 ≤ y → ∃ x : ℝ, lam ≤ x ∧ y ≤ x - F' x) (y : ℝ) :
    ∃ x : ℝ,
      IsMaxOn (fun z ↦ pieceLoss lam F z / lam - (z - y) ^ 2 / (2 * lam)) Set.univ x ∧
      Optimization.legendreRegReal (pieceLoss lam F) lam y =
        pieceLoss lam F x / lam - (x - y) ^ 2 / (2 * lam) := by
  have hd := hasDerivAt_pieceLoss hlam hFeven hFlam hF'lam hFd
  let P : ℝ → ℝ := fun z ↦ z - pieceDeriv lam F' z
  have hPcont : Continuous P := continuous_id.sub
    ((show deriv (pieceLoss lam F) = pieceDeriv lam F' from funext fun z ↦ (hd z).deriv) ▸
      (contDiff_one_pieceLoss hlam hFeven hFlam hF'lam hFd hF'cont).continuous_deriv_one)
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rw [pieceDeriv_apply,
      ite_eq_left_iff.2 fun h ↦ absurd (by simpa using hlam.le : |(0 : ℝ)| ≤ lam) h, sub_self]
  have hPneg : ∀ z : ℝ, P (-z) = -P z := fun z ↦ by
    simp only [P, pieceDeriv_neg lam hFeven hFd z]
    ring
  have hPunb : ∀ u : ℝ, 0 ≤ u → ∃ x : ℝ, 0 ≤ x ∧ u ≤ P x := fun u hu ↦ by
    obtain ⟨b, hlb, hub⟩ := hunb u hu
    refine ⟨b, hlam.le.trans hlb, ?_⟩
    rcases eq_or_lt_of_le hlb with rfl | hlt
    · simp only [P, pieceDeriv_apply, abs_of_pos hlam, le_refl, ↓reduceIte, sub_self]
      linarith [hF'lam]
    · simpa [P, pieceDeriv_apply, ite_eq_right_iff.2
        fun h ↦ absurd h (not_le.2 (hlt.trans_le (le_abs_self b)))] using hub
  have hsurj : ∃ x : ℝ, P x = y := by
    rcases le_total 0 y with hy | hy
    · obtain ⟨b, hb0, hby⟩ := hPunb y hy
      have hivt := intermediate_value_Icc hb0 hPcont.continuousOn (by rw [hP0]; exact ⟨hy, hby⟩)
      exact ⟨hivt.choose, hivt.choose_spec.2⟩
    · obtain ⟨b, hb0, hby⟩ := hPunb (-y) (neg_nonneg.2 hy)
      have hivt := intermediate_value_Icc hb0 hPcont.continuousOn
        (by rw [hP0]; exact ⟨neg_nonneg.2 hy, hby⟩)
      exact ⟨-hivt.choose, by rw [hPneg, hivt.choose_spec.2, neg_neg]⟩
  obtain ⟨x, hx⟩ := hsurj
  have hdx : deriv (Optimization.halfQuadResidual (pieceLoss lam F)) x = y :=
    (deriv_halfQuadResidual_piece hlam hFeven hFlam hF'lam hFd x).trans hx
  have hreg : Optimization.legendreRegReal (pieceLoss lam F) lam y =
      pieceLoss lam F x / lam - (x - y) ^ 2 / (2 * lam) :=
    hdx ▸ Optimization.legendreRegReal_deriv_eq hlam hconv (fun z ↦ (hd z).differentiableAt) x
  refine ⟨x, fun z _ ↦ ?_, hreg⟩
  dsimp only
  rw [← hreg]
  have hdiv : pieceLoss lam F z / lam - (z - y) ^ 2 / (2 * lam) ≤
      ((z - y) ^ 2 / 2 + lam * Optimization.legendreRegReal (pieceLoss lam F) lam y) / lam -
        (z - y) ^ 2 / (2 * lam) :=
    sub_le_sub_right (div_le_div_of_nonneg_right
      (Optimization.le_moreau_obj_legendreRegReal hlam hbdd z y) hlam.le) _
  have halg : ((z - y) ^ 2 / 2 + lam * Optimization.legendreRegReal (pieceLoss lam F) lam y) / lam -
      (z - y) ^ 2 / (2 * lam) = Optimization.legendreRegReal (pieceLoss lam F) lam y := by
    field_simp [hlam.ne']
    ring
  exact hdiv.trans_eq halg

/-- Nonconvexity of `Optimization.legendreRegReal L lam` when `L(x) ≤ x^2 / 2`,
`L(lam) = lam^2 / 2`, and `L` is globally bounded above. -/
theorem not_convexOn_legendreRegReal_of_bounded {L : ℝ → ℝ} {lam M : ℝ} (hlam : 0 < lam)
    (hL0 : ∀ x : ℝ, L x ≤ x ^ 2 / 2) (hLlam : L lam = lam ^ 2 / 2) (hLM : ∀ x : ℝ, L x ≤ M) :
    ¬ ConvexOn ℝ Set.univ (Optimization.legendreRegReal L lam) := by
  intro hcv
  have hcoe : ∀ y : ℝ,
      ((Optimization.legendreRegReal L lam y : ℝ) : EReal) = Optimization.legendreReg L lam y :=
    fun y ↦ Optimization.coe_legendreRegReal_eq_of_le hlam
      fun x ↦ (sub_le_self _ (by positivity)).trans (hLM x)
  have hR_le : ∀ y : ℝ, Optimization.legendreRegReal L lam y ≤ M / lam := fun y ↦ by
    rw [← EReal.coe_le_coe_iff, hcoe y, Optimization.legendreReg_apply]
    exact iSup_le fun x ↦ EReal.coe_le_coe_iff.2
      ((sub_le_sub (div_le_div_of_nonneg_right (hLM x) hlam.le) (by positivity)).trans_eq
        (sub_zero _))
  have hR0 : Optimization.legendreRegReal L lam 0 ≤ 0 := by
    rw [← EReal.coe_le_coe_iff, hcoe 0, Optimization.legendreReg_apply]
    refine iSup_le fun x ↦ EReal.coe_le_coe_iff.2 ?_
    exact (by field_simp [hlam.ne']; ring :
      L x / lam - (x - 0) ^ 2 / (2 * lam) = (L x - x ^ 2 / 2) / lam) ▸
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hL0 x)) hlam.le
  have hRlam : lam / 2 ≤ Optimization.legendreRegReal L lam lam := by
    have hterm := le_iSup
      (fun z : ℝ ↦ ((L z / lam - (z - lam) ^ 2 / (2 * lam) : ℝ) : EReal)) lam
    rw [← Optimization.legendreReg_apply, ← hcoe lam, EReal.coe_le_coe_iff, hLlam] at hterm
    have halg : lam ^ 2 / 2 / lam - (lam - lam) ^ 2 / (2 * lam) = lam / 2 := by
      field_simp [hlam.ne']
      ring
    linarith
  have hMpos : 0 < M := (div_pos_iff_of_pos_right hlam).1
    ((by positivity : 0 < lam / 2).trans_le (hRlam.trans (hR_le lam)))
  let t : ℝ := max 2 (4 * M / lam ^ 2)
  have ht2 : 2 ≤ t := le_max_left 2 _
  have htpos : 0 < t := by linarith
  have ha0 : 0 ≤ 1 - 1 / t := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) htpos.le)
  have hb0 : 0 ≤ 1 / t := by positivity
  have hconv_pt := hcv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * lam)) ha0 hb0 (by ring)
  have hpt : (1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * lam) = lam := by
    simp only [smul_eq_mul]
    field_simp [htpos.ne']
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv_pt
  have hupper : M / (t * lam) ≤ lam / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right (le_max_right 2 (4 * M / lam ^ 2)) (sq_nonneg lam)
    have halg : 4 * M / lam ^ 2 * lam ^ 2 = 4 * M := by field_simp [hlam.ne']
    nlinarith
  linarith [mul_nonpos_of_nonneg_of_nonpos ha0 hR0,
    (mul_le_mul_of_nonneg_left (hR_le (t * lam)) hb0).trans_eq
      (by ring : 1 / t * (M / lam) = M / (t * lam))]

/-- Moreau–Fenchel envelope representation and unique proximity operator characterization for any
smooth loss `L` with convex half-quadratic residual and bounded conjugate objectives. -/
theorem moreau_duality_of_loss {L P : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ L)
    (hconv : ConvexOn ℝ Set.univ (Optimization.halfQuadResidual L))
    (hbdd : ∀ y : ℝ, BddAbove (Set.range fun x ↦ L x - (x - y) ^ 2 / 2))
    (hderiv : ∀ x : ℝ, deriv (Optimization.halfQuadResidual L) x = P x) (x y : ℝ) :
    L x = moreauEnvReal (Optimization.legendreRegReal L lam) lam x ∧
      (IsProxMinimizerReal (Optimization.legendreRegReal L lam) lam x y ↔ y = P x) := by
  refine ⟨(Optimization.moreau_env_legendreRegReal_eq hlam hconv hdiff hbdd x).symm, ?_⟩
  change IsMinOn (fun y' : ℝ ↦ (x - y') ^ 2 / 2 +
      lam * Optimization.legendreRegReal L lam y') Set.univ y ↔ y = P x
  rw [Optimization.isMinOn_moreau_obj_legendreRegReal_iff hlam hconv hdiff hbdd x y, hderiv x]

/-- Operator-level sparsity-inducing criterion for the proximity operator `P` of a loss `L` agreeing
with `x ^ 2 / 2` on `|x| ≤ lam`. -/
theorem isSparsityInducing_of_loss {L P : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ L) (hquad : ∀ x, |x| ≤ lam → L x = x ^ 2 / 2)
    (hderiv : ∀ x : ℝ, deriv (Optimization.halfQuadResidual L) x = P x) :
    IsSparsityInducing P :=
  ⟨lam, hlam, fun x hx ↦ (hderiv x) ▸
    Optimization.deriv_halfQuadResidual_eq_zero_of_eq_half_sq hlam hquad hdiff hx⟩

/-- Regularizer-level sparsity-inducing criterion (`IsSparsityInducingReg`) for the extended-real
Legendre–Fenchel regularizer generated by a smooth loss `L` with convex half-quadratic residual
that matches `x ^ 2 / 2` on `|x| ≤ lam`. -/
theorem isSparsityInducingReg_of_loss {L : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ L)
    (hconv : ConvexOn ℝ Set.univ (Optimization.halfQuadResidual L))
    (hquad : ∀ x, |x| ≤ lam → L x = x ^ 2 / 2) :
    IsSparsityInducingReg (Optimization.legendreReg L lam) lam := by
  refine ⟨lam, hlam, fun x hx ↦ ?_⟩
  rw [isProxMinimizer_def]
  exact (Optimization.isMinOn_moreau_obj_legendreReg_iff hlam hconv hdiff x 0).mpr
    (Optimization.deriv_halfQuadResidual_eq_zero_of_eq_half_sq hlam hquad hdiff hx).symm

/-- Strict bias reduction (`|x - P x| < lam` for all `|x| > lam`) when `L = phiLoss h lam a b` is
$C^1$, nondecreasing on `(lam, ∞)`, and strictly concave on `(lam, ∞)`. -/
theorem less_bias_of_loss {L P h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hLoss : L = phiLoss h lam a b) (hC1 : ContDiff ℝ 1 L)
    (hmono : MonotoneOn L (Set.Ioi lam)) (hconc : StrictConcaveOn ℝ (Set.Ioi lam) L)
    (hderiv : ∀ x : ℝ, deriv (Optimization.halfQuadResidual L) x = P x) :
    ∀ x : ℝ, lam < |x| → |x - P x| < lam := by
  intro x hx
  rw [hLoss] at hC1 hmono hconc
  have hbias := (proposition1_iii_less_bias hlam hC1 hmono hconc).2 x hx
  have hgen : deriv (phiGen h lam a b) x = P x := by
    change deriv (Optimization.halfQuadResidual (phiLoss h lam a b)) x = P x
    rw [← hLoss, hderiv x]
  rwa [hgen] at hbias

end Papers.arxiv_2310_04954
