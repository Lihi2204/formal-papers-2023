module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12912.ConvexRates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Diminishing Step Sizes and Zero-Index Bound

This module formalizes concrete two-dimensional witnesses refuting two unguarded intermediate/edge
claims in Subsection 4.2 of P. B. Assunção, O. P. Ferreira, and L. F. Prudente,
*A generalized conditional gradient method for multiobjective composite optimization problems*
(`arXiv:2302.12912v1`):

- `diminishing_limit_le_counterexample`: exhibits a concrete `(H, G)` on `ℝ²` with `m = 2`
  satisfying `(A1)`–`(A6)` together with an infinite diminishing run `x^k → x^*` (`F(x^k) → F(x^*)`)
  such that `f_0(x^1) < f_0(x^*)`, refuting the intermediate step `F(x^*) ⪯ F(x^k)` in the source
  proof of **Theorem 17**.
- `remark_three_zero_counterexample`: exhibits on the same `(H, G, x, x^*)` that at `k = 0`,
  `min_j (f_j(x^0) - f_j(x^*)) = 19/90 > 0` while the right-hand side `2 L Ω^2 / k` in **Remark
  3** is undefined (totalized to `0` in Lean), confirming that `1 ≤ k` is
  necessary.

## Main declarations

- `Papers.arxiv_2302_12912.diminishing_limit_le_counterexample`.
- `Papers.arxiv_2302_12912.remark_three_zero_counterexample`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Subsection 4.2`, lines 760–802):

- Proof of `\label{teorema taxa3}` (line 785): `diminishing_limit_le_counterexample`.
- `Remark 3` (`\label{taxa-- min.}`, line 799): `remark_three_zero_counterexample`.

## Formalization Notes

- In the proof of `\label{teorema taxa3}`, `lim_{k → ∞} F(x^k) = F(x^*)` does not imply
  `F(x^*) ⪯ F(x^k)` under diminishing step sizes (`diminishing_limit_le_counterexample`).
- In `Remark 3`, the bound fails at `k = 0`
  (`remark_three_zero_counterexample`) and requires `1 ≤ k`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

section Counterexample

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private def e2 (a b : ℝ) : E2 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b
@[simp] private lemma e2_zero (a b : ℝ) : e2 a b 0 = a := rfl
@[simp] private lemma e2_one (a b : ℝ) : e2 a b 1 = b := rfl
private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private def ceBox : Set E2 := {x | ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1}
private def ceG : E2 → Fin 2 → EReal := fun x _ ↦
  if -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 then 0 else ⊤
private def ceShift (j : Fin 2) : ℝ := if j = 0 then 1 / 2 else -1 / 2
private def ceH : E2 → Fin 2 → ℝ := fun x j ↦
  (1 / 2 : ℝ) * (x 0 + ceShift j) ^ 2 + (1 / 10 : ℝ) * x 1 ^ 2
private def ceGrad (x : E2) (j : Fin 2) : E2 := e2 (x 0 + ceShift j) ((1 / 5 : ℝ) * x 1)

private lemma mem_ceBox_iff {x : E2} : x ∈ ceBox ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 :=
  ⟨fun hx ↦ ⟨(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2⟩,
   fun ⟨h0l, h0u, h1l, h1u⟩ i ↦ by fin_cases i <;> exact ⟨‹_›, ‹_›⟩⟩

private lemma ceG_eq_zero {x : E2} (hx : x ∈ ceBox) (j : Fin 2) : ceG x j = 0 := by
  rw [ceG, ite_eq_left (mem_ceBox_iff.1 hx)]

private lemma ceG_eq_top {x : E2} (hx : x ∉ ceBox) (j : Fin 2) : ceG x j = ⊤ := by
  rw [ceG, ite_eq_right (fun h ↦ hx (mem_ceBox_iff.2 h))]

private lemma ceG_toReal (x : E2) (j : Fin 2) : (ceG x j).toReal = 0 := by
  dsimp only [ceG]; split_ifs <;> simp

private lemma vecEffDom_ceG : vecEffDom ceG = ceBox := by
  ext x; rw [mem_vecEffDom_iff]
  refine ⟨fun hx ↦ ?_, fun hx j ↦ by rw [ceG_eq_zero hx j]; exact EReal.coe_ne_top 0⟩
  by_contra hnot; exact absurd rfl (ceG_eq_top hnot 0 ▸ hx 0)

private lemma ceBox_convex : Convex ℝ ceBox := fun x hx y hy a b ha hb hab i ↦ by
  simp only [mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

private lemma ceBox_compact : IsCompact ceBox := by
  have hclosed : IsClosed ceBox := by
    have heq : ceBox = ((fun x : E2 ↦ x 0) ⁻¹' Icc (-1 : ℝ) 1) ∩
        ((fun x : E2 ↦ x 1) ⁻¹' Icc (-1 : ℝ) 1) := by
      ext x; simp [mem_ceBox_iff, mem_Icc, and_assoc]
    rw [heq]; exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hbounded : Bornology.IsBounded ceBox := by
    rw [isBounded_iff_subset_closedBall 0]; refine ⟨2, fun x hx ↦ ?_⟩; rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (x 0) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact hx 0
      have h1 : (x 1) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact hx 1
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg x]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

private lemma ce_hDom : HasConvexCompactDom ceG :=
  ⟨⟨e2 0 0, vecEffDom_ceG.symm ▸ mem_ceBox_iff.2 (by norm_num)⟩,
   vecEffDom_ceG.symm ▸ ceBox_convex, vecEffDom_ceG.symm ▸ ceBox_compact⟩

private lemma ce_hG : HasProperConvexLscPart ceG := by
  refine ⟨fun j ↦ ?_⟩; rw [isProperConvexLsc_iff, TauCeti.isProper_iff]
  refine ⟨⟨fun x ↦ ?_, ⟨e2 0 0, ?_⟩⟩, ?_, ?_⟩
  · dsimp only [ceG]; split_ifs <;> simp
  · rw [ceG_eq_zero (mem_ceBox_iff.2 (by norm_num [e2])) j]; exact EReal.coe_ne_top 0
  · have hepi : {p : E2 × ℝ | ceG p.1 j ≤ p.2} = ceBox ×ˢ Ici 0 := by
      ext ⟨x, r⟩; simp only [mem_ofPred_eq, mem_prod, mem_Ici]
      by_cases hx : x ∈ ceBox <;> [simp [ceG_eq_zero hx j, hx]; simp [ceG_eq_top hx j, hx]]
    rw [hepi]; exact ceBox_convex.prod (convex_Ici 0)
  · rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    by_cases hy0 : y < 0
    · have heq : (fun x ↦ ceG x j) ⁻¹' Ioi y = univ := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, ceG]
        split_ifs <;> [exact hy0; exact lt_top_of_lt hy0]
      rw [heq]; exact isOpen_univ
    · by_cases hytop : y = ⊤
      · have heq : (fun x ↦ ceG x j) ⁻¹' Ioi y = ∅ := by ext x; simp [hytop]
        rw [heq]; exact isOpen_empty
      · have h0y : (0 : EReal) ≤ y := not_lt.1 hy0
        have heq : (fun x ↦ ceG x j) ⁻¹' Ioi y = ceBoxᶜ := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_compl_iff]
          by_cases hx : x ∈ ceBox
          · simp [ceG_eq_zero hx j, hx, not_lt.2 h0y]
          · simp [ceG_eq_top hx j, hx, lt_top_iff_ne_top.2 hytop]
        rw [heq]; exact ceBox_compact.isClosed.isOpen_compl

private def ce_hGLip : HasLipschitzPart ceG :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun j x _ y _ ↦ by
    simp only [ceG_toReal, sub_self, abs_zero]; positivity [dist_nonneg (x := x) (y := y)]⟩

private lemma ce_hasFDerivAt (j : Fin 2) (x : E2) :
    HasFDerivAt (fun y ↦ ceH y j) (innerSL ℝ (ceGrad x j)) x := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsq0 : HasFDerivAt (fun y : E2 ↦ (y 0 + ceShift j) ^ 2)
      ((2 * (x 0 + ceShift j) : ℝ) • p0) x := by
    refine (((p0.hasFDerivAt (x := x)).add_const (ceShift j)).pow 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, p0]
    change (2 * (x 0 + ceShift j)) * v 0 = (2 * (x 0 + ceShift j)) * v 0
    rfl
  have hsq1 : HasFDerivAt (fun y : E2 ↦ y 1 ^ 2) ((2 * x 1 : ℝ) • p1) x := by
    refine ((p1.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [pow_one, smul_eq_mul, p1]
  refine ((hsq0.const_mul (1 / 2 : ℝ)).add (hsq1.const_mul (1 / 10 : ℝ))).congr_fderiv ?_
  ext v; change (1 / 2 : ℝ) * ((2 * (x 0 + ceShift j)) * v 0) + (1 / 10 : ℝ) * ((2 * x 1) * v 1) =
    ⟪ceGrad x j, v⟫
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ceGrad, RCLike.inner_apply, conj_trivial, e2_zero, e2_one]; ring

private lemma ce_gradient_eq (j : Fin 2) (x : E2) :
    gradient (fun y ↦ ceH y j) x = ceGrad x j := HasGradientAt.gradient (ce_hasFDerivAt j x)

private lemma ce_hH : HasDiffSmoothPart ceH := by
  refine ⟨fun j ↦ ?_⟩
  have h0 : ContDiff ℝ 1 (fun y : E2 ↦ (y : E2) 0) := by
    change ContDiff ℝ 1 ⇑(EuclideanSpace.proj (𝕜 := ℝ) 0); exact ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ 1 (fun y : E2 ↦ (y : E2) 1) := by
    change ContDiff ℝ 1 ⇑(EuclideanSpace.proj (𝕜 := ℝ) 1); exact ContinuousLinearMap.contDiff _
  change ContDiff ℝ 1 (fun y : E2 ↦ (1 / 2 : ℝ) * (y 0 + ceShift j) ^ 2 + (1 / 10 : ℝ) * y 1 ^ 2)
  exact ((contDiff_const.mul ((h0.add contDiff_const).pow 2)).add (contDiff_const.mul (h1.pow 2)))

private def ce_hLip : HasLipschitzGradPart ceH := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun j ↦ ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · simp only [ce_gradient_eq]; exact ce_hasFDerivAt j x
  · simp only [ce_gradient_eq, one_mul]
    have hsq : ‖ceGrad x j - ceGrad y j‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, ceGrad, Real.norm_eq_abs, sq_abs, e2_zero, e2_one]; nlinarith
    nlinarith [norm_nonneg (ceGrad x j - ceGrad y j), norm_nonneg (x - y)]

private lemma ce_hHconv : HasConvexSmoothPart ceH := by
  refine ⟨fun j ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  simp only [ceH, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid0 : (a + b) * (a * (x 0 + ceShift j) ^ 2 + b * (y 0 + ceShift j) ^ 2) -
      (a * x 0 + b * y 0 + (a + b) * ceShift j) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by ring
  have hid1 : (a + b) * (a * x 1 ^ 2 + b * y 1 ^ 2) - (a * x 1 + b * y 1) ^ 2 =
      a * b * (x 1 - y 1) ^ 2 := by ring
  rw [hab, one_mul] at hid0 hid1
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private lemma fin2_sup'_univ (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun j _ ↦ by
      fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _])
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

private lemma ce_gapSubObj_eq (x u : E2) :
    gapSubObj ceH ceG x u =
      x 0 * (u 0 - x 0) + (1 / 2 : ℝ) * |u 0 - x 0| + (1 / 5 : ℝ) * x 1 * (u 1 - x 1) := by
  have hinner : ∀ j : Fin 2, ⟪gradient (fun y ↦ ceH y j) x, u - x⟫ =
      (x 0 + ceShift j) * (u 0 - x 0) + (1 / 5 : ℝ) * x 1 * (u 1 - x 1) := fun j ↦ by
    rw [ce_gradient_eq j x, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [ceGrad, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, e2_zero, e2_one]; ring
  rw [gapSubObj_def]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
        (ceG u j).toReal - (ceG x j).toReal + ⟪gradient (fun y ↦ ceH y j) x, u - x⟫) =
      max (⟪gradient (fun y ↦ ceH y 0) x, u - x⟫) (⟪gradient (fun y ↦ ceH y 1) x, u - x⟫) := by
    simp only [ceG_toReal, sub_zero, zero_add]; exact fin2_sup'_univ _
  rw [hsup, hinner 0, hinner 1, show ceShift 0 = 1 / 2 by simp [ceShift],
    show ceShift 1 = -(1 / 2 : ℝ) by norm_num [ceShift]]
  rcases le_total 0 (u 0 - x 0) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by nlinarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (by nlinarith)]; ring

private lemma ce_gapMinimizer_of_strict {x p : E2} (hp : p ∈ ceBox)
    (hstrict : ∀ u ∈ ceBox, u ≠ p → gapSubObj ceH ceG x p < gapSubObj ceH ceG x u) :
    gapMinimizer ceH ce_hG ce_hDom x = p ∧ gapFun ceH ceG x = gapSubObj ceH ceG x p := by
  have hmin := isMinOn_gapMinimizer (H := ceH) ce_hG ce_hDom x
  have hm_mem : gapMinimizer ceH ce_hG ce_hDom x ∈ ceBox :=
    vecEffDom_ceG ▸ gapMinimizer_mem (H := ceH) ce_hG ce_hDom x
  have hp_eq : gapMinimizer ceH ce_hG ce_hDom x = p := by
    by_contra hne; exact not_le_of_gt (hstrict _ hm_mem hne) (hmin (vecEffDom_ceG.symm ▸ hp))
  exact ⟨hp_eq, by rw [gapFun_eq_gapSubObj_gapMinimizer ce_hG ce_hDom x, hp_eq]⟩

private lemma ce_step_zero :
    gapMinimizer ceH ce_hG ce_hDom (e2 1 1) = e2 (-1) (-1) ∧
      gapFun ceH ceG (e2 1 1) = -(7 / 5 : ℝ) := by
  have hval : gapSubObj ceH ceG (e2 1 1) (e2 (-1) (-1)) = -(7 / 5 : ℝ) := by
    rw [ce_gapSubObj_eq]; norm_num
  suffices h : gapMinimizer ceH ce_hG ce_hDom (e2 1 1) = e2 (-1) (-1) ∧
      gapFun ceH ceG (e2 1 1) = gapSubObj ceH ceG (e2 1 1) (e2 (-1) (-1)) from ⟨h.1, h.2.trans hval⟩
  refine ce_gapMinimizer_of_strict (mem_ceBox_iff.2 (by norm_num)) fun u hu hne ↦ ?_
  rw [mem_ceBox_iff] at hu; rw [hval, ce_gapSubObj_eq]; simp only [e2_zero, e2_one]
  rw [abs_of_nonpos (by linarith [hu.2.1])]
  have hnot : ¬ (u 0 = -1 ∧ u 1 = -1) := fun ⟨h0, h1⟩ ↦ hne (e2_ext h0 h1)
  rcases lt_or_eq_of_le hu.1 with h0 | h0
  · linarith [hu.2.2.1]
  · linarith [lt_of_le_of_ne hu.2.2.1 (fun h ↦ hnot ⟨h0.symm, h.symm⟩)]

private lemma ce_step_one :
    gapMinimizer ceH ce_hG ce_hDom (e2 (-1) (-1)) = e2 1 1 ∧
      gapFun ceH ceG (e2 (-1) (-1)) = -(7 / 5 : ℝ) := by
  have hval : gapSubObj ceH ceG (e2 (-1) (-1)) (e2 1 1) = -(7 / 5 : ℝ) := by
    rw [ce_gapSubObj_eq]; norm_num
  suffices h : gapMinimizer ceH ce_hG ce_hDom (e2 (-1) (-1)) = e2 1 1 ∧
      gapFun ceH ceG (e2 (-1) (-1)) = gapSubObj ceH ceG (e2 (-1) (-1)) (e2 1 1) from
    ⟨h.1, h.2.trans hval⟩
  refine ce_gapMinimizer_of_strict (mem_ceBox_iff.2 (by norm_num)) fun u hu hne ↦ ?_
  rw [mem_ceBox_iff] at hu; rw [hval, ce_gapSubObj_eq]; simp only [e2_zero, e2_one]
  rw [abs_of_nonneg (by linarith [hu.1])]
  have hnot : ¬ (u 0 = 1 ∧ u 1 = 1) := fun ⟨h0, h1⟩ ↦ hne (e2_ext h0 h1)
  rcases lt_or_eq_of_le hu.2.1 with h0 | h0
  · linarith [hu.2.2.2]
  · linarith [lt_of_le_of_ne hu.2.2.2 (fun h ↦ hnot ⟨h0, h⟩)]

private lemma ce_step_tail {y : ℝ} (hy_ne : y ≠ 0) :
    let p1 : ℝ := if 0 < y then -1 else 1
    gapMinimizer ceH ce_hG ce_hDom (e2 (1 / 3) y) = e2 (1 / 3) p1 ∧
      gapFun ceH ceG (e2 (1 / 3) y) = (1 / 5 : ℝ) * y * (p1 - y) ∧
      gapFun ceH ceG (e2 (1 / 3) y) < 0 := by
  intro p1
  have hp : e2 (1 / 3) p1 ∈ ceBox :=
    mem_ceBox_iff.2 ⟨by norm_num, by norm_num, by dsimp only [p1]; split_ifs <;> norm_num⟩
  have hval : gapSubObj ceH ceG (e2 (1 / 3) y) (e2 (1 / 3) p1) = (1 / 5 : ℝ) * y * (p1 - y) := by
    rw [ce_gapSubObj_eq]; simp only [e2_zero, e2_one, sub_self, abs_zero]; ring
  have hstrict : ∀ u ∈ ceBox, u ≠ e2 (1 / 3) p1 →
      gapSubObj ceH ceG (e2 (1 / 3) y) (e2 (1 / 3) p1) < gapSubObj ceH ceG (e2 (1 / 3) y) u := by
    intro u hu hne; rw [mem_ceBox_iff] at hu; rw [hval, ce_gapSubObj_eq, e2_zero, e2_one]
    have hx0_nn : (1 / 6 : ℝ) * |u 0 - 1 / 3| ≤
        (1 / 3 : ℝ) * (u 0 - 1 / 3) + (1 / 2 : ℝ) * |u 0 - 1 / 3| := by
      rcases le_total 0 (u 0 - 1 / 3) with h | h <;>
        [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;> linarith
    have hy_nonneg : 0 ≤ (1 / 5 : ℝ) * y * (u 1 - p1) := by
      dsimp only [p1]; split_ifs with hypos
      · exact mul_nonneg (by positivity) (by linarith [hu.2.2.1])
      · have hyneg : y < 0 := lt_of_le_of_ne (not_lt.1 hypos) hy_ne; nlinarith [hu.2.2.2]
    by_cases h0 : u 0 = 1 / 3
    · have h1 : u 1 ≠ p1 := fun h ↦ hne (e2_ext h0 h)
      have hy_pos : 0 < (1 / 5 : ℝ) * y * (u 1 - p1) := by
        dsimp only [p1] at h1 ⊢
        rcases lt_or_gt_of_ne hy_ne with hyneg | hypos
        · rw [ite_eq_right (not_lt.2 hyneg.le)] at h1 ⊢
          nlinarith [lt_of_le_of_ne hu.2.2.2 h1]
        · rw [ite_eq_left hypos] at h1 ⊢
          exact mul_pos (by positivity) (by linarith [lt_of_le_of_ne hu.2.2.1 h1.symm])
      rw [h0, sub_self, abs_zero] at *; linarith
    · linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 6) (abs_pos.2 (sub_ne_zero.2 h0))]
  obtain ⟨hm, hf⟩ := ce_gapMinimizer_of_strict hp hstrict
  refine ⟨hm, hf.trans hval, ?_⟩
  rw [hf, hval]; dsimp only [p1]; split_ifs with hypos
  · nlinarith
  · have hyneg : y < 0 := lt_of_le_of_ne (not_lt.1 hypos) hy_ne; nlinarith

private def ceX : ℕ → E2
  | 0 => e2 1 1
  | 1 => e2 (-1) (-1)
  | k + 2 =>
    let q : ℕ := (k + 2) / 2
    let s : ℝ := if (k + 2) % 2 = 0 then 1 else -1
    e2 (1 / 3) (s / ((2 * (q : ℝ)) + 1))

private lemma ceX_even {q : ℕ} (hq : 1 ≤ q) :
    ceX (2 * q) = e2 (1 / 3) (1 / (2 * (q : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, ceX]
  simp [show (2 * m + 2) % 2 = 0 by omega, show (2 * m + 2) / 2 = m + 1 by omega]

private lemma ceX_odd {q : ℕ} (hq : 1 ≤ q) :
    ceX (2 * q + 1) = e2 (1 / 3) (-1 / (2 * (q : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, ceX]
  simp [show (2 * m + 1 + 2) % 2 = 1 by omega, show (2 * m + 1 + 2) / 2 = m + 1 by omega]

private lemma ceX_mem_box (k : ℕ) : ceX k ∈ ceBox := by
  rcases k with _ | _ | k
  · exact mem_ceBox_iff.2 (by norm_num [ceX])
  · exact mem_ceBox_iff.2 (by norm_num [ceX])
  · rw [ceX, mem_ceBox_iff, e2_zero, e2_one]
    have hden : (1 : ℝ) ≤ 2 * (((k + 2) / 2 : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) ((k + 2) / 2)]
    split_ifs
    · exact ⟨by norm_num, by norm_num, by linarith [show (0 : ℝ) ≤ 1 /
        (2 * (((k + 2) / 2 : ℕ) : ℝ) + 1) by positivity], (div_le_one (by positivity)).2 hden⟩
    · refine ⟨by norm_num, by norm_num, by rw [le_div_iff₀ (by positivity)]; linarith,
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans zero_le_one⟩

private lemma ceX_gapFun_lt_zero (k : ℕ) : gapFun ceH ceG (ceX k) < 0 := by
  rcases k with _ | _ | k
  · simp [ceX, ce_step_zero.2]
  · simp [ceX, ce_step_one.2]
  · simp only [ceX]
    exact (ce_step_tail (div_ne_zero (by split_ifs <;> norm_num)
      (show (0 : ℝ) < 2 * (((k + 2) / 2 : ℕ) : ℝ) + 1 by positivity).ne')).2.2

private lemma ceX_isDiminishingRun : IsDiminishingRun ceH ceG ce_hG ce_hDom ceX := by
  refine ⟨vecEffDom_ceG.symm ▸ ceX_mem_box 0, fun k ↦ ?_⟩
  rw [ite_eq_right (ceX_gapFun_lt_zero k).ne]
  rcases k with _ | _ | k
  · simp only [ceX, diminishingStep_zero, one_smul, gapDir_def, ce_step_zero.1]
    exact e2_ext (by norm_num) (by norm_num)
  · simp only [ceX, diminishingStep_def, gapDir_def, ce_step_one.1]
    exact e2_ext (by norm_num) (by norm_num)
  · set n := k + 2; set q := n / 2; have hq : 1 ≤ q := by dsimp only [q, n]; omega
    have hden_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
    change ceX (n + 1) = ceX n + diminishingStep n • gapDir ceH ce_hG ce_hDom (ceX n)
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hqr : q = r := by dsimp only [q]; omega
      subst hqr
      rw [show n + 1 = 2 * q + 1 by omega, show n = 2 * q by omega, ceX_even hq, ceX_odd hq]
      obtain ⟨hm, _, _⟩ := ce_step_tail (show (1 : ℝ) / (2 * (q : ℝ) + 1) ≠ 0 by positivity)
      rw [diminishingStep_def, gapDir_def, hm, ite_eq_left (by positivity : (0 : ℝ) < 1 / _)]
      apply e2_ext
      · simp
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e2_one]
        push_cast; field_simp [hden_pos.ne']; ring
    · have hqr : q = r := by dsimp only [q]; omega
      subst hqr; rw [show n + 1 = 2 * (q + 1) by omega, show n = 2 * q + 1 by omega,
        ceX_odd hq, ceX_even (by omega)]
      obtain ⟨hm, _, _⟩ := ce_step_tail (div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) hden_pos.ne')
      have hneg_not : ¬ (0 : ℝ) < -1 / (2 * (q : ℝ) + 1) := by
        rw [not_lt]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le
      rw [diminishingStep_def, gapDir_def, hm, ite_eq_right hneg_not]
      apply e2_ext
      · simp
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e2_one]
        push_cast
        have hden2 : (0 : ℝ) < 2 * ((q : ℝ) + 1) + 1 := by positivity
        field_simp [hden_pos.ne', hden2.ne']; ring

private lemma ceX_tendsto : Tendsto ceX atTop (𝓝 (e2 (1 / 3) 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 2, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right N 2).trans hk; have hkN : N ≤ k := (le_max_left N 2).trans hk
  rcases Nat.exists_eq_add_of_le' hk2 with ⟨m, rfl⟩
  have hm_eq : ceX (m + 2) = e2 (1 / 3) ((if (m + 2) % 2 = 0 then (1 : ℝ) else -1) /
      (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1)) := rfl
  rw [dist_eq_norm, hm_eq]
  have hnorm_eq : ‖e2 (1 / 3) ((if (m + 2) % 2 = 0 then (1 : ℝ) else -1) /
      (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1)) - e2 (1 / 3) 0‖ =
      1 / (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1) := by
    have hsq : ‖e2 (1 / 3) ((if (m + 2) % 2 = 0 then (1 : ℝ) else -1) /
        (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1)) - e2 (1 / 3) 0‖ ^ 2 =
        (1 / (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, e2_zero, e2_one, sub_self, sub_zero, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    nlinarith [show 0 ≤ 1 / (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1) by positivity,
      norm_nonneg (e2 (1 / 3) ((if (m + 2) % 2 = 0 then (1 : ℝ) else -1) /
        (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1)) - e2 (1 / 3) 0)]
  rw [hnorm_eq]
  have hden_ge : (m + 2 : ℝ) ≤ 2 * (((m + 2) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show m + 2 ≤ 2 * ((m + 2) / 2) + 1 by omega)
  have hN_lt : (1 / ε : ℝ) < (m + 2 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hkN)
  have hden_pos : (0 : ℝ) < 2 * (((m + 2) / 2 : ℕ) : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hden_pos]
  calc (1 : ℝ) < ε * (m + 2 : ℝ) := by simpa [mul_comm] using (div_lt_iff₀ hε).1 hN_lt
    _ ≤ ε * (2 * (((m + 2) / 2 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left hden_ge hε.le

private lemma ceX_ereal_tendsto :
    Tendsto (fun k ↦ erealCompositeObjVec ceH ceG (ceX k)) atTop
      (𝓝 (erealCompositeObjVec ceH ceG (e2 (1 / 3) 0))) := by
  have hxStar_dom : e2 (1 / 3) 0 ∈ vecEffDom ceG :=
    vecEffDom_ceG.symm ▸ mem_ceBox_iff.2 (by norm_num [e2])
  rw [tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec ce_hG.ne_bot
    ceX_isDiminishingRun.mem_vecEffDom hxStar_dom, tendsto_pi_nhds]
  intro j
  have heq : (fun k ↦ compositeObjVec ceH ceG (ceX k) j) = fun k ↦ ceH (ceX k) j := by
    ext k; simp only [compositeObjVec_apply, ceG_toReal, add_zero]
  have hstar : compositeObjVec ceH ceG (e2 (1 / 3) 0) j = ceH (e2 (1 / 3) 0) j := by
    simp only [compositeObjVec_apply, ceG_toReal, add_zero]
  rw [heq, hstar]
  exact ((ce_hH.continuous j).tendsto _).comp ceX_tendsto

/-- **Counterexample to the intermediate claim `F(x^*) ⪯ F(x^k)` in the convex rate proof under
diminishing step sizes**: there exist `(H, G)` on `ℝ²` satisfying all assumptions `(A1)`–`(A6)`, a
diminishing run `x` with `θ(x^k) < 0` for all `k`, and a limit `x^* ∈ dom(G)` with
`x^k → x^*` and `F(x^k) → F(x^*)`, such that `f_0(x^1) < f_0(x^*)` (so neither
`F(x^*) ⪯ F(x^1)` nor `0 ≤ min_j (f_j(x^1) - f_j(x^*))` holds). -/
theorem diminishing_limit_le_counterexample :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → Fin 2 → EReal)
      (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      HasDiffSmoothPart H ∧ Nonempty (HasLipschitzPart G) ∧ Nonempty (HasLipschitzGradPart H) ∧
      HasConvexSmoothPart H ∧ xStar ∈ vecEffDom G ∧
      IsDiminishingRun H G hG hDom x ∧ (∀ k : ℕ, gapFun H G (x k) < 0) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop (𝓝 (erealCompositeObjVec H G xStar)) ∧
      ¬ erealOrthantLe (erealCompositeObjVec H G xStar) (erealCompositeObjVec H G (x 1)) ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G (x 1) j - compositeObjVec H G xStar j) < 0 := by
  have hxStar_dom : e2 (1 / 3) 0 ∈ vecEffDom ceG :=
    vecEffDom_ceG.symm ▸ mem_ceBox_iff.2 (by norm_num [e2])
  refine ⟨ceH, ceG, ce_hG, ce_hDom, ceX, e2 (1 / 3) 0, ce_hH, ⟨ce_hGLip⟩, ⟨ce_hLip⟩,
    ce_hHconv, hxStar_dom, ceX_isDiminishingRun, ceX_gapFun_lt_zero, ceX_tendsto,
    ceX_ereal_tendsto, ?_, ?_⟩
  · intro hle; have h0 := hle 0
    rw [erealCompositeObjVec_eq_coe (H := ceH) ce_hG.ne_bot hxStar_dom 0,
      erealCompositeObjVec_eq_coe (H := ceH) ce_hG.ne_bot (ceX_isDiminishingRun.mem_vecEffDom 1) 0,
      EReal.coe_le_coe_iff] at h0
    simp only [compositeObjVec_apply, ceG_toReal, add_zero, ceX, ceH, ceShift, e2_zero, e2_one]
      at h0
    norm_num at h0
  · refine (Finset.inf'_lt_iff Finset.univ_nonempty).2 ⟨0, Finset.mem_univ 0, ?_⟩
    simp only [compositeObjVec_apply, ceG_toReal, add_zero, ceX, ceH, ceShift, e2_zero, e2_one]
    norm_num

/-- **Counterexample to the `k = 0` case of Remark 3**: on the same
problem `(ceH, ceG)` and diminishing run `ceX → e2 (1/3) 0` satisfying `(A1)`–`(A6)` and
`DiamBound ceG 4`, at `k = 0` we have `min_j (f_j(x^0) - f_j(x^*)) = 19/90 > 0`, whereas the
source right-hand side `2 L Ω^2 / (0 : ℕ)` is undefined (and totalized to `0` in Lean). -/
theorem remark_three_zero_counterexample :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → Fin 2 → EReal)
      (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
      (hLip : HasLipschitzGradPart H) (Ω : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      HasDiffSmoothPart H ∧ Nonempty (HasLipschitzPart G) ∧ HasConvexSmoothPart H ∧
      DiamBound G Ω ∧ xStar ∈ vecEffDom G ∧
      IsDiminishingRun H G hG hDom x ∧
      Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop (𝓝 (erealCompositeObjVec H G xStar)) ∧
      2 * maxLipGrad hLip * Ω ^ 2 / ((0 : ℕ) : ℝ) <
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ compositeObjVec H G (x 0) j - compositeObjVec H G xStar j) := by
  have hxStar_dom : e2 (1 / 3) 0 ∈ vecEffDom ceG :=
    vecEffDom_ceG.symm ▸ mem_ceBox_iff.2 (by norm_num [e2])
  have hΩ : DiamBound ceG 4 := by
    refine ⟨by norm_num, ?_⟩
    rw [vecEffDom_ceG]
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    have hnorm_le : ∀ z ∈ ceBox, ‖z‖ ≤ 2 := fun z hz ↦ by
      have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (z 0) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact hz 0
        have h1 : (z 1) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact hz 1
        simp only [Real.norm_eq_abs, sq_abs]; linarith
      nlinarith [norm_nonneg z]
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 + 2 := add_le_add (hnorm_le x hx) (hnorm_le y hy)
      _ = 4 := by norm_num
  refine ⟨ceH, ceG, ce_hG, ce_hDom, ce_hLip, 4, ceX, e2 (1 / 3) 0,
    ce_hH, ⟨ce_hGLip⟩, ce_hHconv, hΩ, hxStar_dom, ceX_isDiminishingRun, ceX_ereal_tendsto, ?_⟩
  rw [Nat.cast_zero, div_zero]
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ ?_
  fin_cases j <;>
    simp only [compositeObjVec_apply, ceG_toReal, add_zero, ceX, ceH, ceShift, e2_zero, e2_one] <;>
    norm_num

end Counterexample

end Papers.arxiv_2302_12912
