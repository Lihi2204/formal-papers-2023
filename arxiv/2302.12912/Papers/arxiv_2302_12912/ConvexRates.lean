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

public import Papers.arxiv_2302_12912.StepsizeRuns

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Rates Under Convexity `(A6)` for Adaptive and Diminishing Step Sizes

This module formalizes **Theorem 17** and **Remark 3** from Subsection 4.2 of P. B. Assunção, O.
P. Ferreira, and L. F.
Prudente, *A generalized conditional gradient method for multiobjective composite optimization
problems* (`arXiv:2302.12912v1`):

- Extended-real and real-representative sequence convergence equivalence
  (`tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec`).
- **Theorem 17**: under `(A2)`, `(A3)`, `(A5)`, `(A6)` and
  `F(x^k) → F(x^*)` for some `x^* ∈ dom(G)`, along any adaptive or diminishing conditional-gradient
  run, `min_{ℓ ∈ {⌊k/2⌋ + 2, ..., k}} |θ(x^ℓ)| ≤ 8 L Ω^2 / (k - 2)` for all `k ≥ 3`
  (`min_abs_gapFun_le_of_tendsto`, `min_abs_gapFun_le_of_tendsto_compositeObjVec`).
- **Remark 3**: for every `k ≥ 1` (`1 ≤ k`),
  `min_{j ∈ J} (f_j(x^k) - f_j(x^*)) ≤ 2 L Ω^2 / k` (`min_obj_sub_le_of_tendsto`), proved
  unconditionally without assuming coordinatewise monotonicity `F(x^*) ⪯ F(x^k)` (which fails
  under diminishing step sizes, as witnessed in `DiminishingCounterexample.lean`).

## Main declarations

- `Papers.arxiv_2302_12912.tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec`.
- `Papers.arxiv_2302_12912.min_abs_gapFun_le_of_tendsto`,
  `Papers.arxiv_2302_12912.min_abs_gapFun_le_of_tendsto_compositeObjVec`.
- `Papers.arxiv_2302_12912.min_obj_sub_le_of_tendsto`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Subsection 4.2`, lines 760–802):

- `\label{teorema taxa3}`: `min_abs_gapFun_le_of_tendsto`,
  `min_abs_gapFun_le_of_tendsto_compositeObjVec`.
- `\label{taxa-- min.}` (`Remark 3`): `min_obj_sub_le_of_tendsto`.

## Formalization Notes

- In `Remark 3` (`\label{taxa-- min.}`, line 799), the bound is stated for all `k ∈ ℕ`, whereas
  `k = 0` divides by zero (`remark_three_zero_counterexample` in `DiminishingCounterexample`); the
  repaired bound holds for all `1 ≤ k` even without assuming `F(x^k) → F(x^*)`.
- In the proof of `Theorem 17` (`\label{teorema taxa3}`, lines 783–791), the authors deduce
  `F(x^*) ⪯ F(x^k)` from `F(x^k) → F(x^*)`, which fails under diminishing step sizes
  (`diminishing_limit_le_counterexample` in `DiminishingCounterexample`);
  `min_abs_gapFun_le_of_tendsto` establishes Theorem 17 directly via
  `beck_diminishing_rate_general_part_ii` and a telescoping tail bound.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

section ConvexRatesBridge

variable {E : Type*} {m : ℕ}

/-- On `vecEffDom G`, convergence of `erealCompositeObjVec H G (x k)` to
`erealCompositeObjVec H G xStar` is equivalent to convergence of the real representatives
`compositeObjVec H G (x k)` to `compositeObjVec H G xStar`. -/
theorem tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} (hbot : ∀ y j, G y j ≠ ⊥) {x : ℕ → E}
    (hx : ∀ k, x k ∈ vecEffDom G) {xStar : E} (hxStar : xStar ∈ vecEffDom G) :
    Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop (𝓝 (erealCompositeObjVec H G xStar)) ↔
      Tendsto (fun k ↦ compositeObjVec H G (x k)) atTop (𝓝 (compositeObjVec H G xStar)) := by
  simp only [tendsto_pi_nhds]
  refine forall_congr' fun j ↦ ?_
  have heq : (fun k ↦ erealCompositeObjVec H G (x k) j) =
      fun k ↦ ((compositeObjVec H G (x k) j : ℝ) : EReal) :=
    funext fun k ↦ erealCompositeObjVec_eq_coe (H := H) hbot (hx k) j
  rw [heq, erealCompositeObjVec_eq_coe (H := H) hbot hxStar j]
  exact EReal.tendsto_coe

private theorem tendsto_inf_sub_zero [NeZero m] {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {x : ℕ → E} {xStar : E}
    (hlim : Tendsto (fun k ↦ compositeObjVec H G (x k)) atTop (𝓝 (compositeObjVec H G xStar))) :
    Tendsto (fun k ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j)) atTop (𝓝 0) := by
  have hcoord : ∀ j : Fin m,
      Tendsto (fun k ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j) atTop (𝓝 0) :=
    fun j ↦ by
      have hj := ((tendsto_pi_nhds.1 hlim) j).sub_const (compositeObjVec H G xStar j)
      rwa [sub_self] at hj
  rw [Metric.tendsto_atTop]
  intro ε hε
  choose N hN using fun j ↦ (Metric.tendsto_atTop.1 (hcoord j)) ε hε
  refine ⟨Finset.univ.sup' Finset.univ_nonempty N, fun k hk ↦ ?_⟩
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j)
  rw [Real.dist_eq, sub_zero, hj0]
  have hlt := hN j0 k ((Finset.le_sup' N (Finset.mem_univ j0)).trans hk)
  rwa [Real.dist_eq, sub_zero] at hlt

end ConvexRatesBridge

section ConvexRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

private theorem run_mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E}
    (hrun : IsAdaptiveRun H G hG hDom hLip x ∨ IsDiminishingRun H G hG hDom x) (k : ℕ) :
    x k ∈ vecEffDom G := by
  rcases hrun with ha | hd <;> [exact ha.mem_vecEffDom k; exact hd.mem_vecEffDom k]

private theorem sup'_sub_eq_neg_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) :
    s.sup' hs (fun j ↦ f j - g j) = -s.inf' hs (fun j ↦ g j - f j) := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun j hj ↦ by linarith [Finset.inf'_le (fun i ↦ g i - f i) hj]
  · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun j ↦ g j - f j)
    linarith [Finset.le_sup' (fun j ↦ f j - g j) hj0]

private theorem run_min_sub_le_abs_gapFun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (hHconv : HasConvexSmoothPart H)
    {xStar : E} (hxStar : xStar ∈ vecEffDom G) {y : E} (hy : y ∈ vecEffDom G) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G y j - compositeObjVec H G xStar j) ≤
      |gapFun H G y| := by
  have hconv_j : ∀ j : Fin m,
      (G xStar j).toReal - (G y j).toReal + ⟪gradient (fun z ↦ H z j) y, xStar - y⟫ ≤
        compositeObjVec H G xStar j - compositeObjVec H G y j := fun j ↦ by
    have hsup := (hHconv.convexOn j).add_inner_le_of_hasFDerivAt
      ((hLip.lipschitzGrad j).hasFDerivAt y) xStar
    simp only [compositeObjVec_apply]; linarith
  have h2 : gapSubObj H G y xStar ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G xStar j - compositeObjVec H G y j) :=
    Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ (hconv_j j).trans
      (Finset.le_sup' (fun i ↦ compositeObjVec H G xStar i - compositeObjVec H G y i) hj)
  have hsub_le := (gapFun_le_gapSubObj hG hDom y hxStar).trans h2
  rw [sup'_sub_eq_neg_inf' Finset.univ Finset.univ_nonempty] at hsub_le
  rw [abs_of_nonpos (gapFun_nonpos hG hDom hy)]
  linarith

private theorem run_obj_step_recurrence {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {Ω : ℝ} (hΩ : DiamBound G Ω)
    {x : ℕ → E} (hrun : IsAdaptiveRun H G hG hDom hLip x ∨ IsDiminishingRun H G hG hDom x)
    (xStar : E) (k : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G (x (k + 1)) j - compositeObjVec H G xStar j) ≤
      Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j) -
        |gapFun H G (x k)| * (2 / ((k : ℝ) + 2)) +
        ((maxLipGrad hLip * Ω ^ 2) / 2) * (2 / ((k : ℝ) + 2)) ^ 2 := by
  have hxk := run_mem_vecEffDom hrun k
  have hL := maxLipGrad_pos hLip; have hΩpos := hΩ.pos
  have hβ0 := diminishingStep_nonneg k; have hβ1 := diminishingStep_le_one k
  have hd_le_Ω : ‖gapDir H hG hDom (x k)‖ ≤ Ω := by
    have hdist := hΩ.dist_le hDom.compact (gapMinimizer_mem (H := H) hG hDom (x k)) hxk
    rwa [dist_eq_norm, ← gapDir_def] at hdist
  have hnorm_sq : ‖gapDir H hG hDom (x k)‖ ^ 2 ≤ Ω ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (gapDir H hG hDom (x k))]) hd_le_Ω
  have hsq_term : (maxLipGrad hLip / 2) * ‖gapDir H hG hDom (x k)‖ ^ 2 *
        diminishingStep k ^ 2 ≤ ((maxLipGrad hLip * Ω ^ 2) / 2) * diminishingStep k ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ maxLipGrad hLip / 2 by positivity)
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (diminishingStep k))]
  have hlin : diminishingStep k * gapFun H G (x k) = -|gapFun H G (x k)| * diminishingStep k := by
    rw [abs_of_nonpos (gapFun_nonpos hG hDom hxk)]; ring
  have hcoord : ∀ j : Fin m,
      compositeObjVec H G (x (k + 1)) j - compositeObjVec H G xStar j ≤
        (compositeObjVec H G (x k) j - compositeObjVec H G xStar j) -
          |gapFun H G (x k)| * diminishingStep k +
          ((maxLipGrad hLip * Ω ^ 2) / 2) * diminishingStep k ^ 2 := by
    intro j; rcases hrun with ha | hd
    · rw [ha.2 k]; split_ifs with hθ0
      · simp only [hθ0, abs_zero, zero_mul, sub_zero]
        linarith [show 0 ≤ ((maxLipGrad hLip * Ω ^ 2) / 2) * diminishingStep k ^ 2 by positivity]
      · linarith [compositeObjVec_step_le hG hDom hLip hxk
          (adaptiveStep_nonneg H G hG hDom (maxLipGrad hLip) (x k))
          (adaptiveStep_le_one H G hG hDom (maxLipGrad hLip) (x k)) j,
          adaptiveStep_quad_le (H := H) hG hDom hL hxk hβ0 hβ1]
    · rw [hd.2 k]; split_ifs with hθ0
      · simp only [hθ0, abs_zero, zero_mul, sub_zero]
        linarith [show 0 ≤ ((maxLipGrad hLip * Ω ^ 2) / 2) * diminishingStep k ^ 2 by positivity]
      · linarith [compositeObjVec_step_le hG hDom hLip hxk hβ0 hβ1 j]
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j)
  have hmin_next := Finset.inf'_le
    (fun j ↦ compositeObjVec H G (x (k + 1)) j - compositeObjVec H G xStar j) (Finset.mem_univ j0)
  have hstep_j0 := hcoord j0
  rw [← hj0, diminishingStep_def] at hstep_j0
  exact hmin_next.trans hstep_j0

private theorem sum_inv_sq_ico_le (k N : ℕ) (hkN : k + 1 ≤ N) :
    ∑ n ∈ Finset.Ico (k + 1) N, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 2) := by
  have hterm : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤
      1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
    nlinarith
  have hle := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ico (k + 1) N) ↦ hterm n
  have htel : ∑ n ∈ Finset.Ico (k + 1) N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
      1 / ((k : ℝ) + 2) - 1 / ((N : ℝ) + 1) := by
    clear hle hterm
    induction N, hkN using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; push_cast; ring
    | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, ih]; push_cast; ring
  linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]

private theorem sum_ico_sub (a : ℕ → ℝ) {k N : ℕ} (hkN : k + 1 ≤ N) :
    ∑ n ∈ Finset.Ico (k + 1) N, (a n - a (n + 1)) = a (k + 1) - a N := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, ih]; ring

private theorem neg_tail_bound_of_recurrence {a b : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ n : ℕ, 0 ≤ b n)
    (hstep : ∀ n : ℕ, a (n + 1) ≤ a n - b n * (2 / ((n : ℝ) + 2)) +
      (A / 2) * (2 / ((n : ℝ) + 2)) ^ 2)
    (hlim : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    -a (k + 1) ≤ 2 * A / ((k : ℝ) + 2) := by
  have hbound : ∀ N : ℕ, k + 1 ≤ N → -a (k + 1) + a N ≤ 2 * A / ((k : ℝ) + 2) := by
    intro N hN
    have htel := (sum_ico_sub a hN).symm
    have hsum_step : ∑ n ∈ Finset.Ico (k + 1) N, (a n - a (n + 1)) ≥
        -∑ n ∈ Finset.Ico (k + 1) N, (A / 2) * (2 / ((n : ℝ) + 2)) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      linarith [hstep n, mul_nonneg (hb n) (show 0 ≤ 2 / ((n : ℝ) + 2) by positivity)]
    have hsum_sq : ∑ n ∈ Finset.Ico (k + 1) N, (A / 2) * (2 / ((n : ℝ) + 2)) ^ 2 ≤
        2 * A / ((k : ℝ) + 2) := by
      have heq : ∑ n ∈ Finset.Ico (k + 1) N, (A / 2) * (2 / ((n : ℝ) + 2)) ^ 2 =
          (2 * A) * ∑ n ∈ Finset.Ico (k + 1) N, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp [(show ((n : ℝ) + 2) ≠ 0 by positivity)]
      have hmul := mul_le_mul_of_nonneg_left (sum_inv_sq_ico_le k N hN) (by positivity : 0 ≤ 2 * A)
      linarith [show 2 * A * (1 / ((k : ℝ) + 2)) = 2 * A / ((k : ℝ) + 2) by ring]
    linarith
  have hlim_shift := (tendsto_const_nhds (x := -a (k + 1))).add hlim
  rw [add_zero] at hlim_shift
  exact le_of_tendsto hlim_shift (eventually_atTop.2 ⟨k + 1, hbound⟩)

/-- **Theorem 17**: under `(A2)`, `(A3)`, `(A5)`, `(A6)`,
`DiamBound G Ω`, and `F(x^k) → F(x^*)` for some `x^* ∈ dom(G)`, along any adaptive or diminishing
run and for every `k ≥ 3`,
`min_{ℓ ∈ {⌊k/2⌋ + 2, ..., k}} |θ(x^ℓ)| ≤ 8 L Ω^2 / (k - 2)`. -/
theorem min_abs_gapFun_le_of_tendsto {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} (hHconv : HasConvexSmoothPart H)
    {Ω : ℝ} (hΩ : DiamBound G Ω) {x : ℕ → E}
    (hrun : IsAdaptiveRun H G hG hDom hLip x ∨ IsDiminishingRun H G hG hDom x)
    {xStar : E} (hxStar : xStar ∈ vecEffDom G)
    (hlim : Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop
      (𝓝 (erealCompositeObjVec H G xStar)))
    {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (finset_icc_nonempty_half_add_two hk)
        (fun ℓ ↦ |gapFun H G (x ℓ)|) ≤
      8 * maxLipGrad hLip * Ω ^ 2 / ((k : ℝ) - 2) := by
  let a : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ compositeObjVec H G (x n) j - compositeObjVec H G xStar j)
  let b : ℕ → ℝ := fun n ↦ |gapFun H G (x n)|
  let A : ℝ := maxLipGrad hLip * Ω ^ 2
  have hA : 0 < A := mul_pos (maxLipGrad_pos hLip) (sq_pos_of_pos hΩ.pos)
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ abs_nonneg _
  have hle : ∀ n, a n ≤ b n := fun n ↦
    run_min_sub_le_abs_gapFun hG hDom hLip hHconv hxStar (run_mem_vecEffDom hrun n)
  have hstep := run_obj_step_recurrence hΩ hrun xStar
  have hlim_real := (tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec hG.ne_bot
    (run_mem_vecEffDom hrun) hxStar).1 hlim
  have hneg : ∀ n ≥ 3, -a (n + 1) ≤ 2 * A / ((n : ℝ) + 2) := fun n _ ↦
    neg_tail_bound_of_recurrence hA.le hb_nn hstep (tendsto_inf_sub_zero hlim_real) n
  simpa only [A, mul_assoc] using beck_diminishing_rate_general_part_ii hA hb_nn hle hstep hneg k hk

/-- Real-representative variant of **Theorem 17** taking
`compositeObjVec H G (x k) → compositeObjVec H G xStar`. -/
theorem min_abs_gapFun_le_of_tendsto_compositeObjVec {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} (hHconv : HasConvexSmoothPart H)
    {Ω : ℝ} (hΩ : DiamBound G Ω) {x : ℕ → E}
    (hrun : IsAdaptiveRun H G hG hDom hLip x ∨ IsDiminishingRun H G hG hDom x)
    {xStar : E} (hxStar : xStar ∈ vecEffDom G)
    (hlim : Tendsto (fun k ↦ compositeObjVec H G (x k)) atTop (𝓝 (compositeObjVec H G xStar)))
    {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (finset_icc_nonempty_half_add_two hk)
        (fun ℓ ↦ |gapFun H G (x ℓ)|) ≤
      8 * maxLipGrad hLip * Ω ^ 2 / ((k : ℝ) - 2) :=
  min_abs_gapFun_le_of_tendsto hHconv hΩ hrun hxStar
    ((tendsto_erealCompositeObjVec_iff_tendsto_compositeObjVec hG.ne_bot
      (run_mem_vecEffDom hrun) hxStar).2 hlim) hk

/-- **Remark 3**: under `(A2)`, `(A3)`, `(A5)`, `(A6)` and
`DiamBound G Ω`, for any `x^* ∈ dom(G)` and every `k ≥ 1`,
`min_{j ∈ J} (f_j(x^k) - f_j(x^*)) ≤ 2 L Ω^2 / k`. -/
theorem min_obj_sub_le_of_tendsto {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} (hHconv : HasConvexSmoothPart H)
    {Ω : ℝ} (hΩ : DiamBound G Ω) {x : ℕ → E}
    (hrun : IsAdaptiveRun H G hG hDom hLip x ∨ IsDiminishingRun H G hG hDom x)
    {xStar : E} (hxStar : xStar ∈ vecEffDom G) {k : ℕ} (hk : 1 ≤ k) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ compositeObjVec H G (x k) j - compositeObjVec H G xStar j) ≤
      2 * maxLipGrad hLip * Ω ^ 2 / (k : ℝ) := by
  let a : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ compositeObjVec H G (x n) j - compositeObjVec H G xStar j)
  let b : ℕ → ℝ := fun n ↦ |gapFun H G (x n)|
  let A : ℝ := maxLipGrad hLip * Ω ^ 2
  have hA : 0 < A := mul_pos (maxLipGrad_pos hLip) (sq_pos_of_pos hΩ.pos)
  have hle : ∀ n, a n ≤ b n := fun n ↦
    run_min_sub_le_abs_gapFun hG hDom hLip hHconv hxStar (run_mem_vecEffDom hrun n)
  simpa only [A, mul_assoc] using
    beck_diminishing_rate_part_i hA hle (run_obj_step_recurrence hΩ hrun xStar) k hk

end ConvexRates

end Papers.arxiv_2302_12912
