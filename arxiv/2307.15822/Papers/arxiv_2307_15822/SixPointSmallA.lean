module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.SixPointBoundary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Six-Point Critical Region and Optimality for Small Parameter (`0 < a ≤ π²`)

Formalizes Section 5.2 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the
Plane* (`arXiv:2307.15822v4`), establishing `g6Large a ≤ tildeFL a` on `[-1, 1]²` and periodic
energy optimality of `omega6Star` for all `0 < a ≤ π²`, proved under standard Lean axioms:

* Horizontal tangent approximations `tangentApproxSix a s p`, convexity lower bounds
  `tangentApproxSix_lt_sub` and `tangentApproxSix_le_sub`, and the four-point minimum inequality
  `linearAppLB`.
* Strict comparison `philemma` (`L₁(0, t₂) < L_{-1}(0, t₂)`) across `t₂ ∈ [-1, 1]`.
* Midpoint slice `phiSix a`, scaling bridge `phiSix_eq_smul_phiSmall`, explicit representation
  `phiSix_formula`, third-derivative coefficient sign `phithirdderiv`, quadratic Taylor
  discriminant bound `ABCLemma`, and strict positivity `phiSix_pos_of_le_pi_sq` on `[-1 / 2, 1]`.
* Critical-region strict inequality `g6Large_lt_tildeFL_critical_small_a`, full-domain inequality
  and equality characterization `g6Large_le_tildeFL_small_a`, and optimality theorems
  `isOptimalConfig_sixPoint_of_le_pi_sq` and `isOptimalConfig_omega6Star_of_le_pi_sq` for
  `0 < a ≤ π²`.

## Source correspondence

Corresponds to Section 5.2 (`\eqref{linearAppLB}`, `\eqref{Lpm2}`, Lemmas `\label{philemma}`,
and `\label{ABCLemma}`, lines 1624–1681) of
`main.tex` (`arXiv:2307.15822v4`).

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 1632 (`\eqref{linearAppLB}`) prints $\max\{L_{-1}(t_1, t_2), L_{-1}(t_1, t_2)\}$ instead
  of $\max\{L_{-1}(t_1, t_2), L_1(t_1, t_2)\}$; `linearAppLB_printed_max_typo_false` shows that
  at $a = 1$ and $(t_1, t_2) = (1, -1/2)$, the printed middle term $L_{-1}(1, -1/2)$ is strictly
  less than the right-hand minimum $0$.
* Line 1680 lists $(-1, 1)$ instead of $(-1, -1)$ among the three equality points of
  $\tilde{F} = \tilde{g}$; `g6Large_lt_tildeFL_neg_one_one` shows strict inequality at $(-1, 1)$
  for all $a > 0$.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Polynomial Real Set
open scoped ContDiff Polynomial

/-! ### 1. Horizontal Tangent Approximations and Piecewise Linear Lower Bound -/

/-- Horizontal tangent-line approximation `L_s(t₁, t₂)` of `tildeFL a - g6Large a` about `t₁ = s`
at fixed `t₂`. -/
def tangentApproxSix (a s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (tildeFL a (s, p.2) - g6Large a (s, p.2)) +
    (p.1 - s) * deriv (fun u₁ ↦ tildeFL a (u₁, p.2) - g6Large a (u₁, p.2)) s

/-- Unapplied definitional unfolding of `tangentApproxSix`. -/
theorem tangentApproxSix_def :
    tangentApproxSix = fun a s p ↦
      (tildeFL a (s, p.2) - g6Large a (s, p.2)) +
        (p.1 - s) * deriv (fun u₁ ↦ tildeFL a (u₁, p.2) - g6Large a (u₁, p.2)) s := by rfl

/-- Pointwise evaluation formula for `tangentApproxSix`. -/
@[simp]
theorem tangentApproxSix_apply (a s : ℝ) (p : ℝ × ℝ) :
    tangentApproxSix a s p =
      (tildeFL a (s, p.2) - g6Large a (s, p.2)) +
        (p.1 - s) * deriv (fun u₁ ↦ tildeFL a (u₁, p.2) - g6Large a (u₁, p.2)) s := by rfl

/-- At `t₁ = s`, `tangentApproxSix a s (s, t₂)` agrees with `tildeFL a (s, t₂) - g6Large a (s, t₂)`.
-/
theorem tangentApproxSix_self (a s t₂ : ℝ) :
    tangentApproxSix a s (s, t₂) = tildeFL a (s, t₂) - g6Large a (s, t₂) := by
  simp

/-- Midpoint evaluation `tangentApproxSix a s (0, t₂)` in terms of `f1Large`, `f2Large`, and
`g6Large a (0, t₂)` for `0 < a`. -/
theorem tangentApproxSix_zero_eq {a : ℝ} (ha : 0 < a) (s t₂ : ℝ) :
    tangentApproxSix a s (0, t₂) =
      (f1Large a s - s * deriv (f1Large a) s) * f2Large a t₂ - g6Large a (0, t₂) := by
  rw [tangentApproxSix_apply, tildeFL_eq_f1Large_mul_f2Large ha (s, t₂),
    deriv_tildeFL_sub_g6Large_fst_eq ha (s, t₂), g6Large_def a (s, t₂), g6Large_def a (0, t₂)]
  dsimp only
  ring

/-- Strict tangent-line underestimate `tangentApproxSix a s p < tildeFL a p - g6Large a p` for
`p.1 ≠ s` in `[-1, 1]`. -/
theorem tangentApproxSix_lt_sub {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp₂ : p.2 ∈ Set.Icc (-1 : ℝ) 1) (hne : p.1 ≠ s) :
    tangentApproxSix a s p < tildeFL a p - g6Large a p := by
  rw [tangentApproxSix_apply]
  simpa using tangent_tildeFL_sub_g6Large_lt ha hp₂ hs hp₁ hne

/-- Tangent-line underestimate `tangentApproxSix a s p ≤ tildeFL a p - g6Large a p` on `[-1, 1]²`,
with strict inequality whenever `p.1 ≠ s`. -/
theorem tangentApproxSix_le_sub {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp₂ : p.2 ∈ Set.Icc (-1 : ℝ) 1) :
    tangentApproxSix a s p ≤ tildeFL a p - g6Large a p ∧
      (p.1 ≠ s → tangentApproxSix a s p < tildeFL a p - g6Large a p) := by
  rcases eq_or_ne p.1 s with heq | hne
  · refine ⟨?_, fun h ↦ (h heq).elim⟩
    rcases p with ⟨t₁, t₂⟩
    dsimp only at heq
    subst heq
    rw [tangentApproxSix_self]
  · exact ⟨(tangentApproxSix_lt_sub ha hs hp₁ hp₂ hne).le,
      fun _ ↦ tangentApproxSix_lt_sub ha hs hp₁ hp₂ hne⟩

/-- Two-step piecewise linear tangent lower bound on `tildeFL a p - g6Large a p` for `0 < a` and
`p ∈ [-1, 1]²`. -/
theorem linearAppLB {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp₂ : p.2 ∈ Set.Icc (-1 : ℝ) 1) :
    min (min (tangentApproxSix a (-1) (-1, p.2)) (tangentApproxSix a (-1) (0, p.2)))
        (min (tangentApproxSix a 1 (0, p.2)) (tangentApproxSix a 1 (1, p.2))) ≤
      max (tangentApproxSix a (-1) p) (tangentApproxSix a 1 p) ∧
    max (tangentApproxSix a (-1) p) (tangentApproxSix a 1 p) ≤
      tildeFL a p - g6Large a p := by
  refine ⟨?_, max_le (tangentApproxSix_le_sub ha ⟨le_rfl, by norm_num⟩ hp₁ hp₂).1
    (tangentApproxSix_le_sub ha ⟨by norm_num, le_rfl⟩ hp₁ hp₂).1⟩
  rcases le_total p.1 0 with hle0 | hge0
  · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_left _ _))
    have haff : tangentApproxSix a (-1) p =
        (-p.1) * tangentApproxSix a (-1) (-1, p.2) +
          (1 + p.1) * tangentApproxSix a (-1) (0, p.2) := by
      simp only [tangentApproxSix_apply]
      ring
    rw [haff]
    have hm1 := min_le_left (tangentApproxSix a (-1) (-1, p.2)) (tangentApproxSix a (-1) (0, p.2))
    have hm2 := min_le_right (tangentApproxSix a (-1) (-1, p.2)) (tangentApproxSix a (-1) (0, p.2))
    nlinarith [hp₁.1]
  · refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
    have haff : tangentApproxSix a 1 p =
        (1 - p.1) * tangentApproxSix a 1 (0, p.2) +
          p.1 * tangentApproxSix a 1 (1, p.2) := by
      simp only [tangentApproxSix_apply]
      ring
    rw [haff]
    have hm1 := min_le_left (tangentApproxSix a 1 (0, p.2)) (tangentApproxSix a 1 (1, p.2))
    have hm2 := min_le_right (tangentApproxSix a 1 (0, p.2)) (tangentApproxSix a 1 (1, p.2))
    nlinarith [hp₁.2]

/-- Direct four-point minimum lower bound on `tildeFL a p - g6Large a p` for `0 < a` and
`p ∈ [-1, 1]²`. -/
theorem min_tangentApproxSix_le_sub {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp₂ : p.2 ∈ Set.Icc (-1 : ℝ) 1) :
    min (min (tangentApproxSix a (-1) (-1, p.2)) (tangentApproxSix a (-1) (0, p.2)))
        (min (tangentApproxSix a 1 (0, p.2)) (tangentApproxSix a 1 (1, p.2))) ≤
      tildeFL a p - g6Large a p :=
  (linearAppLB ha hp₁ hp₂).1.trans (linearAppLB ha hp₁ hp₂).2

/-! ### 2. Strict Comparison of Left and Right Midpoint Tangents (`philemma`) -/

private lemma exists_taylor_rem_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    (∃ χm ∈ Set.Ioo (-1 : ℝ) 0,
        f 0 - (f (-1) + deriv f (-1)) = (1 / 2 : ℝ) * iteratedDeriv 2 f χm) ∧
      ∃ χp ∈ Set.Ioo (0 : ℝ) 1,
        f 0 - (f 1 - deriv f 1) = (1 / 2 : ℝ) * iteratedDeriv 2 f χp := by
  let R : ℝ → ℝ := fun x ↦ f 0 - f x + x * deriv f x
  let R' : ℝ → ℝ := fun x ↦ x * iteratedDeriv 2 f x
  let G : ℝ → ℝ := fun x ↦ x * x
  let G' : ℝ → ℝ := fun x ↦ 2 * x
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hddf : Differentiable ℝ (deriv f) := by
    have hd := ((hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
    simpa using hd
  have hR : ∀ x, HasDerivAt R (R' x) x := fun x ↦ by
    have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hddf x).hasDerivAt
    exact (((hasDerivAt_const x (f 0)).sub (hdf x).hasDerivAt).add
      ((hasDerivAt_id x).mul hd2)).congr_deriv (by dsimp only [R', id]; ring)
  have hG : ∀ x, HasDerivAt G (G' x) x := fun x ↦
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_deriv (by dsimp only [G', id]; ring)
  have hR0 : R 0 = 0 := by simp [R]
  have hG0 : G 0 = 0 := by simp [G]
  constructor
  · obtain ⟨χm, hχm, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R'
      (by norm_num : (-1 : ℝ) < 0)
      (fun x _ ↦ (hR x).continuousAt.continuousWithinAt) (fun x _ ↦ hR x) G G'
      (fun x _ ↦ (hG x).continuousAt.continuousWithinAt) (fun x _ ↦ hG x)
    refine ⟨χm, hχm, ?_⟩
    rw [hR0, hG0] at hrat
    dsimp only [G, G', R'] at hrat
    have hχm_ne : χm ≠ 0 := hχm.2.ne
    have hcancel : 2 * R (-1) = iteratedDeriv 2 f χm :=
      mul_left_cancel₀ hχm_ne (by linear_combination hrat)
    dsimp only [R] at hcancel
    linarith
  · obtain ⟨χp, hχp, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R'
      (by norm_num : (0 : ℝ) < 1)
      (fun x _ ↦ (hR x).continuousAt.continuousWithinAt) (fun x _ ↦ hR x) G G'
      (fun x _ ↦ (hG x).continuousAt.continuousWithinAt) (fun x _ ↦ hG x)
    refine ⟨χp, hχp, ?_⟩
    rw [hR0, hG0] at hrat
    dsimp only [G, G', R'] at hrat
    have hχp_ne : χp ≠ 0 := hχp.1.ne'
    have hcancel : 2 * R 1 = iteratedDeriv 2 f χp :=
      mul_left_cancel₀ hχp_ne (by linear_combination -hrat)
    dsimp only [R] at hcancel
    linarith

/-- Strict midpoint tangent inequality `L₁(0, t₂) < L_{-1}(0, t₂)` for `0 < a` and
`t₂ ∈ [-1, 1]`. -/
theorem philemma {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    tangentApproxSix a 1 (0, t₂) < tangentApproxSix a (-1) (0, t₂) := by
  rw [tangentApproxSix_zero_eq ha 1 t₂, tangentApproxSix_zero_eq ha (-1) t₂]
  obtain ⟨⟨χm, hχm, hm_eq⟩, ⟨χp, hχp, hp_eq⟩⟩ := exists_taylor_rem_zero (contDiff_f1Large ha)
  have hd2_diff : Differentiable ℝ (iteratedDeriv 2 (f1Large a)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (((contDiff_f1Large ha).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 2).differentiable
      (by simp)
  have hd2_mono : StrictMonoOn (iteratedDeriv 2 (f1Large a)) (Set.Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      hd2_diff.continuous.continuousOn
      (fun u _ ↦ by
        have hd := (hd2_diff u).hasDerivAt
        rw [← iteratedDeriv_succ] at hd
        exact hd.hasDerivWithinAt)
      fun u hu ↦ iteratedDeriv_f1Large_pos ha 3 (interior_subset hu)
  have hlt_d2 : iteratedDeriv 2 (f1Large a) χm < iteratedDeriv 2 (f1Large a) χp :=
    hd2_mono ⟨hχm.1.le, by linarith [hχm.2]⟩ ⟨by linarith [hχp.1], hχp.2.le⟩
      (lt_trans hχm.2 hχp.1)
  have hf1_lt : f1Large a 1 - 1 * deriv (f1Large a) 1 <
      f1Large a (-1) - (-1) * deriv (f1Large a) (-1) := by linarith
  have hmul := mul_lt_mul_of_pos_right hf1_lt (f2Large_pos ha ht₂.1)
  linarith

/-! ### 3. Midpoint Slice `phiSix`, Small-`a` Bounds, and Optimality (`0 < a ≤ π²`) -/

/-- Critical-region midpoint slice `ϕ(t₂) = L₁(0, t₂)` of the right tangent approximation. -/
def phiSix (a t₂ : ℝ) : ℝ :=
  tangentApproxSix a 1 (0, t₂)

/-- Unapplied definitional unfolding of `phiSix`. -/
theorem phiSix_def : phiSix = fun a t₂ ↦ tangentApproxSix a 1 (0, t₂) := by rfl

/-- Pointwise evaluation formula for `phiSix`. -/
@[simp]
theorem phiSix_apply (a t₂ : ℝ) : phiSix a t₂ = tangentApproxSix a 1 (0, t₂) := by rfl

/-- Explicit expansion of `phiSix a t₂` in terms of `f1Large`, `f2Large`, `a00Large`, `a01Large`,
and `a02Large` for `0 < a`. -/
theorem phiSix_formula {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    phiSix a t₂ =
      (f1Large a 1 - deriv (f1Large a) 1) * f2Large a t₂ -
        a00Large a - a01Large a * t₂ - a02Large a * (t₂ ^ 2 + 1 / 4) := by
  rw [phiSix_apply, tangentApproxSix_zero_eq ha 1 t₂, g6Large_def]
  dsimp only
  ring

/-- Scaling bridge relating `phiSix a` and `phiSmall a` for `0 < a`. -/
theorem phiSix_eq_smul_phiSmall {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    phiSix a t₂ = (Real.pi / (Real.sqrt 3 * a)) * phiSmall a t₂ := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) =
      Real.pi / (Real.sqrt 3 * a) := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / a * (Real.pi / (3 * a)) = (Real.pi / (Real.sqrt 3 * a)) ^ 2 by
        rw [div_pow, mul_pow, hsq3]; ring,
      Real.sqrt_sq (by positivity)]
  rw [phiSix_formula ha, phiSmall_def, a00Large_eq_smul_a00Small ha,
    a01Large_eq_smul_a01Small ha, a02Large_eq_smul_a02Small ha, f1Large_def, deriv_f1Large,
    ← f1Small_def, ← funext (f1Small_def a), f2Large_def, ← f2Small_def]
  calc (Real.sqrt (Real.pi / a) * f1Small a 1 -
          Real.sqrt (Real.pi / a) * deriv (f1Small a) 1) *
        (Real.sqrt (Real.pi / (3 * a)) * f2Small a t₂) -
      Real.pi / (Real.sqrt 3 * a) * a00Small a -
      Real.pi / (Real.sqrt 3 * a) * a01Small a * t₂ -
      Real.pi / (Real.sqrt 3 * a) * a02Small a * (t₂ ^ 2 + 1 / 4)
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a))) *
          (f1Small a 1 - deriv (f1Small a) 1) * f2Small a t₂ -
        Real.pi / (Real.sqrt 3 * a) * a00Small a -
        Real.pi / (Real.sqrt 3 * a) * a01Small a * t₂ -
        Real.pi / (Real.sqrt 3 * a) * a02Small a * (t₂ ^ 2 + 1 / 4) := by ring
    _ = _ := by rw [hsqrt]; ring

/-- Strict positivity of `f1Large a 1 - deriv (f1Large a) 1` for `0 < a ≤ π²`. -/
theorem phithirdderiv {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < f1Large a 1 - deriv (f1Large a) 1 := by
  rw [f1Large_def, deriv_f1Large, ← f1Small_def, ← funext (f1Small_def a), ← mul_sub]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha0)) (phithirdderiv_small_a ha0 ha)

/-- Quadratic Taylor coefficient and discriminant bounds on `phiSix a` at `t₂ = -1 / 2` for
`0 < a ≤ π²`. -/
theorem ABCLemma {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    let A := phiSix a (-1 / 2)
    let B := deriv (phiSix a) (-1 / 2)
    let C := iteratedDeriv 2 (phiSix a) (-1 / 2)
    0 < A ∧ 0 < C ∧ (B < 0 → B ^ 2 - 2 * A * C < 0) := by
  dsimp only
  set c := Real.pi / (Real.sqrt 3 * a)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hfun : phiSix a = fun t₂ ↦ c * phiSmall a t₂ := funext (phiSix_eq_smul_phiSmall ha0)
  have hA : phiSix a (-1 / 2) = c * phiSmall a (-1 / 2) := phiSix_eq_smul_phiSmall ha0 (-1 / 2)
  have hB : deriv (phiSix a) (-1 / 2) = c * deriv (phiSmall a) (-1 / 2) := by
    rw [hfun, deriv_const_mul_field]
  have hC : iteratedDeriv 2 (phiSix a) (-1 / 2) = c * iteratedDeriv 2 (phiSmall a) (-1 / 2) := by
    rw [hfun, iteratedDeriv_const_mul_field]
  obtain ⟨hAs, hCs, hDisc⟩ := ABCLemma_small_a ha0 ha
  refine ⟨hA ▸ mul_pos hc_pos hAs, hC ▸ mul_pos hc_pos hCs, fun hB_neg ↦ ?_⟩
  rw [hB] at hB_neg
  have hBs_neg : deriv (phiSmall a) (-1 / 2) < 0 := by nlinarith
  have hd := hDisc hBs_neg
  rw [hA, hB, hC]
  have hsq : (c * deriv (phiSmall a) (-1 / 2)) ^ 2 -
      2 * (c * phiSmall a (-1 / 2)) * (c * iteratedDeriv 2 (phiSmall a) (-1 / 2)) =
      c ^ 2 * (deriv (phiSmall a) (-1 / 2) ^ 2 -
        2 * phiSmall a (-1 / 2) * iteratedDeriv 2 (phiSmall a) (-1 / 2)) := by ring
  rw [hsq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc_pos) hd

/-- Strict positivity of `phiSix a t₂` on `[-1 / 2, 1]` for `0 < a ≤ π²`. -/
theorem phiSix_pos_of_le_pi_sq {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    0 < phiSix a t₂ := by
  have hcd_top : ContDiff ℝ ⊤ (phiSix a) := by
    rw [funext (phiSix_formula ha0)]
    have hf2 := contDiff_f2Large ha0
    exact (((contDiff_const.mul hf2).sub contDiff_const).sub
      (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul ((contDiff_id.pow 2).add contDiff_const))
  have hnodes : ∀ i : Fin 3, (![-1 / 2, -1 / 2, -1 / 2] : Fin 3 → ℝ) i ∈ Set.Icc (-1 / 2 : ℝ) 1 :=
    fun i ↦ by fin_cases i <;> simp <;> norm_num
  have hderiv3_nn : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) 1, 0 ≤ iteratedDeriv 3 (phiSix a) ξ :=
    fun ξ hξ ↦ by
      rw [funext (phiSix_eq_smul_phiSmall ha0), iteratedDeriv_const_mul_field,
        iteratedDeriv_three_phiSmall ha0]
      exact mul_nonneg (by positivity)
        (mul_nonneg (phithirdderiv_small_a ha0 ha).le
          (iteratedDeriv_f2Small_pos ha0 3 ⟨by linarith [hξ.1], hξ.2⟩).le)
  have hprod_nn : 0 ≤ ∏ i : Fin 3, (t₂ - (![-1 / 2, -1 / 2, -1 / 2] : Fin 3 → ℝ) i) := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hu : 0 ≤ t₂ - -1 / 2 := by linarith [ht₂.1]
    positivity
  have hsub := hermiteInterp_sub_nonneg_of_deriv_nonneg (hcd_top.of_le (by simp)) hnodes
    hderiv3_nn ht₂ hprod_nn
  have hconst_nodes : (![-1 / 2, -1 / 2, -1 / 2] : Fin 3 → ℝ) = fun _ ↦ (-1 / 2 : ℝ) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have heval : (hermiteInterp (phiSix a) ![-1 / 2, -1 / 2, -1 / 2]).eval t₂ =
      phiSix a (-1 / 2) + deriv (phiSix a) (-1 / 2) * (t₂ + 1 / 2) +
        (iteratedDeriv 2 (phiSix a) (-1 / 2) / 2) * (t₂ + 1 / 2) ^ 2 := by
    rw [hermiteInterp_three_double_left, hconst_nodes, hermiteDivDiff_const_nodes,
      show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
    ring
  rw [heval] at hsub
  obtain ⟨hA, hC, hDisc⟩ := ABCLemma ha0 ha
  set A := phiSix a (-1 / 2)
  set B := deriv (phiSix a) (-1 / 2)
  set C := iteratedDeriv 2 (phiSix a) (-1 / 2)
  set u := t₂ + 1 / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith [ht₂.1]
  have hquad_pos : 0 < A + B * u + C / 2 * u ^ 2 := by
    rcases le_or_gt 0 B with hB_nn | hB_neg
    · have h1 : 0 ≤ B * u := mul_nonneg hB_nn hu
      have h2 : 0 ≤ C / 2 * u ^ 2 := by positivity
      linarith
    · have hd := hDisc hB_neg
      have hsq : 2 * C * (A + B * u + C / 2 * u ^ 2) =
          (C * u + B) ^ 2 + (2 * A * C - B ^ 2) := by ring
      have hpos2C : 0 < 2 * C * (A + B * u + C / 2 * u ^ 2) := by
        rw [hsq]
        have hnn : 0 ≤ (C * u + B) ^ 2 := sq_nonneg _
        linarith
      nlinarith
  linarith

/-- Counterexample showing that at `a = 1` and `p = (1, -1 / 2)`, the repeated-argument expression
`max (L_{-1}(1, -1/2)) (L_{-1}(1, -1/2))` is strictly negative, whereas the four-point minimum
equals `0`. -/
theorem linearAppLB_printed_max_typo_false :
    max (tangentApproxSix 1 (-1) (1, -1 / 2)) (tangentApproxSix 1 (-1) (1, -1 / 2)) <
      min (min (tangentApproxSix 1 (-1) (-1, -1 / 2)) (tangentApproxSix 1 (-1) (0, -1 / 2)))
        (min (tangentApproxSix 1 1 (0, -1 / 2)) (tangentApproxSix 1 1 (1, -1 / 2))) := by
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by
    have hpi := Real.pi_gt_three
    nlinarith
  have hlhs : max (tangentApproxSix 1 (-1) (1, -1 / 2)) (tangentApproxSix 1 (-1) (1, -1 / 2)) <
      0 := by
    rw [max_self]
    have hlt := tangentApproxSix_lt_sub zero_lt_one (s := -1) ⟨le_rfl, by norm_num⟩
      (p := (1, -1 / 2)) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [g6Large_eval_one_neg_half zero_lt_one, sub_self] at hlt
    exact hlt
  have h1 : 0 ≤ tangentApproxSix 1 (-1) (-1, -1 / 2) := by
    rw [tangentApproxSix_self]
    exact sub_nonneg.mpr (leftboundary zero_lt_one ⟨by norm_num, by norm_num⟩).1
  have h3 : 0 ≤ tangentApproxSix 1 1 (0, -1 / 2) := by
    rw [← phiSix_apply]
    exact (phiSix_pos_of_le_pi_sq zero_lt_one hpi2 ⟨le_rfl, by norm_num⟩).le
  have h2 : 0 ≤ tangentApproxSix 1 (-1) (0, -1 / 2) :=
    h3.trans (philemma zero_lt_one ⟨by norm_num, by norm_num⟩).le
  have h4 : 0 ≤ tangentApproxSix 1 1 (1, -1 / 2) := by
    rw [tangentApproxSix_self, g6Large_eval_one_neg_half zero_lt_one, sub_self]
  have hrhs : 0 ≤
      min (min (tangentApproxSix 1 (-1) (-1, -1 / 2)) (tangentApproxSix 1 (-1) (0, -1 / 2)))
        (min (tangentApproxSix 1 1 (0, -1 / 2)) (tangentApproxSix 1 1 (1, -1 / 2))) :=
    le_min (le_min h1 h2) (le_min h3 h4)
  exact lt_of_lt_of_le hlhs hrhs

/-- Strict inequality `g6Large a (-1, 1) < tildeFL a (-1, 1)` at `(-1, 1)` for every `0 < a`. -/
theorem g6Large_lt_tildeFL_neg_one_one {a : ℝ} (ha : 0 < a) :
    g6Large a (-1, 1) < tildeFL a (-1, 1) := by
  have hlb := leftboundary ha (t₂ := 1) ⟨by norm_num, le_rfl⟩
  exact lt_of_le_of_ne hlb.1 fun h ↦ by
    rcases hlb.2.mp h with h1 | h2
    · norm_num at h1
    · norm_num at h2

/-- Strict inequality `g6Large a (t₁, t₂) < tildeFL a (t₁, t₂)` across the open horizontal
interior `(-1, 1) × [-1 / 2, 1 / 2]` of the critical region for `0 < a ≤ π²`. -/
theorem g6Large_lt_tildeFL_critical_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    g6Large a (t₁, t₂) < tildeFL a (t₁, t₂) := by
  have ht₁_c : t₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₂_c : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have h1 : 0 ≤ tangentApproxSix a (-1) (-1, t₂) := by
    rw [tangentApproxSix_self]
    exact sub_nonneg.mpr (leftboundary ha0 ht₂_c).1
  have h3 : 0 < tangentApproxSix a 1 (0, t₂) := by
    rw [← phiSix_apply]
    exact phiSix_pos_of_le_pi_sq ha0 ha ⟨ht₂.1, by linarith [ht₂.2]⟩
  have h2 : 0 ≤ tangentApproxSix a (-1) (0, t₂) :=
    h3.le.trans (philemma ha0 ht₂_c).le
  have h4 : 0 ≤ tangentApproxSix a 1 (1, t₂) := by
    rw [tangentApproxSix_self]
    exact sub_nonneg.mpr (rightboundary ha0 ht₂_c).1
  have hmin_nn : 0 ≤
      min (min (tangentApproxSix a (-1) (-1, t₂)) (tangentApproxSix a (-1) (0, t₂)))
        (min (tangentApproxSix a 1 (0, t₂)) (tangentApproxSix a 1 (1, t₂))) :=
    le_min (le_min h1 h2) (le_min h3.le h4)
  have hmax_nn : 0 ≤ max (tangentApproxSix a (-1) (t₁, t₂)) (tangentApproxSix a 1 (t₁, t₂)) :=
    hmin_nn.trans (linearAppLB ha0 (p := (t₁, t₂)) ht₁_c ht₂_c).1
  have hmax_lt : max (tangentApproxSix a (-1) (t₁, t₂)) (tangentApproxSix a 1 (t₁, t₂)) <
      tildeFL a (t₁, t₂) - g6Large a (t₁, t₂) :=
    max_lt
      (tangentApproxSix_lt_sub ha0 (s := -1) ⟨le_rfl, by norm_num⟩ (p := (t₁, t₂)) ht₁_c ht₂_c
        ht₁.1.ne')
      (tangentApproxSix_lt_sub ha0 (s := 1) ⟨by norm_num, le_rfl⟩ (p := (t₁, t₂)) ht₁_c ht₂_c
        ht₁.2.ne)
  linarith

/-- Full-square dominance and sharp three-node equality characterization of `g6Large a ≤ tildeFL a`
on `[-1, 1]²` for all `0 < a ≤ π²`. -/
theorem g6Large_le_tildeFL_small_a {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    g6Large a p ≤ tildeFL a p ∧
      (g6Large a p = tildeFL a p ↔
        p = (-1, -1) ∨ p = (1, -1 / 2) ∨ p = (-1, 1 / 2)) := by
  rcases p with ⟨t₁, t₂⟩
  obtain ⟨ht₁, ht₂⟩ := hp
  rcases le_or_gt t₂ (-1 / 2) with hlo | hgt_lo
  · have hlow := tildeFL_ge_g6Large_lower_strip ha0 (p := (t₁, t₂)) ⟨ht₁, ⟨ht₂.1, hlo⟩⟩
    refine ⟨hlow.1, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
    · rcases hlow.2.mp heq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases h with h1 | h2 | h3
      · exact hlow.2.mpr (Or.inl h1)
      · exact hlow.2.mpr (Or.inr h2)
      · rcases Prod.mk.inj h3 with ⟨_, rfl⟩; norm_num at hlo
  rcases le_or_gt (1 / 2) t₂ with hhi | hlt_hi
  · have hup := tildeFL_ge_g6Large_upper_strip ha0 (p := (t₁, t₂)) ⟨ht₁, ⟨hhi, ht₂.2⟩⟩
    refine ⟨hup.1, ⟨fun heq ↦ Or.inr (Or.inr (hup.2.mp heq)), fun h ↦ ?_⟩⟩
    rcases h with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; norm_num at hhi
    · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; norm_num at hhi
    · exact hup.2.mpr h3
  rcases eq_or_lt_of_le ht₁.1 with ht₁_m1 | ht₁_gt
  · subst ht₁_m1
    have hlb := leftboundary ha0 ht₂
    have hstrict : g6Large a (-1, t₂) < tildeFL a (-1, t₂) :=
      lt_of_le_of_ne hlb.1 fun h ↦ by
        rcases hlb.2.mp h with rfl | rfl <;> linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun h ↦ by
      rcases h with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; linarith
      · rcases Prod.mk.inj h2 with ⟨hbad, _⟩; norm_num at hbad
      · rcases Prod.mk.inj h3 with ⟨_, rfl⟩; linarith⟩⟩
  rcases eq_or_lt_of_le ht₁.2 with rfl | ht₁_lt
  · have hrb := rightboundary ha0 ht₂
    have hstrict : g6Large a (1, t₂) < tildeFL a (1, t₂) :=
      lt_of_le_of_ne hrb.1 fun h ↦ by
        have := hrb.2.mp h; linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun h ↦ by
      rcases h with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨hbad, _⟩; norm_num at hbad
      · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; linarith
      · rcases Prod.mk.inj h3 with ⟨hbad, _⟩; norm_num at hbad⟩⟩
  have hcrit := g6Large_lt_tildeFL_critical_small_a ha0 ha ⟨ht₁_gt, ht₁_lt⟩
    ⟨hgt_lo.le, hlt_hi.le⟩
  exact ⟨hcrit.le, ⟨fun heq ↦ absurd heq hcrit.ne, fun h ↦ by
    rcases h with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨rfl, _⟩; exact absurd rfl ht₁_gt.ne'
    · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact absurd rfl ht₁_lt.ne
    · rcases Prod.mk.inj h3 with ⟨rfl, _⟩; exact absurd rfl ht₁_gt.ne'⟩⟩

/-- Periodic energy optimality of any coset configuration `cfg` representing
`rotHexLattice ⧸ rectLatticeL` under `gaussianPeriodicPotential a rectLatticeL` for
`0 < a ≤ π²`. -/
theorem isOptimalConfig_sixPoint_of_le_pi_sq {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    {cfg : Fin 6 → EuclideanSpace ℝ (Fin 2)} (hcfg : IsCosetReps rectLatticeL rotHexLattice cfg) :
    IsOptimalConfig (gaussianPeriodicPotential a rectLatticeL) cfg := by
  obtain ⟨_, ha01, ha10, ha02, _⟩ := nonnegcoeff ha0
  exact isOptimalConfig_sixPoint_of_interpolant ha0 ha10.le ha01.le ha02.le ha02.le
    (fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [← g6Large_eq_monomial a (t₁, t₂)]
      exact (g6Large_le_tildeFL_small_a ha0 ha ⟨ht₁, ht₂⟩).1)
    (by rw [← g6Large_eq_monomial a (-1, -1)]; exact g6Large_eval_neg_one_neg_one ha0)
    (by rw [← g6Large_eq_monomial a (1, -1 / 2)]; exact g6Large_eval_one_neg_half ha0)
    (by rw [← g6Large_eq_monomial a (-1, 1 / 2)]; exact g6Large_eval_neg_one_half ha0) hcfg

/-- Periodic energy optimality of `omega6Star` under `gaussianPeriodicPotential a rectLatticeL` for
all `0 < a ≤ π²`. -/
theorem isOptimalConfig_omega6Star_of_le_pi_sq {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    IsOptimalConfig (gaussianPeriodicPotential a rectLatticeL) omega6Star :=
  isOptimalConfig_sixPoint_of_le_pi_sq ha0 ha isCosetReps_omega6Star

end

end Papers.arxiv_2307_15822
