module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.MechanicalCalc

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.FourPoint

/-!
# Parametric Reduction Inequalities for the $c \le a$ Regime

This module formalizes part (ii) of the $r$-elimination reduction
together with the entire $c \le a$ branch of part (i) (`\label{lmm:param:reduicLaLbscbLsc}`, and
`\label{lmm:xabc}`)
from Appendix B (`proof.tex`, lines 295–317 and 582–809) of Christof Schötz, *Quadruple
Inequalities: Between Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`), culminating in the
unified strengthened half-argument bound
`IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_le` for all $0 \le c \le a$, $0 \le b$,
and $s \in [-1, 1]$.

## Main declarations

* `IsZeroSmoothConvexConcaveDeriv.sub_sqrtComp_add_le_derivWithin`,
  `param_redu_two_source_counterexample`, `not_param_redu_two_source`.
* `IsZeroConvexConcaveDeriv.param_abs_half_le_of_sub_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_sub_le`.
* `IsZeroConvexConcaveDeriv.param_abs_half_le_of_two_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_two_mul_le`,
  `param_redu_lab_gsc_source_counterexample`, `not_param_redu_lab_gsc_source`.
* `IsZeroSmoothConvexConcaveDeriv.apply_add_add_sqrtComp_le`,
  `xabc_source_counterexample`, `not_xabc_source`.
* `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_le_add_of_mul_le_sub`,
  `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_mul_le_sub`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_mul_le_sub`,
  `param_redu_la_gb_sc_b_lsc_source_counterexample`,
  `not_param_redu_la_gb_sc_b_lsc_source`.
* `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_le`.

## Source correspondence

* `\label{lmm:param:firstreduction}` (ii), `\label{lmm:param:reduii}` (`proof.tex:89–93, 297–316`):
  `IsZeroSmoothConvexConcaveDeriv.sub_sqrtComp_add_le_derivWithin`,
  `param_redu_two_source_counterexample`, `not_param_redu_two_source`.
* `\label{lmm:param:reduicLaLbscbLsc}` (`proof.tex:586–650`):
  `IsZeroConvexConcaveDeriv.param_abs_half_le_of_sub_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_sub_le`.
* `\label{lmm:param:reduicLabGsc}` (`proof.tex:662–710`):
  `IsZeroConvexConcaveDeriv.param_abs_half_le_of_two_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_two_mul_le`,
  `param_redu_lab_gsc_source_counterexample`, `not_param_redu_lab_gsc_source`.
* `\label{lmm:xabc}` (`proof.tex:772–805`):
  `IsZeroSmoothConvexConcaveDeriv.apply_add_add_sqrtComp_le`,
  `xabc_source_counterexample`, `not_xabc_source`.
* `\label{lmm:param:reduicLaGbscbLsc}` (`proof.tex:714–770`):
  `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_le_add_of_mul_le_sub`,
  `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_mul_le_sub`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_mul_le_sub`,
  `param_redu_la_gb_sc_b_lsc_source_counterexample`,
  `not_param_redu_la_gb_sc_b_lsc_source`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_le`.

## Formalization Notes

* `\label{lmm:param:firstreduction}` (ii) and `\label{lmm:param:reduii}`
  (`proof.tex`, lines 91, 259, and 301): lines 91 and 301 write
  `-\tau_{\sqrt{}}((a - b)^2 - 4bc) + \tau_{\sqrt{}}(b + c)` (and line 259 writes
  `+\tau_{\sqrt{}}(c + b)`), whereas `\label{lmm:maxlhs}` (ii) (`proof.tex`, lines 176 and 222) and
  the proof of `\label{lmm:param:reduii}` (`proof.tex`, lines 308–315) define and establish
  `f(a, b, c) := \tau(a) - \tau(c) - \tau_{\sqrt{}}((a - b)^2 + 4cb) + \tau(c + b) -
  2b\tau'(a - c) \le f(a, 0, c) = 0`. The verbatim display in lines 91 and 301 can fail under all
  standing and local hypotheses with strictly positive radicands (witnessed by
  `param_redu_two_source_counterexample` at $\tau(x) = x^2$, $a = 5$, $b = 1$, $c = 2$, where
  $(a - b)^2 - 4bc = 8 > 0$ and $b + c = 3 > 0$, yet $16 > 12$; negated universally in
  `not_param_redu_two_source`). Formalized in the form proved in lines 308–315 as
  `IsZeroSmoothConvexConcaveDeriv.sub_sqrtComp_add_le_derivWithin`.
* `\label{lmm:param:reduicLabGsc}` (`proof.tex`, lines 667–669 and
  687): the lemma display writes `\tau(c^2 - 2scb + b^2)` instead of
  `\tau_{\sqrt{}}(c^2 - 2scb + b^2)` (compare line 678) and omits the factor `b` on the right-hand
  side, writing `2\tau'((a - sc)/2)` instead of `2b\tau'((a - sc)/2)` (compare lines 691 and 707).
  The verbatim display can fail under all standing and local hypotheses (witnessed by
  `param_redu_lab_gsc_source_counterexample` at $\tau = \mathrm{id}$, $a = 10$, $b = 10$,
  $c = 1$, $s = 0$, where $110 > 2$; negated universally in `not_param_redu_lab_gsc_source`).
  Restoring `\tau_{\sqrt{}}` and the factor `b` yields
  `IsZeroConvexConcaveDeriv.param_abs_half_le_of_two_mul_le` and
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_two_mul_le`.
* `\label{lmm:xabc}` (`proof.tex`, line 778): the lemma display
  writes `\tau_{\sqrt{}}(x)` on the right-hand side instead of `\tau(x)` as defined in `f(x, b, c)`
  in the proof (`proof.tex`, line 786) and used at $x = sc$ in `\label{lmm:param:reduicLaGbscbLsc}`
  (`proof.tex`, lines 734 and 764). The verbatim display with `\tau_{\sqrt{}}(x)` can fail under all
  standing and local hypotheses with strictly positive radicands (witnessed by
  `xabc_source_counterexample` at $\tau(t) = t^2$, $x = 2$, $b = 1$, $c = 3$, where
  $c^2 - 2xb + b^2 = 6 > 0$ and $15 > 13$; negated universally in `not_xabc_source`).
  Restoring `\tau(x)` yields `IsZeroSmoothConvexConcaveDeriv.apply_add_add_sqrtComp_le`.
* `\label{lmm:param:reduicLaGbscbLsc}` (`proof.tex`, lines 714–770):
  although the subsection heading (`proof.tex`, line 714) states the regime $a \ge c$, $b \le 2sc$,
  $sc \le a - b$, the lemma hypothesis line (`proof.tex`, lines 720–721) omits $a \ge c$, and line
  764 invokes `\label{lmm:xabc}` at $x = sc$ (which requires $c \le sc + b$). Without $c \le a$ (or
  $c \le sc + b$), the verbatim inequality in lines 718–726 can fail under all stated hypotheses
  (witnessed by `param_redu_la_gb_sc_b_lsc_source_counterexample` on
  $\tau = \mathrm{pseudoHuberLoss}\,12 \in \mathcal{S}_0^\infty$ at $a = 45$, $b = 10$, $c = 1000$,
  $s = 35 / 1000$, where $b / 2 = 5 \le sc = 35 \le a - b = 35$, yet the left-hand side exceeds
  $109$ while the right-hand side equals $1200 / 13$; negated universally in
  `not_param_redu_la_gb_sc_b_lsc_source`). Restoring the subsection hypothesis $c \le a$ and
  reducing $x = a - b$ to $\max(sc, c - b)$ yields
  `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_mul_le_sub` and
  `IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_mul_le_sub` (alongside
  `IsZeroSmoothConvexConcaveDeriv.param_half_le_of_le_add_of_mul_le_sub` under $c \le sc + b$).
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Private calculus helpers -/

private lemma hasDerivAt_derivWithin_Ici {τ : ℝ → ℝ} (hτ : IsSmoothConvexConcaveDeriv 2 τ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (derivWithin τ (Set.Ici 0)) (iteratedDerivWithin 2 τ (Set.Ici 0) x) x := by
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  have hda : DifferentiableAt ℝ (derivWithin τ (Set.Ici 0)) x :=
    (hdiff1 x hx.le).differentiableAt (Ici_mem_nhds hx)
  have h := hda.hasDerivAt
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h
  have hi2 : iteratedDerivWithin 2 τ (Set.Ici 0) x =
      derivWithin (derivWithin τ (Set.Ici 0)) (Set.Ici 0) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [hi2]

private lemma continuousOn_deriv_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) :
    ContinuousOn (deriv (sqrtComp τ)) (Set.Ioi 0) := by
  have hc : ContinuousOn (derivWithin (sqrtComp τ) (Set.Ioi 0)) (Set.Ioi 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn_two_sqrtComp.continuousOn_iteratedDerivWithin (m := 1) (by norm_num)
        isOpen_Ioi.uniqueDiffOn
  exact hc.congr fun z hz ↦ (derivWithin_of_mem_nhds (Ioi_mem_nhds hz)).symm

private lemma hasDerivAt_deriv_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (sqrtComp τ)) (iteratedDeriv 2 (sqrtComp τ) x) x := by
  have hdwa : DifferentiableWithinAt ℝ (derivWithin (sqrtComp τ) (Set.Ioi 0)) (Set.Ioi 0) x := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn_two_sqrtComp.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        isOpen_Ioi.uniqueDiffOn x hx
  have hda : DifferentiableAt ℝ (deriv (sqrtComp τ)) x := by
    refine (hdwa.differentiableAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (derivWithin_of_mem_nhds (Ioi_mem_nhds hz)).symm
  have hi2 : iteratedDeriv 2 (sqrtComp τ) x = deriv (deriv (sqrtComp τ)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi2]
  exact hda.hasDerivAt

private lemma hasDerivAt_apply_add_const {τ : ℝ → ℝ} (hcc : IsConvexConcaveDeriv τ)
    {s b : ℝ} (hsb : 0 < s + b) :
    HasDerivAt (fun u ↦ τ (u + b)) (derivWithin τ (Set.Ici 0) (s + b)) s := by
  rw [hcc.derivWithin_eq_deriv hsb]
  have hlin : HasDerivAt (fun u : ℝ ↦ u + b) 1 s := by
    simpa only [id_eq, add_zero] using (hasDerivAt_id s).add_const b
  simpa only [Function.comp_def, mul_one] using (hcc.differentiableAt hsb).hasDerivAt.comp s hlin

private lemma hasDerivAt_quad_sub (b c s : ℝ) :
    HasDerivAt (fun u ↦ c ^ 2 - 2 * u * b + b ^ 2) (-2 * b) s := by
  have h2u : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 2
  exact (((hasDerivAt_const s (c ^ 2)).sub (h2u.mul_const b)).add_const (b ^ 2)).congr_deriv
    (by ring)

/-! ### Part (ii) of the first reduction (`c ≤ a`) -/

private lemma add_sub_apply_abs_le_two_mul_derivWithin {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    τ a + τ b - τ |a - b| ≤ 2 * b * derivWithin τ (Set.Ici 0) a := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hda_nn : 0 ≤ derivWithin τ (Set.Ici 0) a := hcc.derivWithin_nonneg ha
  rcases le_or_gt b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 := hcc.sub_le_sub_mul_derivWithin_midpoint (sub_nonneg.mpr hba)
      (by linarith : a - b ≤ a)
    have h2 := hcc.sub_le_sub_mul_derivWithin_midpoint le_rfl hb
    rw [hτ.map_zero, sub_zero, sub_zero, add_zero] at h2
    have hm1 := hcc.monotoneOn_derivWithin (show 0 ≤ (a + (a - b)) / 2 by linarith) ha (by linarith)
    have hm2 := hcc.monotoneOn_derivWithin (div_nonneg hb zero_le_two) ha (by linarith)
    have hp1 := mul_le_mul_of_nonneg_left hm1 hb
    have hp2 := mul_le_mul_of_nonneg_left hm2 hb
    linarith
  · rw [abs_of_neg (by linarith : a - b < 0), neg_sub]
    have h1 := hcc.sub_le_sub_mul_derivWithin_midpoint le_rfl ha
    rw [hτ.map_zero, sub_zero, sub_zero, add_zero] at h1
    have hm1 := hcc.monotoneOn_derivWithin (div_nonneg ha zero_le_two) ha (by linarith)
    have hp1 : a * derivWithin τ (Set.Ici 0) (a / 2) ≤ b * derivWithin τ (Set.Ici 0) a :=
      (mul_le_mul_of_nonneg_left hm1 ha).trans (mul_le_mul_of_nonneg_right hab.le hda_nn)
    have h2 := hcc.sub_le_sub_mul_derivWithin_midpoint (sub_nonneg.mpr hab.le)
      (by linarith : b - a ≤ b)
    have hp2 : (b - (b - a)) * derivWithin τ (Set.Ici 0) ((b + (b - a)) / 2) ≤
        b * derivWithin τ (Set.Ici 0) a := by
      rw [show b - (b - a) = a by ring]
      rcases le_total ((b + (b - a)) / 2) a with hle | hge
      · have hm2 := hcc.monotoneOn_derivWithin (show 0 ≤ (b + (b - a)) / 2 by linarith) ha hle
        exact (mul_le_mul_of_nonneg_left hm2 ha).trans (mul_le_mul_of_nonneg_right hab.le hda_nn)
      · exact (hcc.mul_derivWithin_le_mul_derivWithin ha hge).trans
          (mul_le_mul_of_nonneg_right (by linarith) hda_nn)
    linarith

/-- Repaired second branch of the $r$-elimination reduction: for `τ ∈ S_0^3` and `a, b, c ≥ 0`
with `c ≤ a`,
`τ a - τ c - sqrtComp τ ((a - b) ^ 2 + 4 * c * b) + τ (c + b) ≤
  2 * b * derivWithin τ (Set.Ici 0) (a - c)`. -/
theorem IsZeroSmoothConvexConcaveDeriv.sub_sqrtComp_add_le_derivWithin {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a) :
    τ a - τ c - sqrtComp τ ((a - b) ^ 2 + 4 * c * b) + τ (c + b) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - c) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [hτ.map_zero, sub_zero, mul_zero, zero_mul, add_zero, zero_add, sqrtComp_sq]
    linarith [add_sub_apply_abs_le_two_mul_derivWithin hzc ha hb]
  · let f : ℝ → ℝ := fun t ↦
      τ a - τ c - sqrtComp τ ((a - t) ^ 2 + 4 * c * t) + τ (c + t) -
        2 * t * derivWithin τ (Set.Ici 0) (a - c)
    have hq_cont : ContinuousOn (fun t ↦ (a - t) ^ 2 + 4 * c * t) (Set.Icc 0 b) :=
      ((continuousOn_const.sub continuousOn_id).pow 2).add
        (continuousOn_const.mul continuousOn_id)
    have hf_cont : ContinuousOn f (Set.Icc 0 b) :=
      (((continuousOn_const.sub (hzc.continuousOn_sqrtComp.comp hq_cont fun t ht ↦
        add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ht.1))).add
        (hcc.continuousOn.comp (continuousOn_const.add continuousOn_id) fun t ht ↦
          add_nonneg hc_pos.le ht.1)).sub
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
    let f' : ℝ → ℝ := fun t ↦
      -2 * (t + 2 * c - a) * deriv (sqrtComp τ) ((a - t) ^ 2 + 4 * c * t) +
        derivWithin τ (Set.Ici 0) (c + t) - 2 * derivWithin τ (Set.Ici 0) (a - c)
    have hanti : AntitoneOn f (Set.Icc 0 b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) hf_cont (f' := f') ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := ht.1
        have hq_pos : 0 < (a - t) ^ 2 + 4 * c * t :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
        have hhd_q : HasDerivAt (fun s ↦ (a - s) ^ 2 + 4 * c * s)
            (2 * (t + 2 * c - a)) t := by
          have hsub : HasDerivAt (fun s ↦ a - s) (-1) t := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using
              (hasDerivAt_const t a).sub (hasDerivAt_id t)
          have h2 : HasDerivAt (fun s ↦ 4 * c * s) (4 * c) t := by
            simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 * c)
          exact (((hasDerivAt_pow 2 (a - t)).comp t hsub).add h2).congr_deriv (by ring)
        have hhd_sq : HasDerivAt (fun s ↦ sqrtComp τ ((a - s) ^ 2 + 4 * c * s))
            (2 * (t + 2 * c - a) * deriv (sqrtComp τ) ((a - t) ^ 2 + 4 * c * t)) t :=
          ((hzc.differentiableAt_sqrtComp hq_pos).hasDerivAt.comp t hhd_q).congr_deriv (by ring)
        have hhd_ct : HasDerivAt (fun s ↦ τ (c + s))
            (derivWithin τ (Set.Ici 0) (c + t)) t := by
          rw [add_comm c t]
          exact (hasDerivAt_apply_add_const hcc (s := t) (b := c)
            (by positivity)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ congrArg τ (add_comm c u))
        have hhd_lin : HasDerivAt (fun s ↦ 2 * s * derivWithin τ (Set.Ici 0) (a - c))
            (2 * derivWithin τ (Set.Ici 0) (a - c)) t := by
          have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
            simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
          exact h2s.mul_const (derivWithin τ (Set.Ici 0) (a - c))
        exact (((((hasDerivAt_const t (τ a - τ c)).sub hhd_sq).add hhd_ct).sub hhd_lin).congr_deriv
          (by dsimp only [f']; ring)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        dsimp only [f']
        rcases le_total 0 (a - t - 2 * c) with hge | hle
        · linarith [mech_one hτ ha ht.1.le hc_pos.le hca hge]
        · exact mech_two hτ ha ht.1.le hc_pos.le hca hle
    have hle := hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [sub_zero, mul_zero, add_zero, add_zero, mul_zero, zero_mul, sub_zero,
        sqrtComp_sq_of_nonneg τ ha]
      ring
    rw [hf0] at hle
    dsimp only [f] at hle
    linarith

/-- Explicit counterexample to the unadjusted inequality with `(a - b) ^ 2 - 4 * b * c` and
`sqrtComp τ (b + c)`: for `τ(x) = x ^ 2`, `a = 5`, `b = 1`, and `c = 2`, both square-root
arguments `(5 - 1) ^ 2 - 4 * 1 * 2 = 8` and `1 + 2 = 3` are strictly positive and `c ≤ a`, yet the
left-hand side equals `16` while the right-hand side equals `12`. -/
theorem param_redu_two_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ x ^ 2) ∧
      (0 : ℝ) ≤ 5 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5 ∧
      (0 : ℝ) < (5 - 1) ^ 2 - 4 * 1 * 2 ∧ (0 : ℝ) < 1 + 2 ∧
      (5 : ℝ) ^ 2 - (2 : ℝ) ^ 2 -
          sqrtComp (fun x : ℝ ↦ x ^ 2) ((5 - 1) ^ 2 - 4 * 1 * 2) +
          sqrtComp (fun x : ℝ ↦ x ^ 2) (1 + 2) >
        2 * 1 * derivWithin (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) (5 - 2) := by
  have hsq : IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ x ^ 2) :=
    isZeroSmoothConvexConcaveDeriv_sq
  have hd3 : derivWithin (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) (5 - 2) = 6 := by
    have h := ((hasDerivAt_pow 2 (3 : ℝ)).congr_deriv (by norm_num : 2 * (3 : ℝ) ^ (2 - 1) = 6))
    rw [show (5 - 2 : ℝ) = 3 by norm_num]
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 3 (by norm_num))
  refine ⟨hsq, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sqrtComp_apply, sqrtComp_apply, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), hd3]
  norm_num

/-- Negation of the universal statement with `(a - b) ^ 2 - 4 * b * c` and
`sqrtComp τ (b + c)`. -/
theorem not_param_redu_two_source :
    ¬ ∀ (τ : ℝ → ℝ) (a b c : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ a →
        τ a - τ c - sqrtComp τ ((a - b) ^ 2 - 4 * b * c) + sqrtComp τ (b + c) ≤
          2 * b * derivWithin τ (Set.Ici 0) (a - c) := by
  intro hforall
  obtain ⟨hsq, ha, hb, hc, hca, _, _, hgt⟩ := param_redu_two_source_counterexample
  have hle := hforall (fun x : ℝ ↦ x ^ 2) 5 1 2 (hsq.of_le (by norm_num)) ha hb hc hca
  linarith

/-! ### Strengthened half-argument bound for `b / 2 ≤ s * c`, `a - b ≤ s * c`, `c ≤ a` -/

/-- Strengthened half-argument parametric bound on $\mathcal{S}_0$ when `b / 2 ≤ s * c`,
`a - b ≤ s * c`, and `c ≤ a`:
`τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
  2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem IsZeroConvexConcaveDeriv.param_abs_half_le_of_sub_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : b / 2 ≤ s * c) (habsc : a - b ≤ s * c) (hca : c ≤ a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  let x₁p : ℝ := a ^ 2
  let x₂p : ℝ := c ^ 2 - 2 * s * c * b + b ^ 2
  let x₁m : ℝ := c ^ 2
  let x₂m : ℝ := (a - b) ^ 2
  have hasc_nn : 0 ≤ a - s * c := by nlinarith [hs.2]
  have hasc_le_b : a - s * c ≤ b := by linarith
  have hx₁m_nn : 0 ≤ x₁m := sq_nonneg c
  have hx₂m_nn : 0 ≤ x₂m := sq_nonneg (a - b)
  have hx₂p_nn : 0 ≤ x₂p := by
    have hrem : 0 ≤ 2 * (1 - s) * c * b :=
      mul_nonneg (mul_nonneg (by linarith [hs.2]) hc) hb
    dsimp only [x₂p]
    nlinarith [sq_nonneg (c - b)]
  have hx₁m_le : x₁m ≤ x₁p := by
    dsimp only [x₁m, x₁p]
    exact pow_le_pow_left₀ hc hca 2
  have hx₂m_le : x₂m ≤ x₁p := by
    have hb2a : b ≤ 2 * a := by nlinarith [hs.2]
    have hrem : 0 ≤ b * (2 * a - b) := mul_nonneg hb (by linarith)
    dsimp only [x₂m, x₁p]
    linarith
  have hord : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ x₁p → u + v = x₁m + x₂m →
      sqrtComp τ x₁p - sqrtComp τ u - sqrtComp τ v + sqrtComp τ x₂p ≤
        2 * sqrtComp τ (b * (a - s * c)) := by
    intro u v hu huv hv hsum
    rcases le_total u x₂p with hux | hxu
    · have hf1 := hτ.sqrtComp_four_sub_le_two_mul (hu.trans huv) hv hu hux
      have hid : (x₁p - v + x₂p - u) / 2 = b * (a - s * c) := by
        dsimp only [x₁p, x₂p, x₁m, x₂m] at hsum ⊢; linarith
      rw [hid] at hf1; linarith
    · have hf2 := hτ.sqrtComp_four_sub_le hx₂p_nn hxu huv hv
        (by dsimp only [x₁p, x₂p, x₁m, x₂m] at hsum ⊢; nlinarith [mul_nonneg hb hasc_nn])
      have hid : x₁p - v - u + x₂p = 2 * (b * (a - s * c)) := by
        dsimp only [x₁p, x₂p, x₁m, x₂m] at hsum ⊢; linarith
      rw [hid] at hf2
      have hs0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
      have hsub := apply_add_le_of_concaveOn hτ.concaveOn_sqrtComp hs0
        (mul_nonneg hb hasc_nn) (mul_nonneg hb hasc_nn)
      rw [← two_mul] at hsub; linarith
  have hmerge : sqrtComp τ x₁p - sqrtComp τ x₁m - sqrtComp τ x₂m + sqrtComp τ x₂p ≤
      2 * sqrtComp τ (b * (a - s * c)) := by
    rcases le_total x₁m x₂m with h12 | h21
    · exact hord hx₁m_nn h12 hx₂m_le rfl
    · linarith [hord hx₂m_nn h21 hx₁m_le (add_comm x₂m x₁m)]
  have hd := hτ.sqrtComp_mul_le_mul_derivWithin_half hasc_nn hasc_le_b
  rw [← sqrtComp_sq_of_nonneg τ ha, ← sqrtComp_sq_of_nonneg τ hc, ← sqrtComp_sq τ (a - b)]
  dsimp only [x₁p, x₁m, x₂m, x₂p] at hmerge
  linarith

/-- Strengthened half-argument parametric bound on $\mathcal{S}_0^3$ when `b / 2 ≤ s * c`,
`a - b ≤ s * c`, and `c ≤ a`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_sub_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : b / 2 ≤ s * c) (habsc : a - b ≤ s * c) (hca : c ≤ a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) :=
  hτ.isZeroConvexConcaveDeriv.param_abs_half_le_of_sub_le ha hb hc hs hbsc habsc hca

/-! ### Strengthened half-argument bound for `2 * (s * c) ≤ b` and `s * c ≤ a` -/

/-- Repaired strengthened half-argument parametric bound on $\mathcal{S}_0$ when `2 * (s * c) ≤ b`
and `s * c ≤ a`:
`τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
  2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem IsZeroConvexConcaveDeriv.param_abs_half_le_of_two_mul_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : 2 * (s * c) ≤ b) (hsca : s * c ≤ a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  let u : ℝ := b * (b - 2 * (s * c))
  have hu_nn : 0 ≤ u := mul_nonneg hb (sub_nonneg.mpr hbsc)
  have hsc_sq_le : (s * c) ^ 2 ≤ c ^ 2 := by
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg c]
  have hshift : -sqrtComp τ (c ^ 2) + sqrtComp τ (c ^ 2 + u) ≤
      -sqrtComp τ ((s * c) ^ 2) + sqrtComp τ ((s * c) ^ 2 + u) := by
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.concaveOn_sqrtComp.neg
      (a := c ^ 2) (b := (s * c) ^ 2 + u) (c := (s * c) ^ 2) (d := c ^ 2 + u)
      (sq_nonneg (s * c)) (add_nonneg (sq_nonneg c) hu_nn) hsc_sq_le
      (le_add_of_nonneg_right hu_nn) (by ring)
    simp only [Pi.neg_apply] at h4
    linarith
  have hcu : c ^ 2 + u = c ^ 2 - 2 * s * c * b + b ^ 2 := by dsimp only [u]; ring
  have hscu : (s * c) ^ 2 + u = (s * c - b) ^ 2 := by dsimp only [u]; ring
  rw [hcu, hscu, sqrtComp_sq_of_nonneg τ hc, sqrtComp_sq τ (s * c),
    sqrtComp_sq τ (s * c - b)] at hshift
  have hmerg := hτ.apply_abs_four_sub_le hb a (s * c)
  rw [abs_of_nonneg ha] at hmerg
  have hasc_nn : 0 ≤ (a - s * c) / 2 := div_nonneg (sub_nonneg.mpr hsca) zero_le_two
  have hb2_nn : 0 ≤ b / 2 := div_nonneg hb zero_le_two
  by_cases hlt : s * c < a
  · simp only [hlt, ↓reduceIte] at hmerg
    have hdiff := hcc.apply_add_sub_apply_abs_sub_le hasc_nn hb2_nn
    have hadd_eq : (a - s * c) / 2 + b / 2 = (a - s * c + b) / 2 := by ring
    have hsub_eq : |(a - s * c) / 2 - b / 2| = |a - s * c - b| / 2 := by
      rw [show (a - s * c) / 2 - b / 2 = (a - s * c - b) / 2 by ring, abs_div]
      norm_num
    rw [hadd_eq, hsub_eq] at hdiff
    have hbal : 2 * min ((a - s * c) / 2) (b / 2) *
        derivWithin τ (Set.Ici 0) (max ((a - s * c) / 2) (b / 2)) ≤
        b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
      rcases le_total ((a - s * c) / 2) (b / 2) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
        have hm := hcc.mul_derivWithin_le_mul_derivWithin hasc_nn hle
        linarith
      · rw [min_eq_right hge, max_eq_left hge]
        linarith
    linarith
  · simp only [hlt, ↓reduceIte] at hmerg
    have hd_nn : 0 ≤ 2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) :=
      mul_nonneg (by positivity) (hcc.derivWithin_nonneg hasc_nn)
    linarith

/-- Repaired strengthened half-argument parametric bound on $\mathcal{S}_0^3$ when
`2 * (s * c) ≤ b` and `s * c ≤ a`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_two_mul_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : 2 * (s * c) ≤ b) (hsca : s * c ≤ a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) :=
  hτ.isZeroConvexConcaveDeriv.param_abs_half_le_of_two_mul_le ha hb hc hs hbsc hsca

/-- Explicit counterexample to the unadjusted inequality writing `τ (c ^ 2 - 2 * s * c * b + b ^ 2)`
and omitting the factor `b` on `2 * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`: for `τ = id`,
`a = 10`, `b = 10`, `c = 1`, and `s = 0` (satisfying `c ≤ a`, `2 * (s * c) ≤ b`, and `s * c ≤ a`),
the left-hand side equals `110` while the right-hand side equals `2`. -/
theorem param_redu_lab_gsc_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (id : ℝ → ℝ) ∧
      (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 10 ∧
      (0 : ℝ) ∈ Set.Icc (-1) 1 ∧ 2 * ((0 : ℝ) * 1) ≤ 10 ∧ (0 : ℝ) * 1 ≤ 10 ∧
      (id : ℝ → ℝ) 10 - (id : ℝ → ℝ) 1 - (id : ℝ → ℝ) |(10 : ℝ) - 10| +
          (id : ℝ → ℝ) (1 ^ 2 - 2 * 0 * 1 * 10 + 10 ^ 2) >
        2 * derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((10 - 0 * 1) / 2) := by
  have hid : IsZeroSmoothConvexConcaveDeriv ⊤ (id : ℝ → ℝ) := isZeroSmoothConvexConcaveDeriv_id
  have hd5 : derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((10 - 0 * 1) / 2) = 1 :=
    (hasDerivWithinAt_id ((10 - 0 * 1 : ℝ) / 2) (Set.Ici 0)).derivWithin
      (uniqueDiffOn_Ici 0 _ (by norm_num))
  refine ⟨hid, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ?_⟩
  rw [hd5]
  norm_num

/-- Negation of the universal statement with `τ (c ^ 2 - 2 * s * c * b + b ^ 2)` and
`2 * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem not_param_redu_lab_gsc_source :
    ¬ ∀ (τ : ℝ → ℝ) (a b c s : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ a → 0 ≤ b → 0 ≤ c → s ∈ Set.Icc (-1) 1 →
        2 * (s * c) ≤ b → s * c ≤ a →
        τ a - τ c - τ |a - b| + τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
          2 * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  intro hforall
  obtain ⟨hid, ha, hb, hc, _, hs, hbsc, hsca, hgt⟩ := param_redu_lab_gsc_source_counterexample
  have hle := hforall id 10 10 1 0 (hid.of_le (by norm_num)) ha hb hc hs hbsc hsca
  linarith

/-! ### Three-variable auxiliary bound -/

private lemma xabc_val_at_max_nonpos {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let xmin : ℝ := max (b / 2) (c - b)
    τ (xmin + b) + sqrtComp τ (c ^ 2 - 2 * xmin * b + b ^ 2) - τ c - τ xmin - 2 * τ b ≤ 0 := by
  intro xmin
  rcases le_total (b / 2) (c - b) with hcb | hbc
  · rw [show xmin = c - b from max_eq_right hcb, show c - b + b = c by ring,
      show c ^ 2 - 2 * (c - b) * b + b ^ 2 = (c - b) ^ 2 + 2 * b ^ 2 by ring]
    linarith [mech_eleven hτ hb (by linarith : b ≤ c)]
  · rw [show xmin = b / 2 from max_eq_left hbc, show b / 2 + b = 3 / 2 * b by ring,
      show c ^ 2 - 2 * (b / 2) * b + b ^ 2 = c ^ 2 by ring, show b / 2 = 1 / 2 * b by ring,
      sqrtComp_sq_of_nonneg τ hc]
    linarith [mech_thirteen hτ hb]

private lemma xabc_deriv_at_max_nonpos {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    let xmin : ℝ := max (b / 2) (c - b)
    derivWithin τ (Set.Ici 0) (xmin + b) - derivWithin τ (Set.Ici 0) xmin -
      2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * xmin * b + b ^ 2) ≤ 0 := by
  intro xmin
  rcases le_total (b / 2) (c - b) with hcb | hbc
  · rw [show xmin = c - b from max_eq_right hcb, show c - b + b = c by ring]
    exact mech_ten hτ hb hc.le (by linarith)
  · rw [show xmin = b / 2 from max_eq_left hbc, show b / 2 + b = 3 / 2 * b by ring,
      show b / 2 = 1 / 2 * b by ring, show c ^ 2 - 2 * (1 / 2 * b) * b + b ^ 2 = c ^ 2 by ring]
    exact mech_twelve hτ hb hc (by linarith)

private lemma xabc_deriv_nonpos_of_lt {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c t₀ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ht₀_lo : max (b / 2) (c - b) < t₀) (ht₀_hi : t₀ < c) :
    derivWithin τ (Set.Ici 0) (t₀ + b) - derivWithin τ (Set.Ici 0) t₀ -
      2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * t₀ * b + b ^ 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzs2 : IsZeroSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hzs2.isSmoothConvexConcaveDeriv
  let xmin : ℝ := max (b / 2) (c - b)
  have hxmin_pos : 0 < xmin := lt_of_lt_of_le (half_pos hb) (le_max_left _ _)
  let g : ℝ → ℝ := fun s ↦
    derivWithin τ (Set.Ici 0) (s + b) - derivWithin τ (Set.Ici 0) s -
      2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * s * b + b ^ 2)
  have hq_pos : ∀ s ≤ t₀, 0 < c ^ 2 - 2 * s * b + b ^ 2 := by
    intro s hs
    have hid : c ^ 2 - 2 * s * b + b ^ 2 = (c - b) ^ 2 + 2 * b * (c - s) := by ring
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (by linarith))
  have hg_cont : ContinuousOn g (Set.Icc xmin t₀) := by
    have hq_c : ContinuousOn (fun s ↦ c ^ 2 - 2 * s * b + b ^ 2) (Set.Icc xmin t₀) :=
      (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
        continuousOn_const
    refine ((hcc.continuousOn_derivWithin.comp (continuousOn_id.add continuousOn_const)
      fun s hs ↦ show 0 ≤ s + b by linarith [hs.1, hxmin_pos]).sub
      (hcc.continuousOn_derivWithin.mono fun s hs ↦ show 0 ≤ s by linarith [hs.1, hxmin_pos])).sub
      (continuousOn_const.mul
        ((continuousOn_deriv_sqrtComp hzs2).comp hq_c fun s hs ↦ hq_pos s hs.2))
  let g' : ℝ → ℝ := fun s ↦
    iteratedDerivWithin 2 τ (Set.Ici 0) (s + b) - iteratedDerivWithin 2 τ (Set.Ici 0) s +
      4 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * s * b + b ^ 2)
  have hanti : AntitoneOn g (Set.Icc xmin t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc xmin t₀) hg_cont (f' := g') ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := hxmin_pos.trans hs.1
      have hsb_pos : 0 < s + b := by positivity
      have hqs_pos : 0 < c ^ 2 - 2 * s * b + b ^ 2 := hq_pos s hs.2.le
      have hhd1 : HasDerivAt (fun u ↦ derivWithin τ (Set.Ici 0) (u + b))
          (iteratedDerivWithin 2 τ (Set.Ici 0) (s + b)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ u + b) 1 s := by
          simpa only [id_eq, add_zero] using (hasDerivAt_id s).add_const b
        simpa only [Function.comp_def, mul_one] using
          (hasDerivAt_derivWithin_Ici hs2 hsb_pos).comp s hlin
      have hhd2 := hasDerivAt_derivWithin_Ici hs2 hs_pos
      have hhd3 : HasDerivAt (fun u ↦ 2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * u * b + b ^ 2))
          (-4 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * s * b + b ^ 2)) s :=
        (((hasDerivAt_deriv_sqrtComp hzs2 hqs_pos).comp s (hasDerivAt_quad_sub b c s)).const_mul
          (2 * b)).congr_deriv (by ring)
      exact (((hhd1.sub hhd2).sub hhd3).congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mech_fourteen hτ (hxmin_pos.trans hs.1).le hb.le (hs.2.trans ht₀_hi).le
  have hle := hanti ⟨le_rfl, ht₀_lo.le⟩ ⟨ht₀_lo.le, le_rfl⟩ ht₀_lo.le
  have hxmin_le := xabc_deriv_at_max_nonpos hτ hb.le hc
  dsimp only [g, xmin] at hle
  linarith

/-- Repaired three-variable auxiliary inequality: for `τ ∈ S_0^3` and `x, b, c ≥ 0` with
`b ≤ 2 * x`, `c ≤ x + b`, and `x ≤ c`,
`τ (x + b) + sqrtComp τ (c ^ 2 - 2 * x * b + b ^ 2) ≤ τ c + τ x + 2 * τ b`. -/
theorem IsZeroSmoothConvexConcaveDeriv.apply_add_add_sqrtComp_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {x b c : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbx : b ≤ 2 * x) (hcxb : c ≤ x + b) (hxc : x ≤ c) :
    τ (x + b) + sqrtComp τ (c ^ 2 - 2 * x * b + b ^ 2) ≤ τ c + τ x + 2 * τ b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hxc_eq : x = c := by linarith
    subst hxc_eq
    rw [add_zero, mul_zero, sub_zero, sq (0 : ℝ), mul_zero, add_zero,
      sqrtComp_sq_of_nonneg τ hx, hτ.map_zero, mul_zero, add_zero]
  · have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
    have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
    have hc_pos : 0 < c := by linarith
    let xmin : ℝ := max (b / 2) (c - b)
    have hxmin_pos : 0 < xmin := lt_of_lt_of_le (half_pos hb_pos) (le_max_left _ _)
    have hxmin_le_x : xmin ≤ x := max_le (by linarith) (by linarith)
    let f : ℝ → ℝ := fun s ↦
      τ (s + b) + sqrtComp τ (c ^ 2 - 2 * s * b + b ^ 2) - τ c - τ s - 2 * τ b
    have hf_xmin : f xmin ≤ 0 := xabc_val_at_max_nonpos hτ hb_pos.le hc
    rcases hxmin_le_x.eq_or_lt with heq | hlt
    · rw [heq] at hf_xmin
      dsimp only [f] at hf_xmin
      linarith
    · have hf_cont : ContinuousOn f (Set.Icc xmin x) := by
        have hq_c : ContinuousOn (fun s ↦ c ^ 2 - 2 * s * b + b ^ 2) (Set.Icc xmin x) :=
          (continuousOn_const.sub
            ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
            continuousOn_const
        refine ((((hcc.continuousOn.comp (continuousOn_id.add continuousOn_const)
          fun s (hs : s ∈ Set.Icc xmin x) ↦
            show 0 ≤ s + b from add_nonneg (hxmin_pos.le.trans hs.1) hb_pos.le).add
          (hzc.continuousOn_sqrtComp.comp hq_c fun s hs ↦ ?_)).sub continuousOn_const).sub
          (hcc.continuousOn.mono fun s hs ↦ hxmin_pos.le.trans hs.1)).sub
          continuousOn_const
        change 0 ≤ c ^ 2 - 2 * s * b + b ^ 2
        rw [show c ^ 2 - 2 * s * b + b ^ 2 = (c - b) ^ 2 + 2 * b * (c - s) by ring]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr (hs.2.trans hxc)))
      let f' : ℝ → ℝ := fun s ↦
        derivWithin τ (Set.Ici 0) (s + b) - derivWithin τ (Set.Ici 0) s -
          2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * s * b + b ^ 2)
      have hanti : AntitoneOn f (Set.Icc xmin x) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc xmin x) hf_cont (f' := f') ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          have hs_pos : 0 < s := hxmin_pos.trans hs.1
          have hqs_pos : 0 < c ^ 2 - 2 * s * b + b ^ 2 := by
            rw [show c ^ 2 - 2 * s * b + b ^ 2 = (c - b) ^ 2 + 2 * b * (c - s) by ring]
            exact add_pos_of_nonneg_of_pos (sq_nonneg _)
              (mul_pos (by positivity) (sub_pos.mpr (hs.2.trans_le hxc)))
          have hhd1 := hasDerivAt_apply_add_const hcc (s := s) (b := b) (by positivity)
          have hhd2 : HasDerivAt τ (derivWithin τ (Set.Ici 0) s) s := by
            rw [hcc.derivWithin_eq_deriv hs_pos]
            exact (hcc.differentiableAt hs_pos).hasDerivAt
          have hhd_sq : HasDerivAt (fun u ↦ sqrtComp τ (c ^ 2 - 2 * u * b + b ^ 2))
              (-2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * s * b + b ^ 2)) s :=
            ((hzc.differentiableAt_sqrtComp hqs_pos).hasDerivAt.comp s
              (hasDerivAt_quad_sub b c s)).congr_deriv (by ring)
          exact (((((hhd1.add hhd_sq).sub_const (τ c)).sub hhd2).sub_const (2 * τ b)).congr_deriv
            (by dsimp only [f']; ring)).hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact xabc_deriv_nonpos_of_lt hτ hb_pos hc_pos hs.1 (hs.2.trans_le hxc)
      have hfx : f x ≤ 0 := (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le).trans hf_xmin
      dsimp only [f] at hfx
      linarith

/-- Explicit counterexample to the unadjusted three-variable inequality with `sqrtComp τ x` in place
of `τ x`: for `τ(t) = t ^ 2`, `x = 2`, `b = 1`, and `c = 3`, all hypotheses hold (`1 ≤ 2 * 2`,
`3 ≤ 2 + 1`, `2 ≤ 3`) and both square-root arguments (`6` and `2`) are strictly positive, yet the
left-hand side equals `15` while the right-hand side with `sqrtComp τ 2` equals `13`. -/
theorem xabc_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun t : ℝ ↦ t ^ 2) ∧
      (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧
      (1 : ℝ) ≤ 2 * 2 ∧ (3 : ℝ) ≤ 2 + 1 ∧ (2 : ℝ) ≤ 3 ∧
      (0 : ℝ) < 3 ^ 2 - 2 * 2 * 1 + 1 ^ 2 ∧
      ((2 : ℝ) + 1) ^ 2 + sqrtComp (fun t : ℝ ↦ t ^ 2) (3 ^ 2 - 2 * 2 * 1 + 1 ^ 2) >
        (3 : ℝ) ^ 2 + sqrtComp (fun t : ℝ ↦ t ^ 2) 2 + 2 * (1 : ℝ) ^ 2 := by
  refine ⟨isZeroSmoothConvexConcaveDeriv_sq, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sqrtComp_apply, sqrtComp_apply, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Negation of the universal three-variable statement with `sqrtComp τ x` in place of `τ x`. -/
theorem not_xabc_source :
    ¬ ∀ (τ : ℝ → ℝ) (x b c : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ x → 0 ≤ b → 0 ≤ c →
        b ≤ 2 * x → c ≤ x + b → x ≤ c →
        τ (x + b) + sqrtComp τ (c ^ 2 - 2 * x * b + b ^ 2) ≤
          τ c + sqrtComp τ x + 2 * τ b := by
  intro hforall
  obtain ⟨hsq, hx, hb, hc, hbx, hcxb, hxc, _, hgt⟩ := xabc_source_counterexample
  have hle := hforall (fun t : ℝ ↦ t ^ 2) 2 1 3 (hsq.of_le (by norm_num)) hx hb hc hbx hcxb hxc
  linarith

/-! ### Strengthened half-argument bound for `b / 2 ≤ s * c ≤ a - b` and `c ≤ a` -/

private noncomputable def paramDiffAux (τ : ℝ → ℝ) (b c s x : ℝ) : ℝ :=
  τ (x + b) - τ c - τ x + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
    2 * (τ ((x - s * c) / 2 + b) - τ ((x - s * c) / 2))

private lemma paramDiffAux_antitone {τ : ℝ → ℝ} (hcc : IsConvexConcaveDeriv τ)
    {b c s x₁ x₂ : ℝ} (hb : 0 ≤ b) (hsc0 : 0 ≤ s * c) (hx₁ : s * c ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    paramDiffAux τ b c s x₂ ≤ paramDiffAux τ b c s x₁ := by
  have hcont : ContinuousOn (paramDiffAux τ b c s) (Set.Icc x₁ x₂) :=
    ((((hcc.continuousOn.comp (continuousOn_id.add continuousOn_const)
      fun t (ht : t ∈ Set.Icc x₁ x₂) ↦
        show 0 ≤ t + b from add_nonneg (hsc0.trans (hx₁.trans ht.1)) hb).sub continuousOn_const).sub
      (hcc.continuousOn.mono fun t (ht : t ∈ Set.Icc x₁ x₂) ↦
        show 0 ≤ t from hsc0.trans (hx₁.trans ht.1))).add continuousOn_const).sub
      (continuousOn_const.mul
        ((hcc.continuousOn.comp
          (((continuousOn_id.sub continuousOn_const).div_const 2).add continuousOn_const)
          fun t (ht : t ∈ Set.Icc x₁ x₂) ↦ show 0 ≤ (t - s * c) / 2 + b from
            add_nonneg (div_nonneg (sub_nonneg.mpr (hx₁.trans ht.1)) zero_le_two) hb).sub
        (hcc.continuousOn.comp ((continuousOn_id.sub continuousOn_const).div_const 2)
          fun t (ht : t ∈ Set.Icc x₁ x₂) ↦ show 0 ≤ (t - s * c) / 2 from
            div_nonneg (sub_nonneg.mpr (hx₁.trans ht.1)) zero_le_two)))
  let f' : ℝ → ℝ := fun t ↦
    derivWithin τ (Set.Ici 0) (t + b) - derivWithin τ (Set.Ici 0) t -
      derivWithin τ (Set.Ici 0) ((t - s * c) / 2 + b) +
      derivWithin τ (Set.Ici 0) ((t - s * c) / 2)
  have hanti : AntitoneOn (paramDiffAux τ b c s) (Set.Icc x₁ x₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₁ x₂) hcont (f' := f') ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_of_le_of_lt (hsc0.trans hx₁) ht.1
      have htsc_pos : 0 < (t - s * c) / 2 := div_pos (sub_pos.mpr (hx₁.trans_lt ht.1)) zero_lt_two
      have htscb_pos : 0 < (t - s * c) / 2 + b := add_pos_of_pos_of_nonneg htsc_pos hb
      have hhd1 := hasDerivAt_apply_add_const hcc (s := t) (b := b)
        (add_pos_of_pos_of_nonneg ht_pos hb)
      have hhd2 : HasDerivAt τ (derivWithin τ (Set.Ici 0) t) t := by
        rw [hcc.derivWithin_eq_deriv ht_pos]
        exact (hcc.differentiableAt ht_pos).hasDerivAt
      have hlin_mid : HasDerivAt (fun u : ℝ ↦ (u - s * c) / 2) (1 / 2) t := by
        simpa only [id_eq, sub_zero, one_div] using
          ((hasDerivAt_id t).sub_const (s * c)).div_const 2
      have hhd3 : HasDerivAt (fun u ↦ τ ((u - s * c) / 2 + b))
          (1 / 2 * derivWithin τ (Set.Ici 0) ((t - s * c) / 2 + b)) t := by
        rw [hcc.derivWithin_eq_deriv htscb_pos]
        exact ((hcc.differentiableAt htscb_pos).hasDerivAt.comp t
          (hlin_mid.add_const b)).congr_deriv (by ring)
      have hhd4 : HasDerivAt (fun u ↦ τ ((u - s * c) / 2))
          (1 / 2 * derivWithin τ (Set.Ici 0) ((t - s * c) / 2)) t := by
        rw [hcc.derivWithin_eq_deriv htsc_pos]
        exact ((hcc.differentiableAt htsc_pos).hasDerivAt.comp t hlin_mid).congr_deriv (by ring)
      exact ((((((hhd1.sub_const (τ c)).sub hhd2).add_const
        (sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2))).sub
        ((hhd3.sub hhd4).const_mul 2)).congr_deriv (by dsimp only [f']; ring))).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htsc_nn : 0 ≤ (t - s * c) / 2 :=
        div_nonneg (sub_nonneg.mpr (hx₁.trans ht.1.le)) zero_le_two
      have htsc_le_t : (t - s * c) / 2 ≤ t := by linarith [hx₁, ht.1]
      dsimp only [f']
      rcases le_total t ((t - s * c) / 2 + b) with hle | hge
      · have hex := hcc.derivWithin_add_derivWithin_le (a := t + b) htsc_nn htsc_le_t hle
          (by linarith) (by linarith)
        linarith
      · have hex := hcc.derivWithin_add_derivWithin_le (a := t + b) htsc_nn (by linarith) hge
          (by linarith) (by linarith)
        linarith
  exact hanti ⟨le_rfl, hx₁₂⟩ ⟨hx₁₂, le_rfl⟩ hx₁₂

private lemma paramDiffAux_sub_nonpos {τ : ℝ → ℝ} (hzc : IsZeroConvexConcaveDeriv τ)
    {b c s : ℝ} (hb : 0 ≤ b) (hsc0 : 0 ≤ s * c) (hsccb : s * c ≤ c - b) :
    paramDiffAux τ b c s (c - b) ≤ 0 := by
  let u : ℝ := s * c
  have hcb_nn : 0 ≤ c - b := hsc0.trans hsccb
  have hw_nn : 0 ≤ (c - b - u) / 2 := div_nonneg (sub_nonneg.mpr hsccb) zero_le_two
  have hwb_nn : 0 ≤ (c - b - u) / 2 + b := add_nonneg hw_nn hb
  let y₁ : ℝ := c ^ 2 - 2 * u * b + b ^ 2
  let y₂ : ℝ := ((c - b - u) / 2) ^ 2
  let z₁ : ℝ := (c - b) ^ 2
  let z₂ : ℝ := ((c - b - u) / 2 + b) ^ 2
  let m : ℝ := z₁ + z₂ - y₂
  have hy₂_nn : 0 ≤ y₂ := sq_nonneg _
  have hy₂_le_z₁ : y₂ ≤ z₁ := pow_le_pow_left₀ hw_nn (by linarith) 2
  have hy₂_le_z₂ : y₂ ≤ z₂ := pow_le_pow_left₀ hw_nn (le_add_of_nonneg_right hb) 2
  have hz₁_le_m : z₁ ≤ m := by dsimp only [m]; linarith
  have hm_nn : 0 ≤ m := hy₂_nn.trans (hy₂_le_z₁.trans hz₁_le_m)
  have hsum1 : z₂ + m = y₂ + y₁ := by dsimp only [y₁, y₂, z₁, z₂, m]; ring
  have hz₂_le_y₁ : z₂ ≤ y₁ := by
    have : m ≥ y₂ := hy₂_le_z₁.trans hz₁_le_m
    linarith
  have hy₁_nn : 0 ≤ y₁ := (sq_nonneg _).trans hz₂_le_y₁
  have h4a := TauCeti.add_le_add_of_convexOn_of_add_eq hzc.concaveOn_sqrtComp.neg
    (a := z₂) (b := m) (c := y₂) (d := y₁) hy₂_nn hy₁_nn hy₂_le_z₂ hz₂_le_y₁ hsum1
  have h4b := TauCeti.add_le_add_of_convexOn_of_add_eq hzc.concaveOn_sqrtComp.neg
    (a := z₁) (b := z₂) (c := y₂) (d := m) hy₂_nn hm_nn hy₂_le_z₁ hz₁_le_m
    (by dsimp only [m]; ring)
  simp only [Pi.neg_apply] at h4a h4b
  have hcomb : sqrtComp τ y₁ + 2 * sqrtComp τ y₂ ≤ sqrtComp τ z₁ + 2 * sqrtComp τ z₂ := by
    linarith
  rw [sqrtComp_sq_of_nonneg τ hw_nn, sqrtComp_sq_of_nonneg τ hcb_nn,
    sqrtComp_sq_of_nonneg τ hwb_nn] at hcomb
  dsimp only [paramDiffAux]
  rw [show c - b + b = c by ring,
    show c ^ 2 - 2 * s * c * b + b ^ 2 = y₁ by dsimp only [y₁, u]; ring]
  linarith

private lemma param_le_of_paramDiffAux_nonpos {τ : ℝ → ℝ} (hcc : IsConvexConcaveDeriv τ)
    {a b c s : ℝ} (hb : 0 ≤ b) (hscab : s * c ≤ a - b)
    (haux : paramDiffAux τ b c s (a - b) ≤ 0) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  dsimp only [paramDiffAux] at haux
  rw [show a - b + b = a by ring] at haux
  have hw_nn : 0 ≤ (a - b - s * c) / 2 := div_nonneg (sub_nonneg.mpr hscab) zero_le_two
  have hmid := hcc.sub_le_sub_mul_derivWithin_midpoint hw_nn
    (le_add_of_nonneg_right hb : (a - b - s * c) / 2 ≤ (a - b - s * c) / 2 + b)
  rw [show (a - b - s * c) / 2 + b - (a - b - s * c) / 2 = b by ring,
    show ((a - b - s * c) / 2 + b + (a - b - s * c) / 2) / 2 = (a - s * c) / 2 by ring] at hmid
  linarith

/-- Strengthened half-argument parametric bound when `c ≤ s * c + b` and
`b / 2 ≤ s * c ≤ a - b` (without requiring `c ≤ a`):
`τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
  2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_half_le_of_le_add_of_mul_le_sub {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hcscb : c ≤ s * c + b) (hbsc : b / 2 ≤ s * c) (hscab : s * c ≤ a - b) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  rcases ha.eq_or_lt with rfl | _
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    simp [hb0, hc0, hτ.map_zero]
  · have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
    have hsc0 : 0 ≤ s * c := (div_nonneg hb zero_le_two).trans hbsc
    have hscc : s * c ≤ c := by nlinarith [hs.2]
    have hanti := paramDiffAux_antitone hcc hb hsc0 le_rfl hscab
    have hsc_val : paramDiffAux τ b c s (s * c) ≤ 0 := by
      dsimp only [paramDiffAux]
      rw [sub_self, zero_div, zero_add, hτ.map_zero, sub_zero]
      have hx := hτ.apply_add_add_sqrtComp_le hsc0 hb hc (by linarith) hcscb hscc
      rw [show c ^ 2 - 2 * (s * c) * b + b ^ 2 = c ^ 2 - 2 * s * c * b + b ^ 2 by ring] at hx
      linarith
    exact param_le_of_paramDiffAux_nonpos hcc hb hscab (hanti.trans hsc_val)

/-- Repaired strengthened half-argument parametric bound when `c ≤ a` and
`b / 2 ≤ s * c ≤ a - b`:
`τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
  2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_half_le_of_mul_le_sub {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : b / 2 ≤ s * c) (hscab : s * c ≤ a - b) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  rcases le_total c (s * c + b) with hcscb | hsccb
  · exact hτ.param_half_le_of_le_add_of_mul_le_sub ha hb hc hs hcscb hbsc hscab
  · have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
    have hsc0 : 0 ≤ s * c := (div_nonneg hb zero_le_two).trans hbsc
    have hsc_le_cb : s * c ≤ c - b := by linarith
    have hanti := paramDiffAux_antitone hcc hb hsc0 hsc_le_cb (by linarith : c - b ≤ a - b)
    have hcb_val := paramDiffAux_sub_nonpos hτ.isZeroConvexConcaveDeriv hb hsc0 hsc_le_cb
    exact param_le_of_paramDiffAux_nonpos hcc hb hscab (hanti.trans hcb_val)

/-- Repaired strengthened half-argument parametric bound with `τ |a - b|` when `c ≤ a` and
`b / 2 ≤ s * c ≤ a - b`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_mul_le_sub {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : b / 2 ≤ s * c) (hscab : s * c ≤ a - b) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  rw [abs_of_nonneg (((div_nonneg hb zero_le_two).trans hbsc).trans hscab)]
  exact hτ.param_half_le_of_mul_le_sub ha hb hc hca hs hbsc hscab

/-- Explicit counterexample showing that the strengthened half-argument inequality fails without
`c ≤ a`: for `τ = pseudoHuberLoss 12 ∈ S_0^∞`, `a = 45`, `b = 10`, `c = 1000`, and
`s = 35 / 1000`, all conditions `b / 2 ≤ s * c ≤ a - b` and `s ∈ [-1, 1]` hold, yet the left-hand
side exceeds `109` while the right-hand side equals `1200 / 13 < 93`. -/
theorem param_redu_la_gb_sc_b_lsc_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (pseudoHuberLoss 12) ∧
      (0 : ℝ) ≤ 45 ∧ (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 1000 ∧
      (35 / 1000 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (10 : ℝ) / 2 ≤ (35 / 1000 : ℝ) * 1000 ∧
      (35 / 1000 : ℝ) * 1000 ≤ 45 - 10 ∧
      pseudoHuberLoss 12 45 - pseudoHuberLoss 12 1000 - pseudoHuberLoss 12 (45 - 10) +
          sqrtComp (pseudoHuberLoss 12)
            (1000 ^ 2 - 2 * (35 / 1000) * 1000 * 10 + 10 ^ 2) >
        2 * 10 * derivWithin (pseudoHuberLoss 12) (Set.Ici 0)
          ((45 - (35 / 1000) * 1000) / 2) := by
  have hpH : IsZeroSmoothConvexConcaveDeriv ⊤ (pseudoHuberLoss 12) :=
    isZeroSmoothConvexConcaveDeriv_pseudoHuberLoss (by norm_num : (0 : ℝ) < 12)
  have hcc : IsConvexConcaveDeriv (pseudoHuberLoss 12) := hpH.isConvexConcaveDeriv
  have hd5 : derivWithin (pseudoHuberLoss 12) (Set.Ici 0) 5 = 60 / 13 := by
    rw [hcc.derivWithin_eq_deriv (by norm_num : (0 : ℝ) < 5)]
    have hsq13 : √(1 + (5 : ℝ) ^ 2 / 12 ^ 2) = 13 / 12 := by
      rw [show (1 + (5 : ℝ) ^ 2 / 12 ^ 2) = (13 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 12 ^ 2) (2 * 5 / 12 ^ 2) 5 := by
      simpa only [zero_add] using
        (((hasDerivAt_pow 2 (5 : ℝ)).div_const (12 ^ 2)).const_add 1).congr_deriv (by ring)
    have hrt := (hinner.sqrt (by norm_num : (1 + (5 : ℝ) ^ 2 / 12 ^ 2) ≠ 0)).sub_const 1
    have hmul : HasDerivAt (fun z : ℝ ↦ (12 : ℝ) ^ 2 * (√(1 + z ^ 2 / 12 ^ 2) - 1))
        (60 / 13) 5 :=
      (hrt.const_mul (12 ^ 2)).congr_deriv (by rw [hsq13]; norm_num)
    rw [funext (pseudoHuberLoss_def 12)]
    exact hmul.deriv
  have hv35 : pseudoHuberLoss 12 (45 - 10) = 300 := by
    rw [pseudoHuberLoss_apply, show (1 + (45 - 10 : ℝ) ^ 2 / 12 ^ 2) = (37 / 12) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hv45 : 414 ≤ pseudoHuberLoss 12 45 := by
    rw [pseudoHuberLoss_apply]
    linarith [Real.le_sqrt_of_sq_le (by norm_num : (93 / 24 : ℝ) ^ 2 ≤ 1 + 45 ^ 2 / 12 ^ 2)]
  have hv1000 : pseudoHuberLoss 12 1000 ≤ 12 * 1000.1 - 144 := by
    rw [pseudoHuberLoss_apply]
    linarith [Real.sqrt_le_iff.mpr
      ⟨by norm_num, (by norm_num : 1 + (1000 : ℝ) ^ 2 / 12 ^ 2 ≤ (1000.1 / 12) ^ 2)⟩]
  have hvsq : 12 * 999.7 - 144 ≤
      sqrtComp (pseudoHuberLoss 12) (1000 ^ 2 - 2 * (35 / 1000) * 1000 * 10 + 10 ^ 2) := by
    rw [sqrtComp_apply, pseudoHuberLoss_apply, Real.sq_sqrt (by norm_num)]
    linarith [Real.le_sqrt_of_sq_le (by norm_num :
      (999.7 / 12 : ℝ) ^ 2 ≤ 1 + (1000 ^ 2 - 2 * (35 / 1000) * 1000 * 10 + 10 ^ 2) / 12 ^ 2)]
  refine ⟨hpH, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ?_⟩
  rw [show ((45 - (35 / 1000 : ℝ) * 1000) / 2) = 5 by norm_num, hd5, hv35]
  linarith

/-- Negation of the universal strengthened half-argument statement when `c ≤ a` is omitted. -/
theorem not_param_redu_la_gb_sc_b_lsc_source :
    ¬ ∀ (τ : ℝ → ℝ) (a b c s : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ a → 0 ≤ b → 0 ≤ c → s ∈ Set.Icc (-1) 1 →
        b / 2 ≤ s * c → s * c ≤ a - b →
        τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
          2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  intro hforall
  obtain ⟨hpH, ha, hb, hc, hs, hbsc, hscab, hgt⟩ := param_redu_la_gb_sc_b_lsc_source_counterexample
  have hle := hforall (pseudoHuberLoss 12) 45 10 1000 (35 / 1000) (hpH.of_le (by norm_num))
    ha hb hc hs hbsc hscab
  linarith

/-! ### Unified `c ≤ a` strengthened half-argument bound -/

/-- Unified strengthened half-argument parametric bound for the `c ≤ a` regime: for `τ ∈ S_0^3`,
`a, b, c ≥ 0` with `c ≤ a`, and `s ∈ [-1, 1]`,
`τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
  2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2)`. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_half_le_of_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a) (hs : s ∈ Set.Icc (-1) 1) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) ((a - s * c) / 2) := by
  have hsca : s * c ≤ a := by nlinarith [hs.2]
  rcases le_total (2 * (s * c)) b with h2le | h2ge
  · exact hτ.param_abs_half_le_of_two_mul_le ha hb hc hs h2le hsca
  · have hbsc : b / 2 ≤ s * c := by linarith
    rcases le_total (a - b) (s * c) with hsub_le | hsub_ge
    · exact hτ.param_abs_half_le_of_sub_le ha hb hc hs hbsc hsub_le hca
    · exact hτ.param_abs_half_le_of_mul_le_sub ha hb hc hca hs hbsc hsub_ge

end Papers.arxiv_2307_01361
