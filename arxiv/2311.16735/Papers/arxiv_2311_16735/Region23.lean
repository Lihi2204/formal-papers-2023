module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LotkaVolterraIntegral
public import Papers.arxiv_2311_16735.Region1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Estimates in Region 2 and Region 3

Formalizes Section 3 of Lundström–Söderbacka (`arXiv:2311.16735v1`), establishing the repaired
minimal-prey bounds and the minimal-predator Lotka–Volterra integral estimates in Regions 2 and 3
(`Lemma 3.1` / `th:minimal-lemma`), an explicit ODE counterexample to the literal `\lambda^*`
denominator of `Eq. (3.1)` when `\lambda^* < \lambda`, and `Statement 2` and `Statement 3`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.lyapU` (`U_H(s, x)`)
* `Papers.«arxiv-2311.16735».Params.sminLowerRepaired`, `Params.sminUpperRepaired`
* `Papers.«arxiv-2311.16735».Params.sminLower`, `Params.sminUpper`
* `Papers.«arxiv-2311.16735».Params.xminLower`, `Params.xminUpper`, `Params.xminUpperZero`
* `Papers.«arxiv-2311.16735».Params.lemma3_1_smin_repaired`, `Params.lemma3_1_xmin`
* `Papers.«arxiv-2311.16735».Params.counterexample_lemma3_1_unrepaired`
* `Papers.«arxiv-2311.16735».Params.CycleCrossings.statement2`,
  `Papers.«arxiv-2311.16735».Params.CycleCrossings.statement3`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 3 ("Estimates in Region 2 and Region 3", lines 1038–1555): Lemma 3.1
    (`th:minimal-lemma`, Eqs. (3.1)–(3.2)), Lemma 3.2 (`le:julelemma`, imported from
    `PaperLib.Analysis.SpecialFunctions.LotkaVolterraIntegral`), Statement 2, and Statement 3.

## Formalization notes

* `Lemma 1 / Lemma 3.1` (`th:minimal-lemma`, line 1059, Eq. `eq:sminest`): for `\lambda^* <
  \lambda`,
  Eq. `eq:sminest` writes `\lambda^*` instead of `\lambda` in the exponent denominator
  `1 / (m \lambda^*)` (and `-1` instead of `-\lambda^*/\lambda` in the lower bound), because
  Eq. `eq:tjosan` / the proof replaces `\lambda` by `\lambda^*` inside the Lyapunov function
  `U_H(x, s) = (1/m)(x - H ln x) + s - \lambda ln s`. When `\lambda^* = \lambda` (used in
  Statements 2 and 3 and Theorem A), both forms coincide. `counterexample_lemma3_1_unrepaired`
  gives an explicit parameter choice (`a = λ = 1/20`, `m = 1`, `λ^* = 1/50`, `u = 1/2`) and
  its forward ODE trajectory where the literal upper bound in `eq:sminest` fails while
  `lemma3_1_smin_repaired` holds.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Lyapunov Function `U_H` and Monotonicity -/

/-- The comparison Lyapunov function `U_H(s, x) = (1 / m) (x - H ln x) + s - λ ln s` from
`Section 3`. -/
noncomputable def lyapU (p : Params) (H : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.2 - H * Real.log z.2) / p.m + z.1 - p.lam * Real.log z.1

theorem lyapU_def (p : Params) (H : ℝ) (z : ℝ × ℝ) :
    p.lyapU H z = (z.2 - H * Real.log z.2) / p.m + z.1 - p.lam * Real.log z.1 := rfl

theorem hasDerivAt_lyapU_comp (p : Params) (H : ℝ) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r ↦ p.lyapU H (γ r)) ((p.h (γ t).1 - H) * ((γ t).1 - p.lam)) t := by
  have hs_pos := hγ.s_pos ht
  have hx_pos := hγ.x_pos ht
  have hds := hγ.hasDerivAt_s ht
  have hdx := hγ.hasDerivAt_x ht
  have hs0 := hs_pos.ne'
  have hx0 := hx_pos.ne'
  have hlog_s := (Real.hasDerivAt_log hs0).comp t hds
  have hlog_x := (Real.hasDerivAt_log hx0).comp t hdx
  have hd_u := (((hdx.sub (hlog_x.const_mul H)).div_const p.m).add hds).sub
    (hlog_s.const_mul p.lam)
  refine hd_u.congr_deriv ?_
  have hm0 : p.m ≠ 0 := p.hm.ne'
  field_simp [hs0, hx0, hm0]
  ring

private lemma strictAntiOn_sub_mul_log (H : ℝ) :
    StrictAntiOn (fun x : ℝ ↦ x - H * Real.log x) (Ioc 0 H) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 H) ?_ ?_
  · exact continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'))
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hd : HasDerivAt (fun r : ℝ ↦ r - H * Real.log r) (1 - H / x) x := by
      have hd1 := (hasDerivAt_id x).sub ((Real.hasDerivAt_log hx0).const_mul H)
      exact hd1.congr_deriv (by ring)
    rw [hd.deriv]
    exact sub_neg.mpr ((one_lt_div hx.1).mpr hx.2)

private lemma strictMonoOn_sub_mul_log (H : ℝ) (hH : 0 < H) :
    StrictMonoOn (fun x : ℝ ↦ x - H * Real.log x) (Ici H) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici H) ?_ ?_
  · exact continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x hx ↦ (hH.trans_le hx).ne'))
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := (hH.trans hx).ne'
    have hd : HasDerivAt (fun r : ℝ ↦ r - H * Real.log r) (1 - H / x) x := by
      have hd1 := (hasDerivAt_id x).sub ((Real.hasDerivAt_log hx0).const_mul H)
      exact hd1.congr_deriv (by ring)
    rw [hd.deriv]
    exact sub_pos.mpr ((div_lt_one (hH.trans hx)).mpr hx)


/-! ### 2. Repaired `Lemma 3.1` Formulas and Bounds -/

/-- Repaired lower bound on `s_u` for `0 < λ^* ≤ λ` (`Lemma 3.1` / `th:minimal-lemma`):
`λ^* exp(-(u - a - a ln(u/a)) / (m λ) - λ^* / λ)`. -/
noncomputable def sminLowerRepaired (p : Params) (lam_star u : ℝ) : ℝ :=
  lam_star * Real.exp (-(u - p.a - p.a * Real.log (u / p.a)) / (p.m * p.lam) - lam_star / p.lam)

theorem sminLowerRepaired_def (p : Params) (lam_star u : ℝ) :
    p.sminLowerRepaired lam_star u = lam_star *
      Real.exp (-(u - p.a - p.a * Real.log (u / p.a)) / (p.m * p.lam) - lam_star / p.lam) := rfl

/-- Repaired upper bound on `s_u` for `0 < λ^* ≤ λ` (`Lemma 3.1` / `th:minimal-lemma`):
`λ^* exp(-(u - a - h(λ^*) ln(u/a)) / (m λ))`. -/
noncomputable def sminUpperRepaired (p : Params) (lam_star u : ℝ) : ℝ :=
  lam_star * Real.exp (-(u - p.a - p.h lam_star * Real.log (u / p.a)) / (p.m * p.lam))

theorem sminUpperRepaired_def (p : Params) (lam_star u : ℝ) :
    p.sminUpperRepaired lam_star u = lam_star *
      Real.exp (-(u - p.a - p.h lam_star * Real.log (u / p.a)) / (p.m * p.lam)) := rfl

/-- Specialization at `λ^* = λ` (`Statement 2` / `Theorem A`):
`λ exp(-(u - a - a ln(u/a)) / (m λ) - 1)`. -/
noncomputable def sminLower (p : Params) (u : ℝ) : ℝ :=
  p.lam * Real.exp (-(u - p.a - p.a * Real.log (u / p.a)) / (p.m * p.lam) - 1)

theorem sminLower_def (p : Params) (u : ℝ) :
    p.sminLower u = p.lam * Real.exp (-(u - p.a - p.a * Real.log (u / p.a)) / (p.m * p.lam) - 1) :=
  rfl

theorem sminLowerRepaired_self (p : Params) (u : ℝ) :
    p.sminLowerRepaired p.lam u = p.sminLower u := by
  rw [sminLowerRepaired_def, sminLower_def, div_self p.hlam.ne']

/-- Specialization at `λ^* = λ` (`Statement 2` / `Theorem A`):
`λ exp(-(u - a - h(λ) ln(u/a)) / (m λ))`. -/
noncomputable def sminUpper (p : Params) (u : ℝ) : ℝ :=
  p.sminUpperRepaired p.lam u

theorem sminUpper_def (p : Params) (u : ℝ) :
    p.sminUpper u = p.lam *
      Real.exp (-(u - p.a - p.h p.lam * Real.log (u / p.a)) / (p.m * p.lam)) := rfl

/-- Lower predator estimate `\check z_1(u / a) u exp(-u / a)` (`Lemma 3.1` / `Statement 3`). -/
noncomputable def xminLower (p : Params) (u : ℝ) : ℝ :=
  Real.lvRatioApprox₁ (u / p.a) * (u * Real.exp (-u / p.a))

theorem xminLower_def (p : Params) (u : ℝ) :
    p.xminLower u = Real.lvRatioApprox₁ (u / p.a) * (u * Real.exp (-u / p.a)) := rfl

/-- Upper predator estimate `\hat z_2(u / h(λ^*)) u exp(-u / h(λ^*))` (`Lemma 3.1` /
`Statement 3`). -/
noncomputable def xminUpper (p : Params) (lam_star u : ℝ) : ℝ :=
  Real.lvRatioApprox₂ (u / p.h lam_star) * (u * Real.exp (-u / p.h lam_star))

theorem xminUpper_def (p : Params) (lam_star u : ℝ) :
    p.xminUpper lam_star u =
      Real.lvRatioApprox₂ (u / p.h lam_star) * (u * Real.exp (-u / p.h lam_star)) := rfl

/-- Linear upper predator estimate `\hat z_0(u / h(λ^*)) u exp(-u / h(λ^*))` (`Lemma 3.1`). -/
noncomputable def xminUpperZero (p : Params) (lam_star u : ℝ) : ℝ :=
  Real.lvRatioApprox₀ (u / p.h lam_star) * (u * Real.exp (-u / p.h lam_star))

theorem xminUpperZero_def (p : Params) (lam_star u : ℝ) :
    p.xminUpperZero lam_star u =
      Real.lvRatioApprox₀ (u / p.h lam_star) * (u * Real.exp (-u / p.h lam_star)) := rfl

theorem sminLower_pos (p : Params) (u : ℝ) : 0 < p.sminLower u :=
  mul_pos p.hlam (Real.exp_pos _)

theorem sminUpper_pos (p : Params) (u : ℝ) : 0 < p.sminUpper u :=
  mul_pos p.hlam (Real.exp_pos _)

theorem xminLower_pos (p : Params) {u : ℝ} (hu : p.a < u) : 0 < p.xminLower u := by
  have hbounds := Real.lvSubRoot_mul_bounds p.ha hu
  have h1 : 0 < u * Real.exp (-u / p.a) := mul_pos (p.ha.trans hu) (Real.exp_pos _)
  rw [xminLower_def]
  exact h1.trans hbounds.1

theorem xminUpper_pos (p : Params) {lam_star u : ℝ} (hl0 : 0 < lam_star) (hll : lam_star ≤ p.lam)
    (hu : p.h lam_star < u) : 0 < p.xminUpper lam_star u := by
  have hh_pos : 0 < p.h lam_star :=
    p.h_pos_of_mem_Icc hl0.le (hll.trans_lt (by linarith [p.ha, p.hcond, p.hlam]))
  have hbounds := Real.lvSubRoot_mul_bounds hh_pos hu
  have h1 : 0 < u * Real.exp (-u / p.h lam_star) := mul_pos (hh_pos.trans hu) (Real.exp_pos _)
  rw [xminUpper_def]
  exact h1.trans (hbounds.1.trans (hbounds.2.1.trans hbounds.2.2.1))

/-- **Repaired Lemma 3.1 (`th:minimal-lemma`, Eq. `eq:sminest`)**: for any `0 < λ^* ≤ λ` and
`u > h(λ^*)`, along a positive solution starting at `(λ^*, u)` and hitting `x = h(s)` at `t₂ > t₁`
with `0 < s(t) < λ^*` on `(t₁, t₂)`, the minimal prey crossing `s_u = s(t₂)` satisfies
`sminLowerRepaired λ^* u < s_u < sminUpperRepaired λ^* u`. -/
theorem lemma3_1_smin_repaired (p : Params) {γ : ℝ → ℝ × ℝ} {t₁ t₂ lam_star u : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₁ t₂)) (ht : t₁ < t₂)
    (hl0 : 0 < lam_star) (hll : lam_star ≤ p.lam) (hu : p.h lam_star < u)
    (hinit : γ t₁ = (lam_star, u)) (hx₂ : (γ t₂).2 = p.h (γ t₂).1)
    (hs_lt : ∀ t ∈ Ioo t₁ t₂, (γ t).1 < lam_star)
    (hs₂_lt : (γ t₂).1 < lam_star) :
    p.sminLowerRepaired lam_star u < (γ t₂).1 ∧
      (γ t₂).1 < p.sminUpperRepaired lam_star u := by
  let s_u := (γ t₂).1
  have hs_u_pos : 0 < s_u := hγ.s_pos (right_mem_Icc.mpr ht.le)
  have hlam_lt1a : p.lam < 1 - p.a := by linarith [p.hcond, p.hlam]
  have hls_lt_half : lam_star < (1 - p.a) / 2 := hll.trans_lt (by linarith [p.ha, p.hcond, p.hlam])
  have hls_lt1a : lam_star < 1 - p.a := hll.trans_lt hlam_lt1a
  have hhs_gt_a : p.a < p.h s_u := by
    rw [h_apply]
    have hs_lt1a : s_u < 1 - p.a := hs₂_lt.trans hls_lt1a
    nlinarith
  have hhs_lt_hl : p.h s_u < p.h lam_star :=
    p.h_strictMonoOn (hs₂_lt.le.trans hls_lt_half.le) hls_lt_half.le hs₂_lt
  have ha_lt_hl : p.a < p.h lam_star := by
    rw [h_apply]
    nlinarith [hl0, hls_lt1a]
  have hu_gt_a : p.a < u := ha_lt_hl.trans hu
  have hU_hi_mono : StrictMonoOn (fun t ↦ p.lyapU (p.h lam_star) (γ t)) (Icc t₁ t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) ?_ ?_
    · intro t htm
      exact (p.hasDerivAt_lyapU_comp (p.h lam_star) hγ htm).continuousAt.continuousWithinAt
    · intro t htm
      rw [interior_Icc] at htm
      have htm_cc := Ioo_subset_Icc_self htm
      rw [(p.hasDerivAt_lyapU_comp (p.h lam_star) hγ htm_cc).deriv]
      have hs_t_lt : (γ t).1 < lam_star := hs_lt t htm
      have hh_lt : p.h (γ t).1 < p.h lam_star :=
        p.h_strictMonoOn (hs_t_lt.le.trans hls_lt_half.le) hls_lt_half.le hs_t_lt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hh_lt) (sub_neg.mpr (hs_t_lt.trans_le hll))
  have hU_lo_anti : StrictAntiOn (fun t ↦ p.lyapU p.a (γ t)) (Icc t₁ t₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) ?_ ?_
    · intro t htm
      exact (p.hasDerivAt_lyapU_comp p.a hγ htm).continuousAt.continuousWithinAt
    · intro t htm
      rw [interior_Icc] at htm
      have htm_cc := Ioo_subset_Icc_self htm
      rw [(p.hasDerivAt_lyapU_comp p.a hγ htm_cc).deriv]
      have hs_t_pos : 0 < (γ t).1 := hγ.s_pos htm_cc
      have hs_t_lt : (γ t).1 < 1 - p.a := (hs_lt t htm).trans hls_lt1a
      have hh_gt : p.a < p.h (γ t).1 := by rw [h_apply]; nlinarith
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hh_gt)
        (sub_neg.mpr ((hs_lt t htm).trans_le hll))
  have hU_hi_lt := hU_hi_mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hU_lo_lt := hU_lo_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  dsimp only at hU_hi_lt hU_lo_lt
  rw [lyapU_def, lyapU_def, hinit, hx₂] at hU_hi_lt hU_lo_lt
  dsimp only at hU_hi_lt hU_lo_lt
  have hh_anti_x : p.h s_u - p.h lam_star * Real.log (p.h s_u) <
      p.a - p.h lam_star * Real.log p.a := by
    have ha_mem : p.a ∈ Ioc 0 (p.h lam_star) := ⟨p.ha, ha_lt_hl.le⟩
    have hh_mem : p.h s_u ∈ Ioc 0 (p.h lam_star) := ⟨p.ha.trans hhs_gt_a, hhs_lt_hl.le⟩
    exact strictAntiOn_sub_mul_log (p.h lam_star) ha_mem hh_mem hhs_gt_a
  have hh_mono_a : p.a - p.a * Real.log p.a < p.h s_u - p.a * Real.log (p.h s_u) := by
    have ha_mem : p.a ∈ Ici p.a := le_rfl
    have hh_mem : p.h s_u ∈ Ici p.a := hhs_gt_a.le
    exact strictMonoOn_sub_mul_log p.a p.ha ha_mem hh_mem hhs_gt_a
  have hmlam_pos : 0 < p.m * p.lam := mul_pos p.hm p.hlam
  have h_log_ua : Real.log u - Real.log p.a = Real.log (u / p.a) :=
    (Real.log_div (p.ha.trans hu_gt_a).ne' p.ha.ne').symm
  have h_log_su : Real.log s_u - Real.log lam_star = Real.log (s_u / lam_star) :=
    (Real.log_div hs_u_pos.ne' hl0.ne').symm
  refine ⟨?_, ?_⟩
  · -- Lower bound: `sminLowerRepaired lam_star u < s_u`
    rw [sminLowerRepaired_def, ← lt_div_iff₀' hl0, ← Real.log_lt_log_iff (Real.exp_pos _)
      (div_pos hs_u_pos hl0), Real.log_exp, ← h_log_su]
    have h1 : (p.a - p.a * Real.log p.a) / p.m + s_u - p.lam * Real.log s_u <
        (u - p.a * Real.log u) / p.m + lam_star - p.lam * Real.log lam_star := by
      have hdiv : (p.a - p.a * Real.log p.a) / p.m <
          (p.h s_u - p.a * Real.log (p.h s_u)) / p.m :=
        div_lt_div_of_pos_right hh_mono_a p.hm
      change (p.h s_u - p.a * Real.log (p.h s_u)) / p.m + s_u - p.lam * Real.log s_u <
        (u - p.a * Real.log u) / p.m + lam_star - p.lam * Real.log lam_star at hU_lo_lt
      linarith
    have h_clear : (p.a - p.a * Real.log p.a) + p.m * s_u - p.m * p.lam * Real.log s_u <
        (u - p.a * Real.log u) + p.m * lam_star - p.m * p.lam * Real.log lam_star := by
      have hm1 := mul_lt_mul_of_pos_left h1 p.hm
      have hm0 := p.hm.ne'
      calc (p.a - p.a * Real.log p.a) + p.m * s_u - p.m * p.lam * Real.log s_u
          = p.m * ((p.a - p.a * Real.log p.a) / p.m + s_u - p.lam * Real.log s_u) := by
            field_simp [hm0]
        _ < p.m * ((u - p.a * Real.log u) / p.m + lam_star - p.lam * Real.log lam_star) := hm1
        _ = (u - p.a * Real.log u) + p.m * lam_star - p.m * p.lam * Real.log lam_star := by
            field_simp [hm0]
    have h3 : (Real.log lam_star - Real.log s_u) * (p.m * p.lam) <
        (u - p.a - p.a * Real.log (u / p.a)) + p.m * lam_star := by
      rw [← h_log_ua]
      linarith [mul_pos p.hm hs_u_pos]
    have h4 : Real.log lam_star - Real.log s_u <
        (u - p.a - p.a * Real.log (u / p.a) + p.m * lam_star) / (p.m * p.lam) :=
      (lt_div_iff₀ hmlam_pos).mpr h3
    have h5 : (u - p.a - p.a * Real.log (u / p.a) + p.m * lam_star) / (p.m * p.lam) =
        (u - p.a - p.a * Real.log (u / p.a)) / (p.m * p.lam) + lam_star / p.lam := by
      field_simp [p.hm.ne', p.hlam.ne']
    rw [neg_div]
    linarith
  · -- Upper bound: `s_u < sminUpperRepaired lam_star u`
    rw [sminUpperRepaired_def, ← div_lt_iff₀' hl0, ← Real.log_lt_log_iff (div_pos hs_u_pos hl0)
      (Real.exp_pos _), Real.log_exp, ← h_log_su]
    have h1 : (u - p.h lam_star * Real.log u) / p.m + lam_star - p.lam * Real.log lam_star <
        (p.a - p.h lam_star * Real.log p.a) / p.m + s_u - p.lam * Real.log s_u := by
      have hdiv : (p.h s_u - p.h lam_star * Real.log (p.h s_u)) / p.m <
          (p.a - p.h lam_star * Real.log p.a) / p.m :=
        div_lt_div_of_pos_right hh_anti_x p.hm
      change (u - p.h lam_star * Real.log u) / p.m + lam_star - p.lam * Real.log lam_star <
        (p.h s_u - p.h lam_star * Real.log (p.h s_u)) / p.m + s_u - p.lam * Real.log s_u at hU_hi_lt
      linarith
    have h_clear : (u - p.h lam_star * Real.log u) + p.m * lam_star -
        p.m * p.lam * Real.log lam_star <
        (p.a - p.h lam_star * Real.log p.a) + p.m * s_u - p.m * p.lam * Real.log s_u := by
      have hm1 := mul_lt_mul_of_pos_left h1 p.hm
      have hm0 := p.hm.ne'
      calc (u - p.h lam_star * Real.log u) + p.m * lam_star - p.m * p.lam * Real.log lam_star
          = p.m * ((u - p.h lam_star * Real.log u) / p.m + lam_star -
              p.lam * Real.log lam_star) := by field_simp [hm0]
        _ < p.m * ((p.a - p.h lam_star * Real.log p.a) / p.m + s_u -
              p.lam * Real.log s_u) := hm1
        _ = (p.a - p.h lam_star * Real.log p.a) + p.m * s_u -
              p.m * p.lam * Real.log s_u := by field_simp [hm0]
    have hs_lt_ls : p.m * s_u < p.m * lam_star := mul_lt_mul_of_pos_left hs₂_lt p.hm
    have h3 : (u - p.a - p.h lam_star * Real.log (u / p.a)) <
        (Real.log lam_star - Real.log s_u) * (p.m * p.lam) := by
      rw [← h_log_ua]
      linarith
    have h4 : (u - p.a - p.h lam_star * Real.log (u / p.a)) / (p.m * p.lam) <
        Real.log lam_star - Real.log s_u := (div_lt_iff₀ hmlam_pos).mpr h3
    rw [neg_div]
    linarith

/-- **Lemma 3.1 (`th:minimal-lemma`, Eq. `e3c`)**: for any `0 < λ^* ≤ λ` and `u > h(λ^*)`,
along a positive solution starting at `(λ^*, u)` and returning to `s = λ^*` at `t₃ > t₁` with
`0 < s(t) < λ^*` on `(t₁, t₃)` and `0 < v = x(t₃) < h(λ^*)`,
`xminLower u < v < xminUpper λ^* u < xminUpperZero λ^* u`. -/
theorem lemma3_1_xmin (p : Params) {γ : ℝ → ℝ × ℝ} {t₁ t₃ lam_star u : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₁ t₃)) (ht : t₁ < t₃)
    (hl0 : 0 < lam_star) (hll : lam_star ≤ p.lam) (hu : p.h lam_star < u)
    (hinit : γ t₁ = (lam_star, u)) (hs₃ : (γ t₃).1 = lam_star)
    (hv_lt : (γ t₃).2 < p.h lam_star)
    (hs_lt : ∀ t ∈ Ioo t₁ t₃, (γ t).1 < lam_star) :
    p.xminLower u < (γ t₃).2 ∧ (γ t₃).2 < p.xminUpper lam_star u ∧
      p.xminUpper lam_star u < p.xminUpperZero lam_star u := by
  let v := (γ t₃).2
  have hv_pos : 0 < v := hγ.x_pos (right_mem_Icc.mpr ht.le)
  have hlam_lt1a : p.lam < 1 - p.a := by linarith [p.hcond, p.hlam]
  have hls_lt_half : lam_star < (1 - p.a) / 2 := hll.trans_lt (by linarith [p.ha, p.hcond, p.hlam])
  have hls_lt1a : lam_star < 1 - p.a := hll.trans_lt hlam_lt1a
  have ha_lt_hl : p.a < p.h lam_star := by
    rw [h_apply]
    nlinarith [hl0, hls_lt1a]
  have hu_gt_a : p.a < u := ha_lt_hl.trans hu
  have hh_pos : 0 < p.h lam_star := p.ha.trans ha_lt_hl
  have hU_hi_mono : StrictMonoOn (fun t ↦ p.lyapU (p.h lam_star) (γ t)) (Icc t₁ t₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₃) ?_ ?_
    · intro t htm
      exact (p.hasDerivAt_lyapU_comp (p.h lam_star) hγ htm).continuousAt.continuousWithinAt
    · intro t htm
      rw [interior_Icc] at htm
      have htm_cc := Ioo_subset_Icc_self htm
      rw [(p.hasDerivAt_lyapU_comp (p.h lam_star) hγ htm_cc).deriv]
      have hs_t_lt : (γ t).1 < lam_star := hs_lt t htm
      have hh_lt : p.h (γ t).1 < p.h lam_star :=
        p.h_strictMonoOn (hs_t_lt.le.trans hls_lt_half.le) hls_lt_half.le hs_t_lt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hh_lt) (sub_neg.mpr (hs_t_lt.trans_le hll))
  have hU_lo_anti : StrictAntiOn (fun t ↦ p.lyapU p.a (γ t)) (Icc t₁ t₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₃) ?_ ?_
    · intro t htm
      exact (p.hasDerivAt_lyapU_comp p.a hγ htm).continuousAt.continuousWithinAt
    · intro t htm
      rw [interior_Icc] at htm
      have htm_cc := Ioo_subset_Icc_self htm
      rw [(p.hasDerivAt_lyapU_comp p.a hγ htm_cc).deriv]
      have hs_t_pos : 0 < (γ t).1 := hγ.s_pos htm_cc
      have hs_t_lt : (γ t).1 < 1 - p.a := (hs_lt t htm).trans hls_lt1a
      have hh_gt : p.a < p.h (γ t).1 := by rw [h_apply]; nlinarith
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hh_gt)
        (sub_neg.mpr ((hs_lt t htm).trans_le hll))
  have hU_hi_lt := hU_hi_mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hU_lo_lt := hU_lo_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  dsimp only at hU_hi_lt hU_lo_lt
  rw [lyapU_def, lyapU_def, hinit, hs₃] at hU_hi_lt hU_lo_lt
  dsimp only at hU_hi_lt hU_lo_lt
  have hv_hi_eq : u - p.h lam_star * Real.log u < v - p.h lam_star * Real.log v := by
    have h1 := div_lt_div_iff_of_pos_right p.hm |>.mp (by linarith :
      (u - p.h lam_star * Real.log u) / p.m < (v - p.h lam_star * Real.log v) / p.m)
    exact h1
  have hv_lo_eq : v - p.a * Real.log v < u - p.a * Real.log u :=
    div_lt_div_iff_of_pos_right p.hm |>.mp (by linarith :
      (v - p.a * Real.log v) / p.m < (u - p.a * Real.log u) / p.m)
  let x_check : ℝ := p.a * Real.lvSubRoot (u / p.a)
  let x_hat : ℝ := p.h lam_star * Real.lvSubRoot (u / p.h lam_star)
  have hcheck_pos : 0 < x_check := Real.mul_lvSubRoot_div_pos p.ha (p.ha.trans hu_gt_a)
  have hcheck_lt : x_check < p.a := Real.mul_lvSubRoot_div_lt p.ha hu_gt_a
  have hcheck_eq : x_check - p.a * Real.log x_check = u - p.a * Real.log u :=
    Real.mul_lvSubRoot_div_sub_mul_log p.ha (p.ha.trans hu_gt_a)
  have hhat_pos : 0 < x_hat := Real.mul_lvSubRoot_div_pos hh_pos (hh_pos.trans hu)
  have hhat_lt : x_hat < p.h lam_star := Real.mul_lvSubRoot_div_lt hh_pos hu
  have hhat_eq : x_hat - p.h lam_star * Real.log x_hat = u - p.h lam_star * Real.log u :=
    Real.mul_lvSubRoot_div_sub_mul_log hh_pos (hh_pos.trans hu)
  have hcheck_lt_v : x_check < v := by
    rcases lt_or_ge v p.a with hva | hva
    · by_contra hle
      push Not at hle
      have hge := (strictAntiOn_sub_mul_log p.a).antitoneOn
        ⟨hv_pos, hva.le⟩ ⟨hcheck_pos, hcheck_lt.le⟩ hle
      linarith
    · exact hcheck_lt.trans_le hva
  have hv_lt_hat : v < x_hat := by
    by_contra hle
    push Not at hle
    have hge := (strictAntiOn_sub_mul_log (p.h lam_star)).antitoneOn
      ⟨hhat_pos, hhat_lt.le⟩ ⟨hv_pos, hv_lt.le⟩ hle
    linarith
  have hbounds_a := Real.lvSubRoot_mul_bounds p.ha hu_gt_a
  have hbounds_h := Real.lvSubRoot_mul_bounds hh_pos hu
  rw [xminLower_def, xminUpper_def, xminUpperZero_def]
  exact ⟨hbounds_a.2.1.trans hcheck_lt_v, hv_lt_hat.trans hbounds_h.2.2.1, hbounds_h.2.2.2.1⟩


/-! ### 3. Forward Crossing Existence for `0 < λ^* ≤ λ` and Literal Eq. (3.1) Counterexample -/

/-- For any `0 < λ^* ≤ λ` and `u > h(λ^*)`, the forward solution starting at `(λ^*, u)` enters
`0 < s < λ^*`, hits `x = h(s)` at some `t₂ > 0` (`s_u < λ^*`), and returns to `s = λ^*` at some
`t₃ > t₂` with `0 < s < λ^*` on `(0, t₃)` and `0 < x(t₃) < h(λ^*)`. -/
theorem exists_crossings_of_le_lam (p : Params) {lam_star u : ℝ}
    (hl0 : 0 < lam_star) (hll : lam_star ≤ p.lam) (hu : p.h lam_star < u) :
    ∃ t₂ t₃ : ℝ, 0 < t₂ ∧ t₂ < t₃ ∧
      (p.forwardFlow lam_star u t₂).2 = p.h (p.forwardFlow lam_star u t₂).1 ∧
      (p.forwardFlow lam_star u t₂).1 < lam_star ∧
      (∀ t ∈ Ioo 0 t₂, (p.forwardFlow lam_star u t).1 < lam_star) ∧
      (p.forwardFlow lam_star u t₃).1 = lam_star ∧
      (p.forwardFlow lam_star u t₃).2 < p.h lam_star ∧
      (∀ t ∈ Ioo 0 t₃, (p.forwardFlow lam_star u t).1 < lam_star) := by
  let γ := p.forwardFlow lam_star u
  have hu_pos : 0 < u :=
    (p.h_pos_of_mem_Icc hl0.le (hll.trans_lt (by linarith [p.ha, p.hcond, p.hlam]))).trans hu
  have hγ : p.IsPositiveSolOn γ (Ici 0) := p.forwardFlow_isPositiveSolOn hl0 hu_pos
  have hinit : γ 0 = (lam_star, u) := p.forwardFlow_apply_zero hl0 hu_pos
  let g : ℝ → ℝ := fun t ↦ (γ t).2 - p.h (γ t).1
  let g' : ℝ → ℝ := fun t ↦
    p.m * ((γ t).1 - p.lam) * (γ t).2 -
      (1 - p.a - 2 * (γ t).1) * ((p.h (γ t).1 - (γ t).2) * (γ t).1)
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hh := (p.hasDerivAt_h (γ t).1).comp t (hγ.hasDerivAt_s ht)
    exact (hγ.hasDerivAt_x ht).sub hh
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)).sub
      (p.contDiff_h.continuous.comp_continuousOn
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)))
  have hs'0 : ((p.h (γ 0).1 - (γ 0).2) * (γ 0).1) < 0 := by
    rw [hinit]; dsimp only
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hu) hl0
  have hs_init_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ t).1 < lam_star := by
    have hslope : Tendsto (slope (fun t ↦ (γ t).1) 0) (𝓝[>] 0)
        (𝓝 ((p.h (γ 0).1 - (γ 0).2) * (γ 0).1)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hγ.hasDerivAt_s le_rfl)).mono_left
        (nhdsWithin_mono 0 fun _ (hr : 0 < _) ↦ ne_of_gt hr)
    filter_upwards [hslope.eventually (Iio_mem_nhds hs'0), self_mem_nhdsWithin] with t ht_sl ht_gt
    have hgt : 0 < t := ht_gt
    rw [slope_def_field, hinit, sub_zero, div_lt_iff₀ hgt] at ht_sl
    dsimp only at ht_sl
    have hneg_t : (p.h lam_star - u) * lam_star * t < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hu) hl0) hgt
    linarith
  have hs_lt_while : ∀ T > (0 : ℝ), (∀ t ∈ Ioo 0 T, 0 < g t) →
      ∀ t ∈ Ioc 0 T, (γ t).1 < lam_star := by
    intro T hT hg_pos t ht
    have hds_neg : ∀ r ∈ interior (Icc 0 t), deriv (fun w ↦ (γ w).1) r < 0 := fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hγ.hasDerivAt_s hr.1.le).deriv]
      have hgr : 0 < (γ r).2 - p.h (γ r).1 := hg_pos r ⟨hr.1, hr.2.trans_le ht.2⟩
      exact mul_neg_of_neg_of_pos (by linarith) (hγ.s_pos hr.1.le)
    have hs_anti : StrictAntiOn (fun w ↦ (γ w).1) (Icc 0 t) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 t)
        (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
        hds_neg
    have hlt := hs_anti (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
    simpa [hinit] using hlt
  have hg_cross : ∃ T > (0 : ℝ), g T ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hg_all : ∀ t ≥ (0 : ℝ), 0 < (γ t).2 - p.h (γ t).1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · rw [hinit]; exact sub_pos.mpr hu
      · exact hnot t ht_gt
    have hs_lt_all : ∀ t > (0 : ℝ), (γ t).1 < lam_star := fun t ht ↦
      hs_lt_while (t + 1) (by linarith) (fun r hr ↦ hnot r hr.1) t ⟨ht, by linarith⟩
    have hs_anti : StrictAntiOn (fun t ↦ (γ t).1) (Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      exact mul_neg_of_neg_of_pos (by linarith [hg_all r hr.le]) (hγ.s_pos hr.le)
    let τ : ℝ := 1
    have hτ_gt : (0 : ℝ) < τ := one_pos
    let c : ℝ := p.m * (p.lam - (γ τ).1)
    have hc_pos : 0 < c := mul_pos p.hm (sub_pos.mpr ((hs_lt_all τ hτ_gt).trans_le hll))
    have hx_decay : ∀ t ≥ τ, (γ t).2 ≤ (γ τ).2 * Real.exp (-c * (t - τ)) := fun t ht ↦ by
      let φ : ℝ → ℝ := fun w ↦ (γ w).2 * Real.exp (c * (w - τ))
      have hφ_deriv : ∀ w ∈ Icc τ t,
          HasDerivAt φ ((p.m * ((γ w).1 - p.lam) + c) * (γ w).2 * Real.exp (c * (w - τ))) w :=
        fun w hw ↦ by
          have hw0 : 0 ≤ w := hτ_gt.le.trans hw.1
          have hexp : HasDerivAt (fun r ↦ Real.exp (c * (r - τ)))
              (c * Real.exp (c * (w - τ))) w := by
            have := ((hasDerivAt_id w).sub_const τ).const_mul c
            exact ((Real.hasDerivAt_exp _).comp w this).congr_deriv (by simp [mul_comm])
          exact ((hγ.hasDerivAt_x hw0).mul hexp).congr_deriv (by ring)
      have hφ_anti : AntitoneOn φ (Icc τ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc τ t)
          (fun w hw ↦ (hφ_deriv w hw).continuousAt.continuousWithinAt)
          (fun w hw ↦ (hφ_deriv w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          fun w hw ↦ ?_
        rw [interior_Icc] at hw
        rw [(hφ_deriv w (Ioo_subset_Icc_self hw)).deriv]
        have hws : (γ w).1 ≤ (γ τ).1 := hs_anti.antitoneOn hτ_gt.le (hτ_gt.le.trans hw.1.le) hw.1.le
        have hfac : p.m * ((γ w).1 - p.lam) + c ≤ 0 := by
          dsimp [c]; nlinarith [p.hm]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hfac (hγ.x_pos (hτ_gt.le.trans hw.1.le)).le)
          (Real.exp_pos _).le
      have hle := hφ_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      dsimp [φ] at hle
      rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
      calc (γ t).2 = (γ t).2 * Real.exp (c * (t - τ)) * Real.exp (-c * (t - τ)) := by
            rw [mul_assoc, ← Real.exp_add, show c * (t - τ) + -c * (t - τ) = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ (γ τ).2 * Real.exp (-c * (t - τ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hh_low : ∀ t ≥ τ, (1 - p.lam) * p.a < (γ t).2 := fun t ht ↦ by
      have hs_pos : 0 < (γ t).1 := hγ.s_pos (hτ_gt.le.trans ht)
      have hs_lt_lam : (γ t).1 < p.lam := (hs_lt_all t (hτ_gt.trans_le ht)).trans_le hll
      have h1 : (1 - p.lam) * p.a < p.h (γ t).1 := by
        rw [h_apply]
        have hlam1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha, p.hlam]
        have ha := p.ha
        nlinarith
      linarith [hg_all t (hτ_gt.le.trans ht)]
    let K : ℝ := (1 - p.lam) * p.a
    have hK_pos : 0 < K := mul_pos (by linarith [p.hcond, p.ha, p.hlam]) p.ha
    let T_big : ℝ := τ + max 0 (Real.log ((γ τ).2 / K) / c) + 1
    have hT_big_ge : τ ≤ T_big := by
      have h1 : 0 ≤ max 0 (Real.log ((γ τ).2 / K) / c) := le_max_left _ _
      linarith
    have hdecay := hx_decay T_big hT_big_ge
    have hlow := hh_low T_big hT_big_ge
    have hlog : Real.log ((γ τ).2 / K) < c * (T_big - τ) := by
      have h1 : Real.log ((γ τ).2 / K) / c ≤ max 0 (Real.log ((γ τ).2 / K) / c) := le_max_right _ _
      have hc0 : c ≠ 0 := hc_pos.ne'
      calc Real.log ((γ τ).2 / K) = c * (Real.log ((γ τ).2 / K) / c) := by field_simp
        _ < c * (max 0 (Real.log ((γ τ).2 / K) / c) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hc_pos
        _ = c * (T_big - τ) := by dsimp [T_big]; ring
    have hxτ_pos : 0 < (γ τ).2 := hγ.x_pos hτ_gt.le
    have hexp_lt : Real.exp (-c * (T_big - τ)) < K / (γ τ).2 := by
      rw [show -c * (T_big - τ) = -(c * (T_big - τ)) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (div_pos hK_pos hxτ_pos)]
      rw [← Real.exp_lt_exp, Real.exp_log (div_pos hxτ_pos hK_pos)] at hlog
      simpa [inv_div] using hlog
    have hmul : (γ τ).2 * Real.exp (-c * (T_big - τ)) < K := by
      calc (γ τ).2 * Real.exp (-c * (T_big - τ)) < (γ τ).2 * (K / (γ τ).2) :=
            mul_lt_mul_of_pos_left hexp_lt hxτ_pos
        _ = K := by field_simp [hxτ_pos.ne']
    linarith
  obtain ⟨T, hT_gt, hT_le⟩ := hg_cross
  obtain ⟨t₂, ht₂_mem, ht₂_zero, ht₂_neg⟩ := exists_first_zero_of_lt_of_ge hT_gt.le
    (hg_cont.neg.mono Icc_subset_Ici_self)
    (by change -((γ 0).2 - p.h (γ 0).1) < 0; rw [hinit]; dsimp only; linarith)
    (by change 0 ≤ -g T; linarith)
  have ht₂_eq : (γ t₂).2 = p.h (γ t₂).1 := by
    have h0 : -((γ t₂).2 - p.h (γ t₂).1) = 0 := ht₂_zero
    linarith
  have hg_Ioo : ∀ t ∈ Ioo 0 t₂, 0 < g t := fun t ht ↦ by
    have hneg : -((γ t).2 - p.h (γ t).1) < 0 := ht₂_neg t ⟨ht.1.le, ht.2⟩
    exact neg_lt_zero.mp hneg
  have hs_lt_Ioc : ∀ t ∈ Ioc 0 t₂, (γ t).1 < lam_star :=
    hs_lt_while t₂ ht₂_mem.1 hg_Ioo
  have hs₂_pos : 0 < (γ t₂).1 := hγ.s_pos ht₂_mem.1.le
  have hs₂_lt_lam : (γ t₂).1 < p.lam := (hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩).trans_le hll
  have hγ_t₂ : p.IsPositiveSolOn γ (Ici t₂) := hγ.mono (Ici_subset_Ici.mpr ht₂_mem.1.le)
  obtain ⟨T₃, hT₃_gt, hT₃_s, _, _, hR3, hs_mono₃, hx_anti₃⟩ :=
    p.crossRegion3 hγ_t₂ hs₂_pos hs₂_lt_lam (Prod.ext rfl ht₂_eq)
  have hcont_s₃ : ContinuousOn (fun t ↦ (γ t).1) (Icc t₂ T₃) :=
    continuousOn_fst.comp (hγ_t₂.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _)
  have hmem_lam : lam_star ∈ uIcc (γ t₂).1 (γ T₃).1 := by
    rw [hT₃_s, uIcc_of_le ((hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩).le.trans hll)]
    exact ⟨(hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩).le, hll⟩
  obtain ⟨t₃, ht₃_mem, ht₃_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (hcont_s₃.mono (uIcc_of_le hT₃_gt.le).le) hmem_lam
  change (γ t₃).1 = lam_star at ht₃_eq
  rw [uIcc_of_le hT₃_gt.le] at ht₃_mem
  have ht₂_lt_t₃ : t₂ < t₃ := lt_of_le_of_ne ht₃_mem.1 fun ht₃ ↦ by
    rw [← ht₃] at ht₃_eq
    exact (hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩).ne ht₃_eq
  have hx_lt₃ : (γ t₃).2 < p.h lam_star := by
    have hlt_x : (γ t₃).2 < (γ t₂).2 :=
      hx_anti₃ (left_mem_Icc.mpr hT₃_gt.le) ht₃_mem ht₂_lt_t₃
    have hlam_half : lam_star ≤ (1 - p.a) / 2 := hll.trans (by linarith [p.hcond])
    have hlt_h : p.h (γ t₂).1 < p.h lam_star :=
      p.h_strictMonoOn ((hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩).le.trans hlam_half)
        hlam_half (hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩)
    linarith
  have hs_lt_03 : ∀ t ∈ Ioo 0 t₃, (γ t).1 < lam_star := fun t ht ↦ by
    rcases lt_trichotomy t t₂ with ht_lt | ht_eq | ht_gt
    · exact hs_lt_Ioc t ⟨ht.1, ht_lt.le⟩
    · rw [ht_eq]; exact hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩
    · have h1 := hs_mono₃ ⟨ht_gt.le, ht.2.le.trans ht₃_mem.2⟩ ht₃_mem ht.2
      dsimp only at h1
      rwa [ht₃_eq] at h1
  exact ⟨t₂, t₃, ht₂_mem.1, ht₂_lt_t₃, ht₂_eq, hs_lt_Ioc t₂ ⟨ht₂_mem.1, le_rfl⟩,
    fun t ht ↦ hs_lt_Ioc t ⟨ht.1, ht.2.le⟩, ht₃_eq, hx_lt₃, hs_lt_03⟩

/-- **Counterexample to the literal `λ^*` denominator of Eq. `eq:sminest` (`Lemma 3.1`)**:
for `a = λ = 1/20`, `m = 1` (which satisfies the standing hypothesis `IsSmallParam`),
`λ^* = 1/50 < λ`, and `u = 1/2 > h(λ^*)`, the actual forward ODE trajectory starting at
`(λ^*, u)` crosses `x = h(s)` at `s_u = (γ t₂).1` strictly above the paper's literal `λ^*`
upper bound `λ^* exp(-(u - a - h(λ^*) ln(u/a)) / (m λ^*))`. -/
theorem counterexample_lemma3_1_unrepaired :
    ∃ (p : Params) (lam_star u t₂ : ℝ),
      p.IsSmallParam ∧ 0 < lam_star ∧ lam_star ≤ p.lam ∧ p.h lam_star < u ∧
      0 < t₂ ∧ (p.forwardFlow lam_star u t₂).2 = p.h (p.forwardFlow lam_star u t₂).1 ∧
      (∀ t ∈ Ioo 0 t₂, (p.forwardFlow lam_star u t).1 < lam_star) ∧
      (p.forwardFlow lam_star u t₂).1 < lam_star ∧
      ¬ ((p.forwardFlow lam_star u t₂).1 <
        lam_star * Real.exp (-(u - p.a - p.h lam_star * Real.log (u / p.a)) /
          (p.m * lam_star))) := by
  let p : Params := ⟨1 / 20, 1 / 20, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp_small : p.IsSmallParam := Or.inl ⟨by norm_num, by norm_num⟩
  let lam_star : ℝ := 1 / 50
  let u : ℝ := 1 / 2
  have hl0 : 0 < lam_star := by norm_num
  have hll : lam_star ≤ p.lam := by dsimp [p, lam_star]; norm_num
  have hu : p.h lam_star < u := by rw [h_apply]; dsimp [p, lam_star, u]; norm_num
  obtain ⟨t₂, _, ht₂_pos, _, ht₂_eq, hs₂_lt, hs_lt, _, _, _⟩ :=
    p.exists_crossings_of_le_lam hl0 hll hu
  have hu_pos : 0 < u := by norm_num
  have hγ := p.forwardFlow_isPositiveSolOn hl0 hu_pos
  have hlow := (p.lemma3_1_smin_repaired (hγ.mono Icc_subset_Ici_self) ht₂_pos hl0 hll hu
    (p.forwardFlow_apply_zero hl0 hu_pos) ht₂_eq hs_lt hs₂_lt).1
  have hlog_lo : 2 < Real.log (10 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc Real.exp 2 = Real.exp (1 + 1) := by ring_nf
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul hexp1 hexp1.le (Real.exp_pos 1) (by norm_num)
      _ < 10 := by norm_num
  have hlog_hi : Real.log (10 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      have h2 := Real.exp_one_gt_d9
      linarith
    calc (10 : ℝ) < (5 / 2 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp 3 := by ring_nf
  have h_ua : u / p.a = 10 := by dsimp [p, u]; norm_num
  have h_repaired_gt : lam_star * Real.exp (-(u - p.a - p.h lam_star * Real.log (u / p.a)) /
      (p.m * lam_star)) < p.sminLowerRepaired lam_star u := by
    rw [sminLowerRepaired_def]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hl0
    rw [h_ua, h_apply]
    dsimp [p, lam_star, u]
    norm_num at hlog_lo hlog_hi ⊢
    linarith
  refine ⟨p, lam_star, u, t₂, hp_small, hl0, hll, hu, ht₂_pos, ht₂_eq, hs_lt, hs₂_lt, ?_⟩
  linarith


/-! ### 4. Monotonicity and Statements 2 and 3 -/

theorem sminLower_strictAnti (p : Params) :
    StrictAntiOn p.sminLower (Ioi p.a) := by
  intro u₁ hu₁ u₂ hu₂ h12
  rw [sminLower_def, sminLower_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) p.hlam
  have h1 := strictMonoOn_sub_mul_log p.a p.ha hu₁.le hu₂.le h12
  have h_eq : ∀ u : ℝ, 0 < u → u - p.a - p.a * Real.log (u / p.a) =
      (u - p.a * Real.log u) - (p.a - p.a * Real.log p.a) := fun u hu0 ↦ by
    rw [Real.log_div hu0.ne' p.ha.ne']; ring
  rw [h_eq u₁ (p.ha.trans hu₁), h_eq u₂ (p.ha.trans hu₂)]
  have hdiv : ((u₁ - p.a * Real.log u₁) - (p.a - p.a * Real.log p.a)) / (p.m * p.lam) <
      ((u₂ - p.a * Real.log u₂) - (p.a - p.a * Real.log p.a)) / (p.m * p.lam) :=
    div_lt_div_of_pos_right (by linarith) (mul_pos p.hm p.hlam)
  have hneg := neg_lt_neg hdiv
  rw [← neg_div, ← neg_div] at hneg
  linarith

theorem sminUpper_strictAnti (p : Params) :
    StrictAntiOn p.sminUpper (Ioi (p.h p.lam)) := by
  intro u₁ hu₁ u₂ hu₂ h12
  rw [sminUpper_def, sminUpper_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) p.hlam
  have hh_pos : 0 < p.h p.lam := p.hlam_pos
  have h1 := strictMonoOn_sub_mul_log (p.h p.lam) hh_pos hu₁.le hu₂.le h12
  have h_eq : ∀ u : ℝ, 0 < u → u - p.a - p.h p.lam * Real.log (u / p.a) =
      (u - p.h p.lam * Real.log u) - (p.a - p.h p.lam * Real.log p.a) := fun u hu0 ↦ by
    rw [Real.log_div hu0.ne' p.ha.ne']; ring
  rw [h_eq u₁ (hh_pos.trans hu₁), h_eq u₂ (hh_pos.trans hu₂)]
  have hdiv : ((u₁ - p.h p.lam * Real.log u₁) - (p.a - p.h p.lam * Real.log p.a)) /
      (p.m * p.lam) <
      ((u₂ - p.h p.lam * Real.log u₂) - (p.a - p.h p.lam * Real.log p.a)) / (p.m * p.lam) :=
    div_lt_div_of_pos_right (by linarith) (mul_pos p.hm p.hlam)
  have hneg := neg_lt_neg hdiv
  rw [← neg_div, ← neg_div] at hneg
  linarith

theorem xminLower_strictAnti (p : Params) :
    StrictAntiOn p.xminLower (Ioi p.a) := by
  intro u₁ hu₁ u₂ hu₂ h12
  rw [xminLower_def, xminLower_def]
  have h_eq : ∀ u : ℝ, Real.lvRatioApprox₁ (u / p.a) * (u * Real.exp (-u / p.a)) =
      p.a * (Real.lvRatioApprox₁ (u / p.a) * ((u / p.a) * Real.exp (-(u / p.a)))) := fun u ↦ by
    have ha0 := p.ha.ne'
    rw [show -u / p.a = -(u / p.a) by ring]
    field_simp [ha0]
  rw [h_eq u₁, h_eq u₂]
  have hy1 : 1 < u₁ / p.a := (one_lt_div p.ha).mpr hu₁
  have hy2 : 1 < u₂ / p.a := (one_lt_div p.ha).mpr hu₂
  have hy12 : u₁ / p.a < u₂ / p.a := div_lt_div_of_pos_right h12 p.ha
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_lvRatioApprox₁_mul hy1 hy2 hy12) p.ha

theorem xminUpper_strictAnti (p : Params) :
    StrictAntiOn (p.xminUpper p.lam) (Ioi (p.h p.lam)) := by
  intro u₁ hu₁ u₂ hu₂ h12
  rw [xminUpper_def, xminUpper_def]
  have hh_pos : 0 < p.h p.lam := p.hlam_pos
  have h_eq : ∀ u : ℝ, Real.lvRatioApprox₂ (u / p.h p.lam) * (u * Real.exp (-u / p.h p.lam)) =
      p.h p.lam * (Real.lvRatioApprox₂ (u / p.h p.lam) *
        ((u / p.h p.lam) * Real.exp (-(u / p.h p.lam)))) := fun u ↦ by
    have hh0 := hh_pos.ne'
    rw [show -u / p.h p.lam = -(u / p.h p.lam) by ring]
    field_simp [hh0]
  rw [h_eq u₁, h_eq u₂]
  have hy1 : 1 < u₁ / p.h p.lam := (one_lt_div hh_pos).mpr hu₁
  have hy2 : 1 < u₂ / p.h p.lam := (one_lt_div hh_pos).mpr hu₂
  have hy12 : u₁ / p.h p.lam < u₂ / p.h p.lam := div_lt_div_of_pos_right h12 hh_pos
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_lvRatioApprox₂_mul hy1 hy2 hy12) hh_pos

/-- **Statement 2 (`Section 3`)**: for any `CycleCrossings` record starting at `P₀ = (s₀, h s₀)`
with `(1 - a)/2 ≤ s₀ < 1`, the minimal prey crossing `s₂ = (γ t₂).1` satisfies
`sminLower \hat x_1 < s₂ < sminUpper \check x_1`. -/
theorem CycleCrossings.statement2 {p : Params} {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (c : p.CycleCrossings γ t₀ s₀) (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₃))
    (hs₀_ge : (1 - p.a) / 2 ≤ s₀) (hs₀_lt : s₀ < 1) (hinit : γ t₀ = (s₀, p.h s₀)) :
    p.sminLower p.xmaxUpper < (γ c.t₂).1 ∧ (γ c.t₂).1 < p.sminUpper (p.xmaxLower s₀) := by
  have hx₁_bounds := c.statement1 (hγ.mono (Icc_subset_Icc le_rfl (c.ht₁₂.trans c.ht₂₃).le))
    hs₀_ge hs₀_lt hinit
  have h_smin := p.lemma3_1_smin_repaired
    (hγ.mono (Icc_subset_Icc c.ht₀₁.le c.ht₂₃.le)) c.ht₁₂ p.hlam le_rfl c.hx₁_gt
    (Prod.ext c.hs₁ rfl) c.hx₂ (fun t ht ↦ (c.hR2 t ht).2) c.hs₂_lt
  rw [p.sminLowerRepaired_self] at h_smin
  have hxcheck_a : p.a < p.xmaxLower s₀ := p.a_lt_xmaxLower hs₀_ge
  have hxcheck_h : p.h p.lam < p.xmaxLower s₀ := p.hlam_lt_xmaxLower hs₀_ge
  have hxhat_a : p.a < p.xmaxUpper := hxcheck_a.trans (hx₁_bounds.1.trans hx₁_bounds.2)
  have hx₁_a : p.a < (γ c.t₁).2 := hxcheck_a.trans hx₁_bounds.1
  have hlo : p.sminLower p.xmaxUpper < p.sminLower (γ c.t₁).2 :=
    p.sminLower_strictAnti hx₁_a hxhat_a hx₁_bounds.2
  have hhi : p.sminUpper (γ c.t₁).2 < p.sminUpper (p.xmaxLower s₀) :=
    p.sminUpper_strictAnti hxcheck_h c.hx₁_gt hx₁_bounds.1
  exact ⟨hlo.trans h_smin.1, h_smin.2.trans hhi⟩

/-- **Statement 3 (`Section 3`)**: for any `CycleCrossings` record starting at `P₀ = (s₀, h s₀)`
with `(1 - a)/2 ≤ s₀ < 1`, the minimal predator crossing `x₃ = (γ t₃).2` satisfies
`xminLower \hat x_1 < x₃ < xminUpper λ \check x_1`. -/
theorem CycleCrossings.statement3 {p : Params} {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (c : p.CycleCrossings γ t₀ s₀) (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₃))
    (hs₀_ge : (1 - p.a) / 2 ≤ s₀) (hs₀_lt : s₀ < 1) (hinit : γ t₀ = (s₀, p.h s₀)) :
    p.xminLower p.xmaxUpper < (γ c.t₃).2 ∧ (γ c.t₃).2 < p.xminUpper p.lam (p.xmaxLower s₀) := by
  have hx₁_bounds := c.statement1 (hγ.mono (Icc_subset_Icc le_rfl (c.ht₁₂.trans c.ht₂₃).le))
    hs₀_ge hs₀_lt hinit
  have hs_lt_13 : ∀ t ∈ Ioo c.t₁ c.t₃, (γ t).1 < p.lam := fun t ht ↦ by
    rcases lt_trichotomy t c.t₂ with ht₂ | rfl | ht₂
    · exact (c.hR2 t ⟨ht.1, ht₂⟩).2
    · exact c.hs₂_lt
    · exact (c.hR3 t ⟨ht₂, ht.2⟩).2
  have h_xmin := p.lemma3_1_xmin
    (hγ.mono (Icc_subset_Icc c.ht₀₁.le le_rfl)) (c.ht₁₂.trans c.ht₂₃)
    p.hlam le_rfl c.hx₁_gt (Prod.ext c.hs₁ rfl) c.hs₃ c.hx₃_lt hs_lt_13
  have hxcheck_a : p.a < p.xmaxLower s₀ := p.a_lt_xmaxLower hs₀_ge
  have hxcheck_h : p.h p.lam < p.xmaxLower s₀ := p.hlam_lt_xmaxLower hs₀_ge
  have hxhat_a : p.a < p.xmaxUpper := hxcheck_a.trans (hx₁_bounds.1.trans hx₁_bounds.2)
  have hx₁_a : p.a < (γ c.t₁).2 := hxcheck_a.trans hx₁_bounds.1
  have hlo : p.xminLower p.xmaxUpper < p.xminLower (γ c.t₁).2 :=
    p.xminLower_strictAnti hx₁_a hxhat_a hx₁_bounds.2
  have hhi : p.xminUpper p.lam (γ c.t₁).2 < p.xminUpper p.lam (p.xmaxLower s₀) :=
    p.xminUpper_strictAnti hxcheck_h c.hx₁_gt hx₁_bounds.1
  exact ⟨hlo.trans h_xmin.1, h_xmin.2.1.trans hhi⟩

end Params

end Papers.arxiv_2311_16735
