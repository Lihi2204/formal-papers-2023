module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun,
   "A new subspace minimization conjugate gradient method for unconstrained minimization",
   arXiv:2303.13345, https://arxiv.org/abs/2303.13345. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13345.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witness and Refutations of `LemmaSuffDesc2`, `LemmaUkbound`, and `thm:31`

Standard-Lean-axioms counterexamples and a non-vacuity witness for the truncated and restarted
subspace minimization conjugate gradient method of Liu–Ni–Liu–Sun (arXiv:2303.13345v1).

## Main declarations

- `Papers.arxiv_2303_13345.standingHypotheses_nonvacuous`:
  joint non-vacuity witness on `f x = (1 / 2) * ‖x‖ ^ 2` over `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_all_tau`:
  two-bump `C¹` coercive `L`-Lipschitz-gradient counterexample to `\label{LemmaSuffDesc2}`
  (`ProSMCG.tex:667-673`) for all three scaling choices `τ_k ∈ {τ_k^B, τ_k^H, 1}`.
- `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_trajectory`:
  five-periodic improved-Wolfe trajectory counterexample to `\label{LemmaSuffDesc2}`.
- `Papers.arxiv_2303_13345.not_lemmaUkbound`:
  refutation of `\label{LemmaUkbound}` (`ProSMCG.tex:938-944`) on the five-periodic trajectory.
- `Papers.arxiv_2303_13345.not_thm31`:
  refutation of `\label{thm:31}` (`ProSMCG.tex:1066-1071`) with `liminf ‖∇ f (x k)‖ > 0`.

## Source correspondence

Read against `ProSMCG.tex` (arXiv:2303.13345v1):
- `\label{Assumption}`, `\eqref{eq:Truconditon2}`, `\eqref{eq:Daiimprlinsear1}`,
  `\eqref{eq:Daiimprlinsear2}`,
  `\label{thm:31}`.

## Formalization Notes

Case 2 refutations of `\label{LemmaSuffDesc2}`, and `\label{thm:31}` under
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_13345

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

public section

section BumpInterpolation

private noncomputable def bumpCubic (t : ℝ) : ℝ := (max 0 (1 - t)) ^ 3
private noncomputable def bumpCubicDeriv (t : ℝ) : ℝ := -3 * (max 0 (1 - t)) ^ 2

private lemma bumpCubic_zero : bumpCubic 0 = 1 := by simp [bumpCubic]
private lemma bumpCubic_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpCubic t = 0 := by
  simp [bumpCubic, max_eq_left (by linarith : 1 - t ≤ 0)]
private lemma bumpCubic_nonneg (t : ℝ) : 0 ≤ bumpCubic t := pow_nonneg (le_max_left 0 _) 3
private lemma bumpCubic_le_one {t : ℝ} (ht : 0 ≤ t) : bumpCubic t ≤ 1 :=
  pow_le_one₀ (le_max_left 0 _) (max_le (by norm_num) (by linarith))

private lemma hasDerivAt_bumpCubic (t : ℝ) :
    HasDerivAt bumpCubic (bumpCubicDeriv t) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : bumpCubic =ᶠ[𝓝 t] fun u : ℝ ↦ (1 - u) ^ 3 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp [bumpCubic, max_eq_right (by linarith [mem_Iio.mp hu] : 0 ≤ 1 - u)]
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 3) (-3 * (1 - t) ^ 2) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      convert hsub.pow 3 using 1; ring
    rw [bumpCubicDeriv, max_eq_right (by linarith)]
    exact hd.congr_of_eventuallyEq hev
  · rw [bumpCubicDeriv, sub_self, max_self, zero_pow (by norm_num), mul_zero,
      hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun {c} hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    have h1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hc' : |h| < c := hh.trans_le (min_le_right _ _)
    rw [show bumpCubic (1 + h) - bumpCubic 1 - h • (0 : ℝ) = (max 0 (-h)) ^ 3 by
        simp [bumpCubic],
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_left 0 _) 3)]
    have hpow := pow_le_pow_left₀ (le_max_left 0 (-h)) (max_le (abs_nonneg h) (neg_le_abs h)) 3
    have hsq : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
    calc (max 0 (-h)) ^ 3 ≤ |h| ^ 3 := hpow
      _ = |h| ^ 2 * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right (hsq.trans hc'.le) (abs_nonneg h)
  · have hev : bumpCubic =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact bumpCubic_eq_zero_of_one_le (mem_Ioi.mp hu).le
    rw [bumpCubicDeriv, max_eq_left (by linarith : 1 - t ≤ 0), zero_pow (by norm_num), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bumpCubicDeriv : Continuous bumpCubicDeriv := by
  change Continuous fun t ↦ -3 * (max 0 (1 - t)) ^ 2; fun_prop

private lemma contDiff_one_bumpCubic : ContDiff ℝ 1 bumpCubic := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (bumpCubicDeriv t), ?_,
    fun t ↦ (hasDerivAt_bumpCubic t).hasFDerivAt⟩
  have heq : (fun t : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (bumpCubicDeriv t)) =
      fun t ↦ bumpCubicDeriv t • ContinuousLinearMap.id ℝ ℝ := by
    funext t; ext; simp [smul_eq_mul, mul_comm]
  rw [heq]; exact continuous_bumpCubicDeriv.smul continuous_const

section NormedBump

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def bumpS (c : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (1 - ‖x - c‖ ^ 2 / r ^ 2)

private lemma bumpS_nonneg (c : E) (r : ℝ) (x : E) : 0 ≤ bumpS c r x := le_max_left 0 _

private lemma bumpS_le_one (c : E) (r : ℝ) (x : E) : bumpS c r x ≤ 1 := by
  refine max_le (by norm_num) ?_
  have hnn : 0 ≤ ‖x - c‖ ^ 2 / r ^ 2 := by positivity
  linarith

private lemma bumpS_eq_zero_of_le {c : E} {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ ‖x - c‖) :
    bumpS c r x = 0 := by
  have h1 : 1 ≤ ‖x - c‖ ^ 2 / r ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hr)]; exact pow_le_pow_left₀ hr.le hx 2
  exact max_eq_left (by linarith)

private lemma bumpS_eq_one_sub_min_sq {c : E} {r : ℝ} (hr : 0 < r) (x : E) :
    bumpS c r x = 1 - (min (‖x - c‖ / r) 1) ^ 2 := by
  by_cases hx : ‖x - c‖ ≤ r
  · have hd : ‖x - c‖ / r ≤ 1 := (div_le_one hr).mpr hx
    have hsq : ‖x - c‖ ^ 2 / r ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hr)]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [bumpS, max_eq_right (by linarith), min_eq_left hd, div_pow]
  · have hlt : r < ‖x - c‖ := not_le.mp hx
    rw [bumpS_eq_zero_of_le hr hlt.le, min_eq_right ((one_le_div hr).mpr hlt.le)]; norm_num

private lemma abs_bumpS_sub_le {c : E} {r : ℝ} (hr : 0 < r) (x y : E) :
    |bumpS c r x - bumpS c r y| ≤ (2 / r) * ‖x - y‖ := by
  rw [bumpS_eq_one_sub_min_sq hr x, bumpS_eq_one_sub_min_sq hr y]
  set tx := min (‖x - c‖ / r) 1; set ty := min (‖y - c‖ / r) 1
  have hsum : |ty + tx| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min (by positivity) (by norm_num))
      (le_min (by positivity) (by norm_num)))]
    linarith [min_le_right (‖x - c‖ / r) 1, min_le_right (‖y - c‖ / r) 1]
  have hmin1 : ∀ a b : ℝ, min a 1 - min b 1 ≤ |a - b| := fun a b ↦ by
    by_cases hb : b ≤ 1
    · rw [min_eq_left hb]; exact (sub_le_sub_right (min_le_left a 1) b).trans (le_abs_self _)
    · rw [min_eq_right (not_le.mp hb).le]
      exact (sub_nonpos.mpr (min_le_right a 1)).trans (abs_nonneg _)
  have hmin : |ty - tx| ≤ |‖y - c‖ / r - ‖x - c‖ / r| :=
    abs_sub_le_iff.mpr
      ⟨hmin1 _ _, (abs_sub_comm (‖x - c‖ / r) (‖y - c‖ / r)) ▸ hmin1 _ _⟩
  have hnorm : |‖y - c‖ / r - ‖x - c‖ / r| ≤ ‖x - y‖ / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    have htri := abs_norm_sub_norm_le (y - c) (x - c)
    rw [show (y - c) - (x - c) = y - x by abel, norm_sub_rev y x] at htri
    exact div_le_div_of_nonneg_right htri hr.le
  rw [show (1 - tx ^ 2) - (1 - ty ^ 2) = (ty + tx) * (ty - tx) by ring, abs_mul]
  calc |ty + tx| * |ty - tx| ≤ 2 * (‖x - y‖ / r) :=
      mul_le_mul hsum (hmin.trans hnorm) (abs_nonneg _) (by norm_num)
    _ = (2 / r) * ‖x - y‖ := by ring

private lemma abs_bumpS_sq_sub_le {c : E} {r : ℝ} (hr : 0 < r) (x y : E) :
    |bumpS c r x ^ 2 - bumpS c r y ^ 2| ≤ (4 / r) * ‖x - y‖ := by
  have h1 : |bumpS c r x + bumpS c r y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (bumpS_nonneg c r x) (bumpS_nonneg c r y))]
    linarith [bumpS_le_one c r x, bumpS_le_one c r y]
  rw [show bumpS c r x ^ 2 - bumpS c r y ^ 2 =
    (bumpS c r x + bumpS c r y) * (bumpS c r x - bumpS c r y) by ring, abs_mul]
  calc |bumpS c r x + bumpS c r y| * |bumpS c r x - bumpS c r y|
      ≤ 2 * ((2 / r) * ‖x - y‖) :=
        mul_le_mul h1 (abs_bumpS_sub_le hr x y) (abs_nonneg _) (by norm_num)
    _ = (4 / r) * ‖x - y‖ := by ring

private lemma abs_bumpS_cube_sub_le {c : E} {r : ℝ} (hr : 0 < r) (x y : E) :
    |bumpS c r x ^ 3 - bumpS c r y ^ 3| ≤ (6 / r) * ‖x - y‖ := by
  set sx := bumpS c r x; set sy := bumpS c r y
  have hsx0 := bumpS_nonneg c r x; have hsy0 := bumpS_nonneg c r y
  have hsx1 := bumpS_le_one c r x; have hsy1 := bumpS_le_one c r y
  have hfac : |sx ^ 2 + sx * sy + sy ^ 2| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  rw [show sx ^ 3 - sy ^ 3 = (sx ^ 2 + sx * sy + sy ^ 2) * (sx - sy) by ring, abs_mul]
  calc |sx ^ 2 + sx * sy + sy ^ 2| * |sx - sy|
      ≤ 3 * ((2 / r) * ‖x - y‖) :=
        mul_le_mul hfac (abs_bumpS_sub_le hr x y) (abs_nonneg _) (by norm_num)
    _ = (6 / r) * ‖x - y‖ := by ring

end NormedBump

section InnerBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def bumpPhi (c : E) (a : ℝ) (v : E) (r : ℝ) (x : E) : ℝ :=
  bumpCubic (‖x - c‖ ^ 2 / r ^ 2) * (a + ⟪v, x - c⟫_ℝ)

private noncomputable def bumpPhiGrad (c : E) (a : ℝ) (v : E) (r : ℝ) (x : E) : E :=
  ((-6 / r ^ 2) * bumpS c r x ^ 2 * (a + ⟪v, x - c⟫_ℝ)) • (x - c) + bumpS c r x ^ 3 • v

private lemma bumpPhi_eq_zero_of_le {c : E} {a : ℝ} {v : E} {r : ℝ} (hr : 0 < r) {x : E}
    (hx : r ≤ ‖x - c‖) : bumpPhi c a v r x = 0 := by
  rw [bumpPhi, bumpCubic_eq_zero_of_one_le
    (by rw [one_le_div (sq_pos_of_pos hr)]; exact pow_le_pow_left₀ hr.le hx 2), zero_mul]

private lemma bumpPhiGrad_eq_zero_of_le {c : E} {a : ℝ} {v : E} {r : ℝ} (hr : 0 < r) {x : E}
    (hx : r ≤ ‖x - c‖) : bumpPhiGrad c a v r x = 0 := by
  simp [bumpPhiGrad, bumpS_eq_zero_of_le hr hx]

private lemma bumpPhi_self (c : E) (a : ℝ) (v : E) (r : ℝ) : bumpPhi c a v r c = a := by
  simp [bumpPhi, bumpCubic_zero]
private lemma bumpPhiGrad_self (c : E) (a : ℝ) (v : E) (r : ℝ) : bumpPhiGrad c a v r c = v := by
  simp [bumpPhiGrad, bumpS]

private lemma abs_aff_le_of_lt {c : E} {a : ℝ} {v : E} {r : ℝ} {x : E} (hx : ‖x - c‖ < r) :
    |a + ⟪v, x - c⟫_ℝ| ≤ |a| + ‖v‖ * r := by
  have hcs := (abs_real_inner_le_norm v (x - c)).trans
    (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
  exact (abs_add_le a ⟪v, x - c⟫_ℝ).trans (add_le_add le_rfl hcs)

private lemma abs_bumpPhi_le {c : E} (a : ℝ) (v : E) {r : ℝ} (hr : 0 < r) (x : E) :
    |bumpPhi c a v r x| ≤ |a| + ‖v‖ * r := by
  by_cases hx : r ≤ ‖x - c‖
  · rw [bumpPhi_eq_zero_of_le hr hx, abs_zero]; positivity
  · have hcub0 := bumpCubic_nonneg (‖x - c‖ ^ 2 / r ^ 2)
    have hcub1 := bumpCubic_le_one (by positivity : 0 ≤ ‖x - c‖ ^ 2 / r ^ 2)
    rw [bumpPhi, abs_mul, abs_of_nonneg hcub0]
    exact (mul_le_mul_of_nonneg_right hcub1 (abs_nonneg _)).trans
      (by linarith [abs_aff_le_of_lt (a := a) (v := v) (not_le.mp hx)])

private lemma norm_bumpPhiGrad_sub_le {c : E} (a : ℝ) (v : E) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E,
      ‖bumpPhiGrad c a v r x - bumpPhiGrad c a v r y‖ ≤ K * ‖x - y‖ := by
  let M : ℝ := |a| + ‖v‖ * r
  let K : ℝ := (30 / r ^ 2) * M + 12 * ‖v‖ / r
  refine ⟨K, by positivity, fun x y ↦ ?_⟩
  let B : E → ℝ := fun z ↦ bumpS c r z ^ 2 * (a + ⟪v, z - c⟫_ℝ)
  let u : E → E := fun z ↦ (1 / r) • (z - c)
  have hgrad_eq : ∀ z, bumpPhiGrad c a v r z = (-6 / r) • (B z • u z) + bumpS c r z ^ 3 • v := by
    intro z; simp only [bumpPhiGrad, B, u, smul_smul]; congr 2; field_simp [hr.ne']
  have hB_le : ∀ z, |B z| ≤ M := fun z ↦ by
    by_cases hz : ‖z - c‖ < r
    · rw [show B z = bumpS c r z ^ 2 * (a + ⟪v, z - c⟫_ℝ) from rfl, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul (pow_le_one₀ (bumpS_nonneg c r z) (bumpS_le_one c r z) (n := 2))
        (abs_aff_le_of_lt hz) (abs_nonneg _) (by norm_num)).trans (one_mul M).le
    · simp only [B, bumpS_eq_zero_of_le hr (not_lt.mp hz), ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, abs_zero]; positivity
  have hlt : ∀ a' b' : E, ‖a' - c‖ < r →
      ‖B a' • u a' - B b' • u b'‖ ≤ ((5 / r) * M + ‖v‖) * ‖a' - b'‖ := fun x' y' hx_lt ↦ by
    have hux : ‖u x'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hr, mul_one]
      exact hx_lt.le
    have hBdiff : |B x' - B y'| ≤ ((4 / r) * M + ‖v‖) * ‖x' - y'‖ := by
      have hsub_in : ⟪v, x' - c⟫_ℝ - ⟪v, y' - c⟫_ℝ = ⟪v, x' - y'⟫_ℝ := by
        rw [← inner_sub_right, show (x' - c) - (y' - c) = x' - y' by abel]
      have hpoly : B x' - B y' = (bumpS c r x' ^ 2 - bumpS c r y' ^ 2) * (a + ⟪v, x' - c⟫_ℝ) +
          bumpS c r y' ^ 2 * ⟪v, x' - y'⟫_ℝ := by dsimp only [B]; rw [← hsub_in]; ring
      have ht1 : |(bumpS c r x' ^ 2 - bumpS c r y' ^ 2) * (a + ⟪v, x' - c⟫_ℝ)| ≤
          (4 / r) * ‖x' - y'‖ * M := by
        rw [abs_mul]; exact mul_le_mul (abs_bumpS_sq_sub_le (c := c) hr x' y')
          (abs_aff_le_of_lt hx_lt) (abs_nonneg _) (by positivity)
      have ht2 : |bumpS c r y' ^ 2 * ⟪v, x' - y'⟫_ℝ| ≤ 1 * (‖v‖ * ‖x' - y'‖) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (pow_le_one₀ (bumpS_nonneg c r y') (bumpS_le_one c r y'))
          (abs_real_inner_le_norm v (x' - y')) (abs_nonneg _) (by norm_num)
      rw [hpoly]; exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans (by ring_nf; rfl))
    have hudiff : ‖u x' - u y'‖ = (1 / r) * ‖x' - y'‖ := by
      rw [show u x' - u y' = (1 / r) • (x' - y') by simp only [u, ← smul_sub]; congr 1; abel,
        norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [show B x' • u x' - B y' • u y' = (B x' - B y') • u x' + B y' • (u x' - u y') by
      rw [sub_smul, smul_sub]; abel]
    calc ‖(B x' - B y') • u x' + B y' • (u x' - u y')‖
        ≤ ‖(B x' - B y') • u x'‖ + ‖B y' • (u x' - u y')‖ := norm_add_le _ _
      _ = |B x' - B y'| * ‖u x'‖ + |B y'| * ‖u x' - u y'‖ := by
          rw [norm_smul (B x' - B y') (u x'), norm_smul (B y') (u x' - u y'),
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (((4 / r) * M + ‖v‖) * ‖x' - y'‖) * 1 + M * ((1 / r) * ‖x' - y'‖) :=
          add_le_add (mul_le_mul hBdiff hux (norm_nonneg _) (by positivity))
            (mul_le_mul (hB_le y') hudiff.le (norm_nonneg _) (by positivity))
      _ = ((5 / r) * M + ‖v‖) * ‖x' - y'‖ := by ring
  have hterm1 : ‖B x • u x - B y • u y‖ ≤ ((5 / r) * M + ‖v‖) * ‖x - y‖ := by
    by_cases hx : ‖x - c‖ < r
    · exact hlt x y hx
    · by_cases hy : ‖y - c‖ < r
      · rw [norm_sub_rev (B x • u x) (B y • u y), norm_sub_rev x y]; exact hlt y x hy
      · simp only [B, bumpS_eq_zero_of_le hr (not_lt.mp hx),
          bumpS_eq_zero_of_le hr (not_lt.mp hy), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul, zero_smul, sub_self, norm_zero]; positivity
  have hterm2 : ‖bumpS c r x ^ 3 • v - bumpS c r y ^ 3 • v‖ ≤ (6 * ‖v‖ / r) * ‖x - y‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (abs_bumpS_cube_sub_le (c := c) hr x y) (norm_nonneg v)
    linarith [show (6 / r) * ‖x - y‖ * ‖v‖ = (6 * ‖v‖ / r) * ‖x - y‖ by ring]
  rw [hgrad_eq x, hgrad_eq y]
  have h1 : ‖(-6 / r) • (B x • u x) - (-6 / r) • (B y • u y)‖ ≤
      (6 / r) * (((5 / r) * M + ‖v‖) * ‖x - y‖) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hterm1 (by positivity)
  calc ‖((-6 / r) • (B x • u x) + bumpS c r x ^ 3 • v) -
        ((-6 / r) • (B y • u y) + bumpS c r y ^ 3 • v)‖
      = ‖((-6 / r) • (B x • u x) - (-6 / r) • (B y • u y)) +
          (bumpS c r x ^ 3 • v - bumpS c r y ^ 3 • v)‖ := by congr 1; abel
    _ ≤ ‖(-6 / r) • (B x • u x) - (-6 / r) • (B y • u y)‖ +
          ‖bumpS c r x ^ 3 • v - bumpS c r y ^ 3 • v‖ := norm_add_le _ _
    _ ≤ (6 / r) * (((5 / r) * M + ‖v‖) * ‖x - y‖) + (6 * ‖v‖ / r) * ‖x - y‖ :=
          add_le_add h1 hterm2
    _ = K * ‖x - y‖ := by dsimp only [K]; ring

end InnerBump

section HilbertBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_bumpPhi {c : E} (a : ℝ) (v : E) (r : ℝ) (x : E) :
    HasGradientAt (bumpPhi c a v r) (bumpPhiGrad c a v r x) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hnsq : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) ((2 : ℕ) • innerSL ℝ (x - c)) x := by
    simpa [Function.comp_def] using ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x hsub
  have harg : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2 / r ^ 2)
      ((r ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (x - c))) x := by
    simpa [div_eq_inv_mul] using hnsq.const_mul (r ^ 2)⁻¹
  have hcub := (hasDerivAt_bumpCubic (‖x - c‖ ^ 2 / r ^ 2)).comp_hasFDerivAt x harg
  have haff : HasFDerivAt (fun y : E ↦ a + ⟪v, y - c⟫_ℝ) (innerSL ℝ v) x := by
    have heq : (fun y : E ↦ ⟪v, y - c⟫_ℝ) = fun y ↦ innerSL ℝ v y - innerSL ℝ v c :=
      funext fun y ↦ by simp [inner_sub_right]
    exact ((heq ▸ (innerSL ℝ v).hasFDerivAt.sub_const _)).const_add a
  have hmul : HasFDerivAt (bumpPhi c a v r)
      (bumpCubic (‖x - c‖ ^ 2 / r ^ 2) • (innerSL ℝ v) +
        (a + ⟪v, x - c⟫_ℝ) •
          (bumpCubicDeriv (‖x - c‖ ^ 2 / r ^ 2) •
            ((r ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (x - c))))) x :=
    hcub.mul haff
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmul.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, two_smul, bumpPhiGrad, bumpCubic, bumpCubicDeriv, bumpS]
  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
  ring

private noncomputable def interpObj {m : ℕ} (C₀ : ℝ) (xs : Fin m → E) (fvals : Fin m → ℝ)
    (gs : Fin m → E) (r : ℝ) (x : E) : ℝ :=
  C₀ + (1 / 2 : ℝ) * ‖x‖ ^ 2 +
    ∑ i : Fin m, bumpPhi (xs i) (fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2) (gs i - xs i) r x

private noncomputable def interpGrad {m : ℕ} (C₀ : ℝ) (xs : Fin m → E) (fvals : Fin m → ℝ)
    (gs : Fin m → E) (r : ℝ) (x : E) : E :=
  x + ∑ i : Fin m, bumpPhiGrad (xs i) (fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2) (gs i - xs i) r x

private lemma hasGradientAt_half_norm_sq (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ E x := by
    ext v; simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]; ring
  exact hasGradientAt_iff_hasFDerivAt.mpr (hsmul ▸ h2)

private lemma hasGradientAt_interpObj {m : ℕ} (C₀ : ℝ) (xs : Fin m → E) (fvals : Fin m → ℝ)
    (gs : Fin m → E) (r : ℝ) (x : E) :
    HasGradientAt (interpObj C₀ xs fvals gs r) (interpGrad C₀ xs fvals gs r x) x := by
  have hquad : HasFDerivAt (fun z : E ↦ C₀ + (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    ((hasGradientAt_half_norm_sq x).hasFDerivAt).const_add C₀
  have hsum_fd : HasFDerivAt
      (fun z : E ↦ ∑ i : Fin m,
        bumpPhi (xs i) (fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2) (gs i - xs i) r z)
      (∑ i : Fin m, innerSL ℝ
        (bumpPhiGrad (xs i) (fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2) (gs i - xs i) r x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hasGradientAt_bumpPhi _ _ r x).hasFDerivAt
  have hdual : innerSL ℝ x + ∑ i : Fin m, innerSL ℝ
      (bumpPhiGrad (xs i) (fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2) (gs i - xs i) r x) =
      InnerProductSpace.toDual ℝ E (interpGrad C₀ xs fvals gs r x) := by
    ext w
    simp [interpGrad]
  exact hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hquad.add hsum_fd)

private lemma interpObj_props {m : ℕ} (C₀ : ℝ) (xs : Fin m → E) (fvals : Fin m → ℝ)
    (gs : Fin m → E) {r : ℝ} (hr : 0 < r) (hsep : ∀ i j : Fin m, i ≠ j → 2 * r ≤ ‖xs i - xs j‖) :
    let f := interpObj C₀ xs fvals gs r
    ContDiff ℝ 1 f ∧
      (∃ L : ℝ, 0 < L ∧ TauCeti.HasLipschitzGrad L f (∇ f)) ∧
      (∀ x₀ ηBar, Bornology.IsBounded (smcgLevelSet f x₀ ηBar)) ∧
      (∀ i, f (xs i) = fvals i) ∧
      (∀ i, ∇ f (xs i) = gs i) := by
  dsimp only
  let f := interpObj C₀ xs fvals gs r
  let g := interpGrad C₀ xs fvals gs r
  let a : Fin m → ℝ := fun i ↦ fvals i - C₀ - (1 / 2 : ℝ) * ‖xs i‖ ^ 2
  let v : Fin m → E := fun i ↦ gs i - xs i
  have hg : ∀ x, HasGradientAt f (g x) x := fun x ↦ hasGradientAt_interpObj C₀ xs fvals gs r x
  have hgrad_eq : ∇ f = g := funext fun x ↦ (hg x).gradient
  choose K hKnn hKlip using fun i : Fin m ↦ norm_bumpPhiGrad_sub_le (E := E) (a i) (v i) hr
  let L : ℝ := 1 + ∑ i : Fin m, K i
  have hLpos : 0 < L := by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hKnn i]
  have hsmooth : TauCeti.HasLipschitzGrad L f (∇ f) := by
    rw [TauCeti.hasLipschitzGrad_iff, hgrad_eq]
    refine ⟨hLpos.le, fun x ↦ (hg x).hasFDerivAt, fun x y ↦ ?_⟩
    have hdiff : g x - g y = (x - y) +
        ∑ i : Fin m, (bumpPhiGrad (xs i) (a i) (v i) r x -
          bumpPhiGrad (xs i) (a i) (v i) r y) := by
      simp only [g, interpGrad, a, v, Finset.sum_sub_distrib]; abel
    rw [hdiff]
    calc ‖(x - y) + ∑ i : Fin m, _‖
        ≤ ‖x - y‖ + ∑ i : Fin m, ‖_‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ‖x - y‖ + ∑ i : Fin m, K i * ‖x - y‖ :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hKlip i x y)
      _ = L * ‖x - y‖ := by rw [← Finset.sum_mul]; dsimp only [L]; ring
  have hcd : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨fun x ↦ innerSL ℝ (∇ f x),
      (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.comp hsmooth.continuous_grad,
      hsmooth.hasFDerivAt⟩
  have hbdd : ∀ x₀ ηBar, Bornology.IsBounded (smcgLevelSet f x₀ ηBar) := fun x₀ ηBar ↦ by
    let Msum : ℝ := ∑ i : Fin m, (|a i| + ‖v i‖ * r)
    have hMsum_le : ∀ x : E, |∑ i : Fin m, bumpPhi (xs i) (a i) (v i) r x| ≤ Msum := fun x ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_bumpPhi_le _ _ hr x)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 + 2 * (f x₀ + ∑' k : ℕ, ηBar k - C₀ + Msum), fun x hx ↦ ?_⟩
    rw [mem_smcgLevelSet_iff] at hx
    have hsum_low : -Msum ≤ ∑ i : Fin m, bumpPhi (xs i) (a i) (v i) r x :=
      (neg_le_neg (hMsum_le x)).trans (neg_abs_le _)
    have hnsq : ‖x‖ ^ 2 ≤ 2 * (f x₀ + ∑' k : ℕ, ηBar k - C₀ + Msum) := by
      have hf_def : f x = C₀ + (1 / 2 : ℝ) * ‖x‖ ^ 2 +
          ∑ i : Fin m, bumpPhi (xs i) (a i) (v i) r x := rfl
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have hval : ∀ i, f (xs i) = fvals i := fun i ↦ by
    have hsum : ∑ j : Fin m, bumpPhi (xs j) (a j) (v j) r (xs i) = a i := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦
          bumpPhi_eq_zero_of_le hr (by linarith [hsep i j hji.symm]),
        bumpPhi_self]
    change C₀ + (1 / 2 : ℝ) * ‖xs i‖ ^ 2 + _ = fvals i
    rw [hsum]; dsimp only [a]; ring
  have hgrad_at : ∀ i, ∇ f (xs i) = gs i := fun i ↦ by
    rw [hgrad_eq]
    have hsum : ∑ j : Fin m, bumpPhiGrad (xs j) (a j) (v j) r (xs i) = v i := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦
          bumpPhiGrad_eq_zero_of_le hr (by linarith [hsep i j hji.symm]),
        bumpPhiGrad_self]
    change xs i + _ = gs i
    rw [hsum]; dsimp only [v]; abel
  exact ⟨hcd, ⟨L, hLpos, hsmooth⟩, hbdd, hval, hgrad_at⟩

end HilbertBump

end BumpInterpolation

section Vec2Helpers

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
private lemma vec2_eq_self (z : EuclideanSpace ℝ (Fin 2)) : z = vec2 (z 0) (z 1) := by
  ext i; fin_cases i <;> rfl
private lemma vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> rfl
private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> rfl
private lemma vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by ext i; fin_cases i <;> rfl
private lemma vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> rfl
private lemma vec2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [vec2, Fin.sum_univ_two, dotProduct]; ring
private lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec2_inner]; ring

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have hsq : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs]; conv_rhs => rw [vec2_eq_self z, vec2_norm_sq]
    fin_cases i
    · change z 0 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2; linarith [sq_nonneg (z 1)]
    · change z 1 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2; linarith [sq_nonneg (z 0)]
  nlinarith [abs_nonneg (z i), norm_nonneg z]

private lemma isSMCGAssumption_geomTwo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ : E} {L : ℝ}
    (hcd : ContDiff ℝ 1 f) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hbdd : Bornology.IsBounded (smcgLevelSet f x₀ fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)) :
    IsSMCGAssumption f (∇ f) x₀ (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) L := by
  rw [isSMCGAssumption_iff]
  exact ⟨hcd, fun _ ↦ by positivity, summable_geometric_two, hbdd, hL, hsmooth⟩

end Vec2Helpers

section NonVacuity

/-- **Non-vacuity witness**: all standing parameter, smoothness, level-set, search-direction,
curvature, and improved Wolfe line-search hypotheses (`\label{Assumption}`,
`\eqref{eq:Truconditon2}`, `\eqref{eq:Daiimprlinsear1}`–`\eqref{eq:Daiimprlinsear2}`, and
`s_k^T y_k > 0`) are jointly inhabited on `f x = (1 / 2) * ‖x‖ ^ 2` over
`EuclideanSpace ℝ (Fin 2)`. -/
theorem standingHypotheses_nonvacuous :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (ηBar : ℕ → ℝ) (L : ℝ) (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ)
      (ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ δ σ ε : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      (0 < δ ∧ δ < σ ∧ σ < 1) ∧ 0 < ε ∧
      IsSMCGAssumption f (∇ f) x₀ ηBar L ∧
      x 0 = x₀ ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧
      d 0 = -∇ f (x 0) ∧
      (∀ k choice,
        d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
          (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) choice)
          ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂) ∧
      (∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k)) ∧
      (∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E := EuclideanSpace.single 0 1
  let x₀ : E := e₀
  let ηBar : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let L : ℝ := 1
  let x : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let d : ℕ → E := fun k ↦ -x k
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let ξ₁ : ℝ := 3 / 4; let ξ₂ : ℝ := 1 / 2; let ξbar₂ : ℝ := 9 / 10; let ξbbar₂ : ℝ := 1 / 5
  let η₁ : ℝ := 99 / 100; let η₂ : ℝ := 1 / 2; let δ : ℝ := 1 / 4; let σ : ℝ := 3 / 4
  let ε : ℝ := 1
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hx_norm : ∀ k, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hsmooth : TauCeti.HasLipschitzGrad L f (∇ f) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [L], fun z ↦ ?_, fun u v ↦ ?_⟩
    · rw [hgrad z]; exact (hasGradientAt_half_norm_sq z).hasFDerivAt
    · rw [hgrad u, hgrad v, show L = 1 from rfl, one_mul]
  have hcd : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨fun z ↦ innerSL ℝ (∇ f z),
      (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.comp hsmooth.continuous_grad,
      hsmooth.hasFDerivAt⟩
  have hbdd : Bornology.IsBounded (smcgLevelSet f x₀ ηBar) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨3, fun z hz ↦ ?_⟩
    rw [mem_smcgLevelSet_iff, show f x₀ = 1 / 2 by dsimp only [f, x₀]; rw [he₀_norm]; norm_num,
      tsum_geometric_two] at hz
    have hsq : ‖z‖ ^ 2 ≤ 5 := by dsimp only [f] at hz; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg z]
  have hAssump : IsSMCGAssumption f (∇ f) x₀ ηBar L :=
    isSMCGAssumption_geomTwo hcd (by norm_num [L]) hsmooth hbdd
  have hstep : ∀ k, x (k + 1) = x k + α k • d k := fun k ↦ by
    dsimp only [x, d, α]; rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]; congr 1; ring
  have hdir : ∀ k choice,
      d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
        (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) choice)
        ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ := fun k choice ↦ by
    rw [smcgDir2_def, hgrad, hgrad]
    have hs_eq : x (k + 1) - x k = -x (k + 1) := by
      dsimp only [x]; rw [← sub_smul, pow_succ,
        show (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k =
          -((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) by ring, neg_smul]
    have homega : smcgOmegaBar (x (k + 1)) (x (k + 1) - x k) = 1 := by
      rw [smcgOmegaBar_def, hs_eq, inner_neg_right, neg_sq, real_inner_self_eq_norm_sq, norm_neg,
        ← sq, div_self (pow_ne_zero 2 (by rw [hx_norm]; positivity))]
    have hgt : ξ₁ < smcgOmegaBar (x (k + 1)) (x (k + 1) - x k) := by rw [homega]; norm_num [ξ₁]
    simp only [hgt, true_or, or_true, ↓reduceIte, d]
  have hwolfe : ∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k) := fun k ↦ by
    rw [isImprovedWolfeStep_iff, hgrad, hgrad, ← hstep k]
    have hf1 : f (x (k + 1)) = (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      dsimp only [f]; rw [hx_norm (k + 1), pow_succ]; ring
    have hf0 : f (x k) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by dsimp only [f]; rw [hx_norm k]
    have hgd : ⟪x k, d k⟫_ℝ = -((1 / 2 : ℝ) ^ k) ^ 2 := by
      dsimp only [d]; rw [inner_neg_right, real_inner_self_eq_norm_sq, hx_norm k]
    have hinner1 : ⟪x (k + 1), d k⟫_ℝ = -(1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      dsimp only [d, x]; rw [inner_neg_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₀_norm, conj_trivial, pow_succ]; ring
    have hnn : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    have hη : 0 < (1 / 2 : ℝ) ^ k := by positivity
    refine ⟨by norm_num [α], ?_, ?_⟩
    · rw [← min_add_add_left]; refine le_min ?_ ?_
      · rw [hf1, hf0, abs_of_nonneg (by positivity)]; dsimp only [ε]; linarith
      · rw [hf1, hf0, hgd]; dsimp only [δ, α, ηBar]; linarith
    · rw [hinner1, hgd]; dsimp only [σ]; linarith
  have hcurv : ∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ := fun k ↦ by
    rw [hgrad, hgrad, real_inner_self_eq_norm_sq, hstep k, add_sub_cancel_left,
      norm_smul (α k) (d k)]; dsimp only [α, d]
    rw [Real.norm_of_nonneg (by norm_num), norm_neg, hx_norm]; positivity
  exact ⟨f, x₀, ηBar, L, x, d, α, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ, ε,
    by norm_num [ξ₁], by norm_num [ξ₂], by norm_num [ξbar₂], by norm_num [ξbbar₂, ξbar₂],
    by norm_num [η₂], by norm_num [η₂, η₁], by norm_num [δ, σ], by norm_num [ε],
    hAssump, by simp [x, x₀], hstep, by rw [hgrad], hdir, hwolfe, hcurv⟩

end NonVacuity

section Disproof1

/-- **Case 2 refutation of `\label{LemmaSuffDesc2}` (`ProSMCG.tex:667-673`) for all three scaling
choices `τ_k ∈ {τ_k^B, τ_k^H, 1}`**: there exist a `C¹` objective `f` on
`EuclideanSpace ℝ (Fin 2)` satisfying all parts of `IsSMCGAssumption`, admissible algorithm
parameters, and points `x₀, x₁` with `0 < ⟪x₁ - x₀, ∇ f x₁ - ∇ f x₀⟫_ℝ`,
such that for every `choice : TauChoice` and every `k ≥ 1`, the truncated restarted search
direction `d k = smcgDir2 ...` satisfies `0 < ⟪∇ f x₁, d k⟫_ℝ`, refuting `∃ c > 0, ... ≤ -c ‖g₁‖^2`.
-/
theorem not_lemmaSuffDesc2_all_tau :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 2))
      (ηBar : ℕ → ℝ) (L ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      IsSMCGAssumption f (∇ f) x₀ ηBar L ∧
      0 < ⟪x₁ - x₀, ∇ f x₁ - ∇ f x₀⟫_ℝ ∧
      ∇ f x₁ ≠ 0 ∧
      ∀ (k : ℕ) (choice : TauChoice), 1 ≤ k →
        let s₀ := x₁ - x₀
        let y₀ := ∇ f x₁ - ∇ f x₀
        let d := smcgDir2 k (∇ f x₁) (∇ f x₀) s₀ y₀
          (smcgTau s₀ y₀ choice) ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂
        0 < ⟪∇ f x₁, d⟫_ℝ ∧ ¬ ∃ c : ℝ, 0 < c ∧ ⟪∇ f x₁, d⟫_ℝ ≤ -c * ‖∇ f x₁‖ ^ 2 := by
  let x₀ := vec2 0 0; let x₁ := vec2 1 0
  let g₀ := vec2 (-1 / 100) (-493 / 500); let g₁ := vec2 (1 / 100) (7 / 500)
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let fvals : Fin 2 → ℝ := ![0, 0]
  let gs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![g₀, g₁]
  let r : ℝ := 1 / 4
  have hsep : ∀ i j : Fin 2, i ≠ j → 2 * r ≤ ‖xs i - xs j‖ := by
    have hnorm : ‖x₀ - x₁‖ = 1 := by
      have hsq : ‖x₀ - x₁‖ ^ 2 = 1 := by simp [x₀, x₁, vec2_sub, vec2_norm_sq]
      nlinarith [norm_nonneg (x₀ - x₁)]
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 2 * r ≤ ‖x₀ - x₁‖; rw [hnorm]; norm_num [r]
    · change 2 * r ≤ ‖x₁ - x₀‖; rw [norm_sub_rev, hnorm]; norm_num [r]
    · exact absurd rfl hij
  let f := interpObj 0 xs fvals gs r
  obtain ⟨hcd, ⟨L, hLpos, hsmooth⟩, hbdd, _, hgrad⟩ :=
    interpObj_props 0 xs fvals gs (by norm_num [r]) hsep
  let ηBar : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hAssump : IsSMCGAssumption f (∇ f) x₀ ηBar L :=
    isSMCGAssumption_geomTwo hcd hLpos hsmooth (hbdd x₀ ηBar)
  have hg0 : ∇ f x₀ = g₀ := hgrad 0; have hg1 : ∇ f x₁ = g₁ := hgrad 1
  let s₀ := x₁ - x₀; let y₀ := ∇ f x₁ - ∇ f x₀
  have hs0 : s₀ = vec2 1 0 := by simp [s₀, x₁, x₀, vec2_sub]
  have hy0 : y₀ = vec2 (1 / 50) 1 := by simp [y₀, hg1, hg0, g₁, g₀, vec2_sub]; norm_num
  have hsy_pos : 0 < ⟪s₀, y₀⟫_ℝ := by rw [hs0, hy0, vec2_inner]; norm_num
  have hg1_ne : ∇ f x₁ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hg1 ▸ h0)
    simp [g₁, vec2_zero] at this
  let ξ₁ : ℝ := 3 / 4; let ξ₂ : ℝ := 1 / 2; let ξbar₂ : ℝ := 9 / 10
  let ξbbar₂ : ℝ := 1 / 5; let η₁ : ℝ := 99 / 100; let η₂ : ℝ := 1 / 2
  refine ⟨f, x₀, x₁, ηBar, L, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hAssump, hsy_pos, hg1_ne, ?_⟩
  intro k choice hk; dsimp only
  change 0 < ⟪∇ f x₁, smcgDir2 k (∇ f x₁) (∇ f x₀) s₀ y₀
    (smcgTau s₀ y₀ choice) ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂⟫_ℝ ∧ _
  have homega : smcgOmegaBar g₁ s₀ = 25 / 74 := by
    rw [smcgOmegaBar_def, hs0]; dsimp only [g₁]
    rw [vec2_inner, vec2_norm_sq, vec2_norm_sq]; norm_num
  have hnot_omega : ¬ (ξ₁ < smcgOmegaBar g₁ s₀) := by rw [homega]; norm_num [ξ₁]
  have hnot_restart : ¬ smcgRestartCond g₁ g₀ η₁ η₂ := by
    rw [smcgRestartCond_iff]; dsimp only [g₁, g₀, η₁, η₂]; rw [vec2_inner, vec2_norm_sq]; norm_num
  have hu : smcgU g₁ s₀ y₀ = 243 / 7 := by
    rw [smcgU_def, smcgDelta_def, hs0, hy0]; dsimp only [g₁]
    simp only [vec2_inner, vec2_norm_sq]; norm_num
  have hgs_pos : ¬ (⟪g₁, s₀⟫_ℝ ≤ 0) := by
    rw [hs0]; dsimp only [g₁]; rw [vec2_inner]; norm_num
  have heta : smcgEta g₁ s₀ y₀ ξ₂ ξbar₂ ξbbar₂ = -9 / 1000 := by
    rw [smcgEta_def, smcgTruncL_def]; split_ifs with h
    · exact absurd h hgs_pos
    · rw [hu, homega, hs0]; dsimp only [g₁, ξbar₂, ξbbar₂]; rw [vec2_inner, vec2_norm_sq]; norm_num
  have hvbar : smcgVBar g₁ s₀ y₀ (smcgTau s₀ y₀ choice) ξ₂ ξbar₂ ξbbar₂ = -9 / 1000 := by
    rw [smcgVBar_def, heta]; apply max_eq_right
    rw [smcgV_def, smcgDelta_def]
    cases choice <;> [rw [smcgTau_tauB]; rw [smcgTau_tauH]; rw [smcgTau_tauOne]] <;>
      · rw [hs0, hy0]; dsimp only [g₁]; simp only [vec2_inner, vec2_norm_sq]; norm_num
  have hdir_val : smcgDir2 k (∇ f x₁) (∇ f x₀) s₀ y₀
      (smcgTau s₀ y₀ choice) ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ =
      (243 / 7 : ℝ) • g₁ + (-9 / 1000 : ℝ) • s₀ := by
    rw [smcgDir2_def, hg1, hg0]; split_ifs with hcond
    · exfalso; rcases hcond with rfl | h | h <;> [omega; exact hnot_omega h; exact hnot_restart h]
    · rw [hu, hvbar]
  have hinner_pos : 0 < ⟪∇ f x₁, smcgDir2 k (∇ f x₁) (∇ f x₀) s₀ y₀
      (smcgTau s₀ y₀ choice) ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂⟫_ℝ := by
    rw [hdir_val, hg1, inner_add_right, inner_smul_right, inner_smul_right, hs0]
    dsimp only [g₁]; rw [real_inner_self_eq_norm_sq, vec2_norm_sq, vec2_inner]; norm_num
  exact ⟨hinner_pos, fun ⟨c, hc, hle⟩ ↦
    by linarith [hle.trans (by nlinarith [sq_nonneg ‖∇ f x₁‖] : -c * ‖∇ f x₁‖ ^ 2 ≤ 0)]⟩

end Disproof1

section Disproof2

private noncomputable def fiveD1 : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-4538 / 2523) (-16 / 29)

private noncomputable def fiveD2 : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-201709384690452519 / 54899294612526822500)
    (-124015640896646453 / 7842756373218117500)

private noncomputable def fiveXs : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 0 0
  | 1 => vec2 (-10) 0
  | 2 => vec2 (-52729 / 5046) (-4 / 29)
  | 3 => vec2 (-52729 / 5046) (-4 / 29) + (50000 : ℝ) • fiveD2
  | 4 => vec2 (-52729 / 5046) (-4 / 29) + (50000 : ℝ) • fiveD2 +
      (1 / 100 : ℝ) • vec2 (1 / 4) 1

private noncomputable def fiveGs : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 (13 / 100) (12 / 25)
  | 2 => vec2 (-3 / 250) (-7 / 500)
  | 3 => vec2 (-1 / 4) (-1)
  | 4 => (1 / 10 ^ 6 : ℝ) • fiveXs 4

private noncomputable def fiveDs : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => -fiveGs 0
  | 1 => fiveD1
  | 2 => fiveD2
  | 3 => -fiveGs 3
  | 4 => -fiveGs 4

private noncomputable def fiveAlphas : Fin 5 → ℝ
  | 0 => 10
  | 1 => 1 / 4
  | 2 => 50000
  | 3 => 1 / 100
  | 4 => 10 ^ 6

private noncomputable def fiveBaseFvals : Fin 5 → ℝ
  | 0 => 0
  | 1 => -1
  | 2 => -51 / 50
  | 3 => 1 / 10
  | 4 => 9 / 100

private lemma fiveXs4_coords :
    fiveXs 4 0 = -52729 / 5046 +
      50000 * (-201709384690452519 / 54899294612526822500) + 1 / 400 ∧
    fiveXs 4 1 = -4 / 29 +
      50000 * (-124015640896646453 / 7842756373218117500) + 1 / 100 := by
  simp only [fiveXs, fiveD2, vec2_add, vec2_smul, vec2_zero, vec2_one]
  constructor <;> ring

private lemma fiveXs34_bounds :
    fiveXs 3 0 < -100 ∧ -300 < fiveXs 4 0 ∧ fiveXs 4 0 < -100 ∧
    -900 < fiveXs 4 1 ∧ fiveXs 4 1 < -700 := by
  have hx3 : fiveXs 3 0 = -52729 / 5046 +
      50000 * (-201709384690452519 / 54899294612526822500) := by
    simp [fiveXs, fiveD2, vec2_add, vec2_smul, vec2_zero]
  rcases fiveXs4_coords with ⟨h0, h1⟩
  rw [hx3, h0, h1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma fiveXs_sep :
    ∀ i j : Fin 5, i ≠ j → 2 * (1 / 200 : ℝ) ≤ ‖fiveXs i - fiveXs j‖ := by
  have hsq_ge : ∀ {u : EuclideanSpace ℝ (Fin 2)},
      (1 / 10000 : ℝ) ≤ ‖u‖ ^ 2 → 2 * (1 / 200 : ℝ) ≤ ‖u‖ := fun {u} hu ↦ by
    have : (1 / 100 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by linarith
    nlinarith [norm_nonneg u]
  have hsep_sb : ∀ {i j : Fin 5}, -20 < fiveXs i 0 → fiveXs j 0 < -100 →
      2 * (1 / 200 : ℝ) ≤ ‖fiveXs i - fiveXs j‖ := fun {i j} hi hj ↦ by
    have h2 : |fiveXs i 0 - fiveXs j 0| ≤ ‖fiveXs i - fiveXs j‖ := by
      simpa [PiLp.sub_apply] using abs_coord_le_norm (fiveXs i - fiveXs j) 0
    linarith [le_trans (by linarith : (80 : ℝ) ≤ fiveXs i 0 - fiveXs j 0) (le_abs_self _)]
  have h34 : 2 * (1 / 200 : ℝ) ≤ ‖fiveXs 3 - fiveXs 4‖ := by
    apply hsq_ge
    have hsub : fiveXs 3 - fiveXs 4 = vec2 (-1 / 400) (-1 / 100) := by
      simp only [fiveXs]; ext k; fin_cases k <;> simp [vec2_smul, vec2_zero, vec2_one] <;> ring
    rw [hsub, vec2_norm_sq]; norm_num
  have h012 : ∀ i : Fin 5, i.val ≤ 2 → -20 < fiveXs i 0 := fun i hi ↦ by
    fin_cases i <;> simp [fiveXs, vec2_zero] at hi ⊢ <;> norm_num
  have h34_hi : ∀ i : Fin 5, 3 ≤ i.val → fiveXs i 0 < -100 := fun i hi ↦ by
    fin_cases i <;>
      first | exact absurd hi (by decide) | exact fiveXs34_bounds.1 | exact fiveXs34_bounds.2.2.1
  intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
  have hne : iv ≠ jv := fun h ↦ hij (Fin.ext h)
  by_cases hi : iv ≤ 2 <;> by_cases hj : jv ≤ 2
  · rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl <;>
      rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2) with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne |
      (apply hsq_ge; simp [fiveXs, vec2_sub, vec2_norm_sq]; norm_num)
  · exact hsep_sb (h012 ⟨iv, hiv⟩ hi) (h34_hi ⟨jv, hjv⟩ (by change 3 ≤ jv; omega))
  · rw [norm_sub_rev]
    exact hsep_sb (h012 ⟨jv, hjv⟩ hj) (h34_hi ⟨iv, hiv⟩ (by change 3 ≤ iv; omega))
  · rcases (by omega : iv = 3 ∨ iv = 4) with rfl | rfl <;>
      rcases (by omega : jv = 3 ∨ jv = 4) with rfl | rfl
    all_goals first | exact absurd rfl hne | exact h34 | (rw [norm_sub_rev]; exact h34)

private lemma fiveCycle_steps :
    ∀ i : Fin 5, fiveXs ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ =
      fiveXs i + fiveAlphas i • fiveDs i := by
  intro i; fin_cases i
  · simp [fiveXs, fiveAlphas, fiveDs, fiveGs, vec2_add, vec2_neg, vec2_smul]
  · simp [fiveXs, fiveAlphas, fiveDs, fiveD1, vec2_add, vec2_smul]; norm_num
  · simp [fiveXs, fiveAlphas, fiveDs]
  · change fiveXs 4 = fiveXs 3 + fiveAlphas 3 • fiveDs 3
    simp only [fiveXs, fiveAlphas, fiveDs, fiveGs, vec2_neg]
    congr 2; ext k; fin_cases k <;> simp [vec2_zero, vec2_one]; norm_num
  · change fiveXs 0 = fiveXs 4 + fiveAlphas 4 • fiveDs 4
    simp only [fiveXs, fiveAlphas, fiveDs, fiveGs, smul_neg, smul_smul]
    norm_num; ext k; fin_cases k <;> simp [vec2_zero, vec2_one]

private lemma fiveCycle_d1_eq (k : ℕ) :
    smcgDir2 (k + 1) (fiveGs 1) (fiveGs 0) (fiveXs 1 - fiveXs 0) (fiveGs 1 - fiveGs 0) 1
      (3 / 4) (1 / 2) (9 / 10) (1 / 5) (99 / 100) (1 / 2) = fiveDs 1 := by
  have hs0 : fiveXs 1 - fiveXs 0 = vec2 (-10) 0 := by simp [fiveXs, vec2_sub]
  have hy0 : fiveGs 1 - fiveGs 0 = vec2 (-87 / 100) (12 / 25) := by
    simp [fiveGs, vec2_sub]; norm_num
  have homega : smcgOmegaBar (fiveGs 1) (fiveXs 1 - fiveXs 0) = 169 / 2473 := by
    rw [smcgOmegaBar_def, hs0]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  have hu : smcgU (fiveGs 1) (fiveXs 1 - fiveXs 0) (fiveGs 1 - fiveGs 0) = -100 / 87 := by
    rw [smcgU_def, smcgDelta_def, hs0, hy0]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  have hgs_le : ⟪fiveGs 1, fiveXs 1 - fiveXs 0⟫_ℝ ≤ 0 := by rw [hs0]; simp [fiveGs, vec2_inner]
  have heta : smcgEta (fiveGs 1) (fiveXs 1 - fiveXs 0) (fiveGs 1 - fiveGs 0)
      (1 / 2) (9 / 10) (1 / 5) = -13 / 2000 := by
    rw [smcgEta_def, smcgTruncL_def]; split_ifs with h
    · rw [hs0]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
    · exact absurd hgs_le h
  have hvbar : smcgVBar (fiveGs 1) (fiveXs 1 - fiveXs 0) (fiveGs 1 - fiveGs 0) 1
      (1 / 2) (9 / 10) (1 / 5) = 1387 / 8410 := by
    rw [smcgVBar_def, smcgV_def, smcgDelta_def, heta, hs0, hy0]
    simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  rw [smcgDir2_def]; split_ifs with hcond
  · exfalso; rcases hcond with h | h | h
    · exact Nat.succ_ne_zero k h
    · rw [homega] at h; norm_num at h
    · rw [smcgRestartCond_iff] at h; simp [fiveGs, vec2_inner, vec2_norm_sq] at h; norm_num at h
  · rw [hu, hvbar, hs0]; simp only [fiveDs, fiveD1, fiveGs, vec2_smul, vec2_add]
    ext j; fin_cases j <;> simp [vec2_zero, vec2_one] <;> norm_num

private lemma fiveCycle_d2_eq (k : ℕ) :
    smcgDir2 (k + 1) (fiveGs 2) (fiveGs 1) (fiveXs 2 - fiveXs 1) (fiveGs 2 - fiveGs 1) 1
      (3 / 4) (1 / 2) (9 / 10) (1 / 5) (99 / 100) (1 / 2) = fiveDs 2 := by
  have hs1 : fiveXs 2 - fiveXs 1 = vec2 (-2269 / 5046) (-4 / 29) := by
    simp [fiveXs, vec2_sub]; norm_num
  have hy1 : fiveGs 2 - fiveGs 1 = vec2 (-71 / 500) (-247 / 500) := by
    simp [fiveGs, vec2_sub]; norm_num
  have homega : smcgOmegaBar (fiveGs 2) (fiveXs 2 - fiveXs 1) = 341732196 / 478786045 := by
    rw [smcgOmegaBar_def, hs1]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  have hu : smcgU (fiveGs 2) (fiveXs 2 - fiveXs 1) (fiveGs 2 - fiveGs 1) =
      5548285345 / 3898559777 := by
    rw [smcgU_def, smcgDelta_def, hs1, hy1]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  have hgs_pos : ¬ (⟪fiveGs 2, fiveXs 2 - fiveXs 1⟫_ℝ ≤ 0) := by
    rw [hs1]; simp [fiveGs, vec2_inner]; norm_num
  have heta : smcgEta (fiveGs 2) (fiveXs 2 - fiveXs 1) (fiveGs 2 - fiveGs 1)
      (1 / 2) (9 / 10) (1 / 5) = -209880801 / 7040971250 := by
    rw [smcgEta_def, smcgTruncL_def]; split_ifs with h
    · exact absurd h hgs_pos
    · rw [hu, homega, hs1]; simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  have hvbar : smcgVBar (fiveGs 2) (fiveXs 2 - fiveXs 1) (fiveGs 2 - fiveGs 1) 1
      (1 / 2) (9 / 10) (1 / 5) = -209880801 / 7040971250 := by
    rw [smcgVBar_def, smcgV_def, smcgDelta_def, heta, hs1, hy1]
    simp [fiveGs, vec2_inner, vec2_norm_sq]; norm_num
  rw [smcgDir2_def]; split_ifs with hcond
  · exfalso; rcases hcond with h | h | h
    · exact Nat.succ_ne_zero k h
    · rw [homega] at h; norm_num at h
    · rw [smcgRestartCond_iff] at h; simp [fiveGs, vec2_inner, vec2_norm_sq] at h; norm_num at h
  · rw [hu, hvbar, hs1]; simp only [fiveDs, fiveD2, fiveGs, vec2_smul, vec2_add]
    ext j; fin_cases j <;> simp [vec2_zero, vec2_one] <;> norm_num

private lemma fiveCycle_dirs :
    ∀ k : ℕ, fiveDs ⟨(k + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ =
      smcgDir2 (k + 1) (fiveGs ⟨(k + 1) % 5, Nat.mod_lt _ (by norm_num)⟩)
        (fiveGs ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩)
        (fiveXs ⟨(k + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ -
          fiveXs ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩)
        (fiveGs ⟨(k + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ -
          fiveGs ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩)
        1 (3 / 4) (1 / 2) (9 / 10) (1 / 5) (99 / 100) (1 / 2) := by
  intro k
  have hg4 : fiveGs 4 = (1 / 10 ^ 6 : ℝ) • vec2 (fiveXs 4 0) (fiveXs 4 1) := by
    dsimp only [fiveGs]; rw [← vec2_eq_self (fiveXs 4)]
  rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
    h0 | h0 | h0 | h0 | h0
  · have h1 : (k + 1) % 5 = 1 := by omega
    simp only [h0, h1]; exact (fiveCycle_d1_eq k).symm
  · have h1 : (k + 1) % 5 = 2 := by omega
    simp only [h0, h1]; exact (fiveCycle_d2_eq k).symm
  · have h1 : (k + 1) % 5 = 3 := by omega
    simp only [h0, h1]; rw [smcgDir2_def]
    have homega : (3 / 4 : ℝ) < smcgOmegaBar (fiveGs 3) (fiveXs 3 - fiveXs 2) := by
      rw [smcgOmegaBar_def, show fiveXs 3 - fiveXs 2 = (50000 : ℝ) • fiveD2 by simp [fiveXs],
        fiveGs, fiveD2, vec2_smul, vec2_inner, vec2_norm_sq, vec2_norm_sq]
      rw [lt_div_iff₀ (by positivity)]; norm_num
    split_ifs with hcond <;> [rfl; exact absurd (Or.inr (Or.inl homega)) hcond]
  · have h1 : (k + 1) % 5 = 4 := by omega
    simp only [h0, h1]; rw [smcgDir2_def]
    have hs3 : fiveXs 4 - fiveXs 3 = (1 / 100 : ℝ) • vec2 (1 / 4) 1 := by simp [fiveXs]
    have homega : (3 / 4 : ℝ) < smcgOmegaBar (fiveGs 4) (fiveXs 4 - fiveXs 3) := by
      have hb := fiveXs34_bounds
      rw [smcgOmegaBar_def, hs3, hg4, vec2_smul, vec2_smul, vec2_inner, vec2_norm_sq, vec2_norm_sq]
      rw [lt_div_iff₀ (by nlinarith [hb.2.2.1])]
      nlinarith [hb.2.2.1, hb.2.2.2.2]
    split_ifs with hcond <;> [rfl; exact absurd (Or.inr (Or.inl homega)) hcond]
  · have h1 : (k + 1) % 5 = 0 := by omega
    simp only [h0, h1]; rw [smcgDir2_def]
    have hrest : smcgRestartCond (fiveGs 0) (fiveGs 4) (99 / 100) (1 / 2) := by
      rw [smcgRestartCond_iff, hg4]; dsimp only [fiveGs]
      rw [vec2_smul, vec2_inner, vec2_norm_sq, fiveXs4_coords.1]; constructor <;> norm_num
    split_ifs with hcond <;> [rfl; exact absurd (Or.inr (Or.inr hrest)) hcond]

private lemma fiveCycle_sy_pos :
    ∀ i : Fin 5, 0 < ⟪fiveXs ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ - fiveXs i,
      fiveGs ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ - fiveGs i⟫_ℝ := by
  have hb := fiveXs34_bounds
  intro i; fin_cases i <;> dsimp only
  · simp [fiveXs, fiveGs, vec2_sub, vec2_inner]; norm_num
  · simp [fiveXs, fiveGs, vec2_sub, vec2_inner]; norm_num
  · simp [fiveXs, fiveGs, fiveD2, vec2_sub, vec2_smul, vec2_inner]; norm_num
  · change 0 < ⟪fiveXs 4 - fiveXs 3, fiveGs 4 - fiveGs 3⟫_ℝ
    have hs3 : fiveXs 4 - fiveXs 3 = vec2 (1 / 400) (1 / 100) := by
      simp only [fiveXs]; ext j; fin_cases j <;> simp [vec2_smul, vec2_zero, vec2_one]; ring
    have hy3 : fiveGs 4 - fiveGs 3 =
        vec2 (fiveXs 4 0 / 10 ^ 6 + 1 / 4) (fiveXs 4 1 / 10 ^ 6 + 1) := by
      dsimp only [fiveGs]; conv_lhs => rw [vec2_eq_self (fiveXs 4)]
      rw [vec2_smul, vec2_sub]; congr 1 <;> ring
    rw [hs3, hy3, vec2_inner]; nlinarith [hb.2.2.1, hb.2.2.2.2]
  · dsimp only [fiveGs]
    change 0 < ⟪vec2 0 0 - fiveXs 4, vec2 1 0 - (1 / 10 ^ 6 : ℝ) • fiveXs 4⟫_ℝ
    rw [vec2_eq_self (fiveXs 4), vec2_smul, vec2_sub, vec2_sub, vec2_inner]
    nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]

private lemma fiveCycle_curv :
    ∀ i : Fin 5, (17 / 20 : ℝ) * ⟪fiveGs i, fiveDs i⟫_ℝ ≤
      ⟪fiveGs ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩, fiveDs i⟫_ℝ := by
  have hb := fiveXs34_bounds
  intro i; fin_cases i <;> dsimp only
  · simp [fiveGs, fiveDs, vec2_neg, vec2_inner]; norm_num
  · simp [fiveGs, fiveDs, fiveD1, vec2_inner]; norm_num
  · simp [fiveGs, fiveDs, fiveD2, vec2_inner]; norm_num
  all_goals
    dsimp only [fiveDs, fiveGs]
    rw [vec2_eq_self (fiveXs 4), vec2_smul, vec2_neg, vec2_inner, vec2_inner]
    nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]

private lemma fiveCycle_armijo :
    ∀ i : Fin 5,
      fiveBaseFvals ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ - fiveBaseFvals i ≤
        (1 / 10 : ℝ) * fiveAlphas i * ⟪fiveGs i, fiveDs i⟫_ℝ := by
  have hb := fiveXs34_bounds
  intro i; fin_cases i <;> dsimp only
  · simp [fiveBaseFvals, fiveAlphas, fiveDs, fiveGs, vec2_neg, vec2_inner]
  · simp [fiveBaseFvals, fiveAlphas, fiveDs, fiveD1, fiveGs, vec2_inner]; norm_num
  · simp [fiveBaseFvals, fiveAlphas, fiveDs, fiveD2, fiveGs, vec2_inner]; norm_num
  · simp [fiveBaseFvals, fiveAlphas, fiveDs, fiveGs, vec2_neg, vec2_inner]; norm_num
  · dsimp only [fiveBaseFvals, fiveAlphas, fiveDs, fiveGs]
    rw [vec2_eq_self (fiveXs 4), vec2_smul, vec2_neg, vec2_inner]
    nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]

private lemma fiveCycle_counterexample {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ)
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α ηBar : ℕ → ℝ)
      (ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ δ σ γ₁ : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      (0 < δ ∧ δ < σ ∧ σ < 1) ∧ IsSMCGAssumption f (∇ f) (x 0) ηBar L ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧ d 0 = -∇ f (x 0) ∧
      (∀ k, d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
        (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) TauChoice.tauOne)
        ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂) ∧
      (∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k)) ∧
      (∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) ∧
      (∀ k, d k ≠ 0) ∧ (0 < γ₁ ∧ ∀ k, γ₁ ≤ ‖∇ f (x k)‖) ∧ 0 < ⟪∇ f (x 2), d 2⟫_ℝ ∧
      ¬ Summable (fun k : ℕ ↦ ‖(‖d (k + 1)‖⁻¹ • d (k + 1)) - (‖d k‖⁻¹ • d k)‖ ^ 2) ∧
      Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0 := by
  let C₀ : ℝ := 2 / ε + 2
  let fvals : Fin 5 → ℝ := fun i ↦ C₀ + fiveBaseFvals i
  let f := interpObj C₀ fiveXs fvals fiveGs (1 / 200)
  obtain ⟨hcd, ⟨L, hLpos, hsmooth⟩, hbdd, hval, hgrad⟩ :=
    interpObj_props C₀ fiveXs fvals fiveGs (by norm_num) fiveXs_sep
  let idx : ℕ → Fin 5 := fun k ↦ ⟨k % 5, Nat.mod_lt k (by norm_num)⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ fiveXs (idx k)
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ fiveDs (idx k)
  let α : ℕ → ℝ := fun k ↦ fiveAlphas (idx k)
  let ηBar : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hAssump : IsSMCGAssumption f (∇ f) (x 0) ηBar L :=
    isSMCGAssumption_geomTwo hcd hLpos hsmooth (hbdd (x 0) ηBar)
  have hidx_succ : ∀ k : ℕ, idx (k + 1) = ⟨((idx k).val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ :=
    fun k ↦ Fin.ext (by simp [idx, Nat.add_mod])
  have hstep : ∀ k, x (k + 1) = x k + α k • d k := fun k ↦ by
    dsimp only [x, d, α]; rw [hidx_succ k]; exact fiveCycle_steps (idx k)
  have hd0 : d 0 = -∇ f (x 0) := by dsimp only [d, x, idx]; rw [hgrad]; rfl
  have hdir : ∀ k, d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
      (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
      (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) TauChoice.tauOne)
      (3 / 4) (1 / 2) (9 / 10) (1 / 5) (99 / 100) (1 / 2) := fun k ↦ by
    rw [smcgTau_tauOne]; dsimp only [d, x]; rw [hgrad, hgrad]; exact fiveCycle_dirs k
  have hwolfe : ∀ k,
      IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε (1 / 10) (17 / 20) (ηBar k) := fun k ↦ by
    rw [isImprovedWolfeStep_iff, ← hstep k]; dsimp only [x, d, α, f]
    rw [hgrad, hgrad, hval, hval, hidx_succ k]
    have hα_pos : 0 < fiveAlphas (idx k) := by
      generalize idx k = i; fin_cases i <;> simp [fiveAlphas]
    refine ⟨hα_pos, ?_, fiveCycle_curv (idx k)⟩
    rw [← min_add_add_left]; refine le_min ?_ ?_
    · have hbase : -2 ≤ fiveBaseFvals (idx k) ∧
          fiveBaseFvals ⟨((idx k).val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ -
            fiveBaseFvals (idx k) ≤ 2 := by
        generalize idx k = i; fin_cases i <;> simp [fiveBaseFvals] <;> norm_num
      have hf_ge : 2 / ε ≤ fvals (idx k) := by dsimp only [fvals, C₀]; linarith [hbase.1]
      have hε_prod : 2 ≤ ε * |fvals (idx k)| := by
        rw [abs_of_nonneg (le_trans (by positivity) hf_ge)]
        simpa [mul_div_cancel₀ _ hε.ne'] using mul_le_mul_of_nonneg_left hf_ge hε.le
      dsimp only [fvals]; linarith [hbase.2]
    · have hη : 0 < ηBar k := by dsimp [ηBar]; positivity
      have hdiff := fiveCycle_armijo (idx k)
      dsimp only [fvals]; linarith
  have hcurv : ∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ := fun k ↦ by
    dsimp only [x]; rw [hgrad, hgrad, hidx_succ k]; exact fiveCycle_sy_pos (idx k)
  have hgd2_pos : 0 < ⟪∇ f (x 2), d 2⟫_ℝ := by
    dsimp only [x, d, idx]; rw [hgrad]; simp [fiveGs, fiveDs, fiveD2, vec2_inner]; norm_num
  have hd_ne : ∀ k, d k ≠ 0 := fun k ↦ by
    dsimp only [d]; generalize idx k = i; fin_cases i <;> intro h0
    · have h0' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp [fiveDs, fiveGs, vec2_neg, vec2_zero] at h0'
    · have h0' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
      simp [fiveDs, fiveD1, vec2_one] at h0'
    · have h0' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
      simp [fiveDs, fiveD2, vec2_one] at h0'
    · have h0' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
      simp [fiveDs, fiveGs, vec2_neg, vec2_one] at h0'
    · have h0' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp only [fiveDs, fiveGs, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at h0'
      linarith [fiveXs34_bounds.2.2.1]
  have hgs_norm : ∀ k, (1 / 2000 : ℝ) ^ 2 ≤ ‖∇ f (x k)‖ ^ 2 ∧ ‖∇ f (x k)‖ ^ 2 ≤ 4 := fun k ↦ by
    dsimp only [x]; rw [hgrad]; generalize idx k = i; fin_cases i
    · simp [fiveGs, vec2_norm_sq]; norm_num
    · simp [fiveGs, vec2_norm_sq]; constructor <;> norm_num
    · simp [fiveGs, vec2_norm_sq]; constructor <;> norm_num
    · simp [fiveGs, vec2_norm_sq]; constructor <;> norm_num
    · dsimp only [fiveGs]; rw [vec2_eq_self (fiveXs 4), vec2_smul, vec2_norm_sq]
      constructor <;> nlinarith [fiveXs34_bounds.2.1, fiveXs34_bounds.2.2.1,
        fiveXs34_bounds.2.2.2.1, fiveXs34_bounds.2.2.2.2]
  have hγ_le : ∀ k, (1 / 2000 : ℝ) ≤ ‖∇ f (x k)‖ := fun k ↦ by
    nlinarith [(hgs_norm k).1, norm_nonneg (∇ f (x k))]
  have hbdd_above : ∀ k, ‖∇ f (x k)‖ ≤ 2 := fun k ↦ by
    nlinarith [(hgs_norm k).2, norm_nonneg (∇ f (x k))]
  have hnot_sum : ¬ Summable (fun k : ℕ ↦ ‖(‖d (k + 1)‖⁻¹ • d (k + 1)) - (‖d k‖⁻¹ • d k)‖ ^ 2) := by
    let u : ℕ → ℝ := fun k ↦ ‖(‖d (k + 1)‖⁻¹ • d (k + 1)) - (‖d k‖⁻¹ • d k)‖ ^ 2
    have hd0_unit : ‖d 0‖⁻¹ • d 0 = vec2 (-1) 0 := by
      have hd0_eq : d 0 = vec2 (-1) 0 := by simp [d, idx, fiveDs, fiveGs, vec2_neg]
      have hn : ‖vec2 (-1) 0‖ = 1 := by
        nlinarith [norm_nonneg (vec2 (-1) 0), vec2_norm_sq (-1) 0]
      rw [hd0_eq, hn, inv_one, one_smul]
    have hd1_norm_le : ‖d 1‖ ≤ 3 := by
      have : ‖d 1‖ ^ 2 ≤ 9 := by simp [d, idx, fiveDs, fiveD1, vec2_norm_sq]; norm_num
      nlinarith [norm_nonneg (d 1)]
    have hd1_norm_pos : 0 < ‖d 1‖ := norm_pos_iff.mpr (hd_ne 1)
    have hu0_pos : (16 / 87 : ℝ) ^ 2 ≤ u 0 := by
      have hcomp : (16 / 87 : ℝ) ≤ |(‖d 1‖⁻¹ • d 1 - ‖d 0‖⁻¹ • d 0) 1| := by
        have hd1_1 : (d 1) 1 = -16 / 29 := by simp [d, idx, fiveDs, fiveD1, vec2_one]
        rw [hd0_unit]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd1_1, vec2_one, sub_zero]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hd1_norm_pos),
          show |-16 / 29| = (16 / 29 : ℝ) by norm_num]
        linarith [(by norm_num : (1 / 3 : ℝ) = 3⁻¹).trans_le (inv_anti₀ hd1_norm_pos hd1_norm_le)]
      exact pow_le_pow_left₀ (by norm_num) (hcomp.trans (abs_coord_le_norm _ 1)) 2
    have hper : ∀ n : ℕ, u (5 * n) = u 0 := fun n ↦ by
      have h50 : idx (5 * n) = 0 := Fin.ext (by simp [idx])
      have h51 : idx (5 * n + 1) = 1 := Fin.ext (by simp [idx, Nat.add_mod])
      simp only [u, d, h50, h51]; rfl
    intro hsum
    have hmul5 : Tendsto (fun n : ℕ ↦ 5 * n) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
    have hu0_eq : u 0 = 0 := by
      refine tendsto_nhds_unique ?_ (hsum.tendsto_atTop_zero.comp hmul5)
      rw [show (u ∘ fun n : ℕ ↦ 5 * n) = fun _ ↦ u 0 from funext hper]
      exact tendsto_const_nhds
    linarith [hu0_pos]
  have hliminf_ne : Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0 := by
    have hle := Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (Eventually.of_forall hbdd_above))
      (Eventually.of_forall hγ_le)
    linarith
  exact ⟨f, L, x, d, α, ηBar, 3 / 4, 1 / 2, 9 / 10, 1 / 5, 99 / 100, 1 / 2, 1 / 10, 17 / 20,
    1 / 2000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hAssump, hstep, hd0, hdir, hwolfe, hcurv, hd_ne, ⟨by norm_num, hγ_le⟩,
    hgd2_pos, hnot_sum, hliminf_ne⟩

/-- **Case 2 refutation of `\label{LemmaSuffDesc2}` (`ProSMCG.tex:667-673`) along an actual
improved-Wolfe trajectory**: for every `ε > 0`, there exist a `C¹` objective `f` on
`EuclideanSpace ℝ (Fin 2)` satisfying `IsSMCGAssumption`, admissible algorithm parameters, and an
improved-Wolfe trajectory `(x, d, α)` generated by `smcgDir2` with `τ_k = 1` and positive curvature
`0 < ⟪s_k, y_k⟫_ℝ` for all `k`, such that `0 < ⟪∇ f (x 2), d 2⟫_ℝ` (no sufficient descent). -/
theorem not_lemmaSuffDesc2_trajectory {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ)
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α ηBar : ℕ → ℝ)
      (ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ δ σ : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      (0 < δ ∧ δ < σ ∧ σ < 1) ∧ IsSMCGAssumption f (∇ f) (x 0) ηBar L ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧ d 0 = -∇ f (x 0) ∧
      (∀ k, d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
        (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) TauChoice.tauOne)
        ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂) ∧
      (∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k)) ∧
      (∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) ∧
      0 < ⟪∇ f (x 2), d 2⟫_ℝ ∧ ¬ ∃ c : ℝ, 0 < c ∧ ⟪∇ f (x 2), d 2⟫_ℝ ≤ -c * ‖∇ f (x 2)‖ ^ 2 := by
  obtain ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ, _,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, _, _,
    hgd2, _, _⟩ := fiveCycle_counterexample hε
  refine ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, hgd2, ?_⟩
  rintro ⟨c, hc, hle⟩
  have hle0 : ⟪∇ f (x 2), d 2⟫_ℝ ≤ 0 := hle.trans (by nlinarith [sq_nonneg ‖∇ f (x 2)‖])
  linarith

/-- **Case 2 refutation of `\label{LemmaUkbound}` (`ProSMCG.tex:938-944`)**: for every `ε > 0`,
there exist a `C¹` objective `f` on `EuclideanSpace ℝ (Fin 2)` satisfying `IsSMCGAssumption`,
admissible algorithm parameters, and an improved-Wolfe trajectory `(x, d, α)` generated by
`smcgDir2` with `τ_k = 1`, `0 < ⟪s_k, y_k⟫_ℝ`, `d k ≠ 0`, and `γ₁ ≤ ‖∇ f (x k)‖` (`γ₁ > 0`) for
all `k`, such that `∑ k, ‖d (k + 1) / ‖d (k + 1)‖ - d k / ‖d k‖‖ ^ 2` diverges. -/
theorem not_lemmaUkbound {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ)
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α ηBar : ℕ → ℝ)
      (ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ δ σ γ₁ : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      (0 < δ ∧ δ < σ ∧ σ < 1) ∧ IsSMCGAssumption f (∇ f) (x 0) ηBar L ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧ d 0 = -∇ f (x 0) ∧
      (∀ k, d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
        (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) TauChoice.tauOne)
        ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂) ∧
      (∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k)) ∧
      (∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) ∧
      (∀ k, d k ≠ 0) ∧ (0 < γ₁ ∧ ∀ k, γ₁ ≤ ‖∇ f (x k)‖) ∧
      ¬ Summable (fun k : ℕ ↦ ‖(‖d (k + 1)‖⁻¹ • d (k + 1)) - (‖d k‖⁻¹ • d k)‖ ^ 2) := by
  obtain ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ, γ₁,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, hd_ne, hγ,
    _, hnot_sum, _⟩ := fiveCycle_counterexample hε
  exact ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ, γ₁,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, hd_ne, hγ, hnot_sum⟩

/-- **Case 2 refutation of `\label{thm:31}` (`ProSMCG.tex:1066-1071`)**: for every `ε > 0`, there
exist a `C¹` objective `f` on `EuclideanSpace ℝ (Fin 2)` satisfying `IsSMCGAssumption`, admissible
algorithm parameters, and an improved-Wolfe trajectory `(x, d, α)` generated by `smcgDir2` with
`τ_k = 1` and `0 < ⟪s_k, y_k⟫_ℝ` for all `k`, such that
`Filter.liminf (fun k ↦ ‖∇ f (x k)‖) atTop ≠ 0`. -/
theorem not_thm31 {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ)
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α ηBar : ℕ → ℝ)
      (ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ δ σ : ℝ),
      (0 < ξ₁ ∧ ξ₁ < 1) ∧ (0 < ξ₂ ∧ ξ₂ < 1) ∧ (0 < ξbar₂ ∧ ξbar₂ < 1) ∧
      (0 < ξbbar₂ ∧ ξbbar₂ ≤ ξbar₂) ∧ (0 < η₂ ∧ η₂ < 1) ∧ η₂ < η₁ ∧
      (0 < δ ∧ δ < σ ∧ σ < 1) ∧ IsSMCGAssumption f (∇ f) (x 0) ηBar L ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧ d 0 = -∇ f (x 0) ∧
      (∀ k, d (k + 1) = smcgDir2 (k + 1) (∇ f (x (k + 1))) (∇ f (x k))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
        (smcgTau (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) TauChoice.tauOne)
        ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂) ∧
      (∀ k, IsImprovedWolfeStep f (∇ f) (x k) (d k) (α k) ε δ σ (ηBar k)) ∧
      (∀ k, 0 < ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) ∧
      Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0 := by
  obtain ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ, _,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, _, _,
    _, _, hliminf_ne⟩ := fiveCycle_counterexample hε
  exact ⟨f, L, x, d, α, ηBar, ξ₁, ξ₂, ξbar₂, ξbbar₂, η₁, η₂, δ, σ,
    h1, h2, h3, h4, h5, h6, h7, hAssump, hstep, hd0, hdir, hwolfe, hcurv, hliminf_ne⟩

end Disproof2

end

end Papers.arxiv_2303_13345
