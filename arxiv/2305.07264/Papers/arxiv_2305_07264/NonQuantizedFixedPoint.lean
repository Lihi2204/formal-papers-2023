module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2305_07264.FourierGreen
import Papers.arxiv_2305_07264.FourierGreenPDE
import Papers.arxiv_2305_07264.PlanarPoissonRegularity
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Topology.MetricSpace.Holder

/-!
# Non-Quantized Fixed-Point Contraction and Rescaled Solution Regularity

Non-quantized remainder nonlinearity `nqNonlin`, weighted Picard fixed-point construction,
and interior $C^2$ / distributional regularity for the rescaled singular Liouville equation
$\Delta v + |y|^{2\alpha} h_\varepsilon e^v = 0$ when $\alpha > -1$ and $\alpha \notin
\mathbb{N}$, proved under standard Lean axioms.

## Main declarations

* `nqNonlin`, `exists_eps_cube_mul_solWeight_decay`: remainder nonlinearity and uniform small-`ε`
  bound on `ε^3 * solWeight α r`.
* `exists_nonQuantizedFixedPoint`: Picard contraction and $C^2$ regularity for `d`.
* `nonQuantizedRescaledSol_of_fixedPoint`, `exists_nonQuantizedRescaledSol`: full classical and
  distributional singular Liouville solution `v = U + c + d` on `ball 0 ε⁻¹`, including $C^2$
  regularity across `0` when `0 ≤ α`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: fixed-point iteration
(`\label{want-1}` minus `\label{base-e}`), uniform weighted contraction, and elliptic regularity
for the rescaled solution.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions NNReal Topology

/-! ### Part 1: Nonlinearity `nqNonlin`, Weight Bounds, and Picard Contraction -/

/-- Nonlinear remainder in the non-quantized rescaled singular Liouville fixed-point equation
(`\eqref{want-1}` minus `\eqref{base-e}`). -/
def nqNonlin (α : ℝ) (hε c d : ℂ → ℝ) (y : ℂ) : ℝ :=
  if y = 0 then 0
  else ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
    (hε y * Real.exp (c y) * (Real.exp (d y) - 1 - d y) +
      (hε y * Real.exp (c y) - 8 * (1 + α) ^ 2) * d y)
/-- Definitional unfolding of `nqNonlin`. -/
theorem nqNonlin_def (α : ℝ) (hε c d : ℂ → ℝ) (y : ℂ) :
    nqNonlin α hε c d y = if y = 0 then 0
      else ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
        (hε y * Real.exp (c y) * (Real.exp (d y) - 1 - d y) +
          (hε y * Real.exp (c y) - 8 * (1 + α) ^ 2) * d y) := by rfl
/-- Vanishing of `nqNonlin` at the origin. -/
@[simp] theorem nqNonlin_zero (α : ℝ) (hε c d : ℂ → ℝ) : nqNonlin α hε c d 0 = 0 := by
  simp [nqNonlin_def]
/-- Vanishing of `nqNonlin` when `d = 0`. -/
@[simp] theorem nqNonlin_zero_fn (α : ℝ) (hε c : ℂ → ℝ) (y : ℂ) :
    nqNonlin α hε c 0 y = 0 := by simp [nqNonlin_def]

private lemma continuousOn_standardBubble {α : ℝ} (hα : -1 < α) (s : Set ℂ) :
    ContinuousOn (standardBubble α) s := by
  rw [show standardBubble α = fun z : ℂ ↦ -2 * Real.log (1 + ‖z‖ ^ (2 + 2 * α)) from
    funext fun z ↦ standardBubble_def α z]
  exact continuousOn_const.mul ((continuousOn_const.add
    (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))).log fun z _ ↦
      show (1 : ℝ) + ‖z‖ ^ (2 + 2 * α) ≠ 0 by
        linarith [Real.rpow_nonneg (norm_nonneg z) (2 + 2 * α)])

private lemma exp_standardBubble_le {α : ℝ} (hα : -1 < α) (y : ℂ) :
    Real.exp (standardBubble α y) ≤ 2 ^ (4 + 4 * α) * (1 + ‖y‖) ^ (-4 - 4 * α) := by
  set r : ℝ := ‖y‖; have hr : 0 ≤ r := norm_nonneg y
  set p : ℝ := 2 + 2 * α; have hp : 0 < p := by dsimp [p]; linarith
  have h1r : 0 < 1 + r := by linarith
  have h1rp : 0 < 1 + r ^ p := by linarith [Real.rpow_nonneg hr p]
  have hbase : (1 + r) ^ p ≤ 2 ^ p * (1 + r ^ p) := by
    by_cases hr1 : r ≤ 1
    · exact (Real.rpow_le_rpow h1r.le (by linarith) hp.le).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg zero_le_two p)
          (by linarith [Real.rpow_nonneg hr p]))
    · have h2 : (1 + r) ^ p ≤ (2 * r) ^ p := Real.rpow_le_rpow h1r.le (by linarith) hp.le
      rw [Real.mul_rpow zero_le_two hr] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two p))
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1r p) hbase
    (by norm_num : (-2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two p) h1rp.le,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul h1r.le,
    show p * -2 = -4 - 4 * α by dsimp [p]; ring] at hpow
  rw [standardBubble_def, mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log h1rp]
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos two_pos (4 + 4 * α)).le
  rwa [← mul_assoc, ← Real.rpow_add two_pos,
    show 4 + 4 * α + (-4 - 4 * α) = 0 by ring, Real.rpow_zero, one_mul] at hmul

private lemma abs_exp_sub_one_sub_id_diff_le {s₁ s₂ δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hs₁ : |s₁| ≤ δ) (hs₂ : |s₂| ≤ δ) :
    |(Real.exp s₁ - 1 - s₁) - (Real.exp s₂ - 1 - s₂)| ≤ 8 * δ * |s₁ - s₂| := by
  have hδ0 : 0 ≤ δ := (abs_nonneg s₁).trans hs₁; let h : ℝ := s₁ - s₂
  have hh_le : |h| ≤ 2 * δ := (abs_sub s₁ s₂).trans (by linarith)
  have hh1 : |h| ≤ 1 := hh_le.trans (by linarith); have hs₂1 : |s₂| ≤ 1 := hs₂.trans (by linarith)
  rw [show (Real.exp s₁ - 1 - s₁) - (Real.exp s₂ - 1 - s₂) =
      Real.exp s₂ * (Real.exp h - 1 - h) + (Real.exp s₂ - 1) * h by
    rw [show s₁ = s₂ + h by dsimp [h]; ring, Real.exp_add]; ring]
  have he3 : Real.exp s₂ ≤ 3 := (Real.exp_le_exp.mpr ((le_abs_self s₂).trans hs₂1)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hq : |Real.exp h - 1 - h| ≤ 2 * δ * |h| :=
    (by rw [sq_abs] at *; exact Real.abs_exp_sub_one_sub_id_le hh1 : _ ≤ |h| ^ 2).trans
      ((sq |h|).trans_le (mul_le_mul_of_nonneg_right hh_le (abs_nonneg h)))
  have h1 : |Real.exp s₂ * (Real.exp h - 1 - h)| ≤ 6 * δ * |h| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos s₂)]
    exact (mul_le_mul he3 hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |(Real.exp s₂ - 1) * h| ≤ 2 * δ * |h| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le hs₂1).trans
      (mul_le_mul_of_nonneg_left hs₂ zero_le_two)) (abs_nonneg h)
  exact (abs_add_le _ _).trans (by linarith)

private lemma small_eps_eta_bounds {α ε r : ℝ} (hα : -1 < α) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r ∈ Icc 0 ε⁻¹) :
    let θ : ℝ := min 1 (2 + 2 * α)
    let η : ℝ := ε ^ θ * (Real.log (2 + ε⁻¹)) ^ 2
    ε ^ 3 * solWeight α r ≤ 8 * η ∧
    (0 < r → r ^ (2 * α) * (1 + r) ^ (-4 - 4 * α) * (ε * r) * solWeight α r ≤
      2 * η * rhsWeight α r) ∧
    (0 < r → ε ^ 3 * r ^ (2 * α) * (1 + r) ^ (-4 - 4 * α) * (solWeight α r) ^ 2 ≤
      8 * η ^ 2 * rhsWeight α r) := by
  intro θ η
  have hθ0 : 0 < θ := lt_min zero_lt_one (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _; have hθ2 : θ ≤ 2 + 2 * α := min_le_right _ _
  set e : ℝ := max 0 (1 - 2 * α); have he_le : e ≤ 3 - θ := max_le (by linarith) (by linarith)
  have h1r : 1 ≤ 1 + r := by linarith [hr.1]
  have h1r_le : 1 + r ≤ 2 * ε⁻¹ := by linarith [hr.2, (one_le_inv₀ hε).mpr hε1]
  have hlog2 : (Real.log (2 + r)) ^ 2 ≤ (Real.log (2 + ε⁻¹)) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.one_half_le_log_two_add hr.1])
      (Real.log_le_log (by linarith [hr.1]) (by linarith [hr.2])) 2
  have h1r_pow : ∀ {p q : ℝ} {n : ℕ}, p ≤ q → 0 ≤ q → q ≤ (n : ℝ) →
      (1 + r) ^ p ≤ (2 : ℝ) ^ n * ε ^ (-q) := fun {p q n} hpq hq hqn ↦ by
    have h2 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ n :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hqn).trans_eq (Real.rpow_natCast 2 n)
    calc (1 + r) ^ p ≤ (1 + r) ^ q := Real.rpow_le_rpow_of_exponent_le h1r hpq
      _ ≤ (2 * ε⁻¹) ^ q := Real.rpow_le_rpow (by linarith) h1r_le hq
      _ = 2 ^ q * ε ^ (-q) := by
          rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
            Real.rpow_neg hε.le]
      _ ≤ 2 ^ n * ε ^ (-q) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hε.le _)
  have hε3 : ε ^ (3 : ℕ) = ε ^ (3 : ℝ) := (Real.rpow_natCast ε 3).symm
  refine ⟨?_, fun hr0 ↦ ?_, fun hr0 ↦ ?_⟩
  · have hstep : r * (1 + r) ^ (e - 1) ≤ 8 * ε ^ (θ - 3) := by
      have h1 : r * (1 + r) ^ (e - 1) ≤ (1 + r) ^ e :=
        (mul_le_mul_of_nonneg_right (by rw [Real.rpow_one]; linarith : r ≤ (1 + r) ^ (1 : ℝ))
          (Real.rpow_nonneg (by linarith) _)).trans_eq
          (by rw [← Real.rpow_add (by linarith)]; congr 1; ring)
      simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, show -(3 - θ) = θ - 3 by ring] using
        h1.trans (h1r_pow (q := 3 - θ) (n := 3) he_le (by linarith) (by norm_num; linarith))
    rw [solWeight_def, ← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hstep (by positivity)) hlog2 (sq_nonneg _)
      (by positivity)).trans_eq (by
        rw [hε3]; calc _ = 8 * (ε ^ (3 : ℝ) * ε ^ (θ - 3)) * (Real.log (2 + ε⁻¹)) ^ 2 := by ring
          _ = 8 * η := by
              rw [← Real.rpow_add hε, show (3 : ℝ) + (θ - 3) = θ by ring]; dsimp [η]; ring)
  · have h1 : (1 + r) ^ (e - 2) ≤ 2 * ε ^ (θ - 1) := by
      simpa [show -(1 - θ) = θ - 1 by ring] using
        h1r_pow (p := e - 2) (q := 1 - θ) (n := 1) (by linarith) (by linarith)
          (by norm_num; linarith)
    have hrp : r ^ (2 * α) * (r * r) = r ^ (2 + 2 * α) := by
      rw [← sq, ← Real.rpow_two, ← Real.rpow_add hr0]; congr 1; ring
    have h1i : (1 + r) ^ (-4 - 4 * α) * (1 + r) ^ (e - 1) =
        (1 + r) ^ (-3 - 4 * α) * (1 + r) ^ (e - 2) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
    rw [show r ^ (2 * α) * (1 + r) ^ (-4 - 4 * α) * (ε * r) * solWeight α r =
        (ε * (1 + r) ^ (e - 2) * (Real.log (2 + r)) ^ 2) * rhsWeight α r by
      rw [solWeight_def, rhsWeight_def]
      calc _ = (r ^ (2 * α) * (r * r)) * ((1 + r) ^ (-4 - 4 * α) * (1 + r) ^ (e - 1)) *
            (ε * (Real.log (2 + r)) ^ 2) := by ring
        _ = _ := by rw [hrp, h1i]; ring]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hε.le) hlog2
      (sq_nonneg _) (by positivity)).trans_eq ?_) (rhsWeight_nonneg hr0.le)
    calc _ = 2 * (ε ^ (1 : ℝ) * ε ^ (θ - 1)) * (Real.log (2 + ε⁻¹)) ^ 2 := by
          rw [Real.rpow_one]; ring
      _ = 2 * η := by rw [← Real.rpow_add hε, show (1 : ℝ) + (θ - 1) = θ by ring]; dsimp [η]; ring
  · have h1 : (1 + r) ^ (2 * e - 3) ≤ 8 * ε ^ (2 * θ - 3) := by
      simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, show -(3 - 2 * θ) = 2 * θ - 3 by ring] using
        h1r_pow (p := 2 * e - 3) (q := 3 - 2 * θ) (n := 3)
          (by linarith) (by linarith) (by norm_num; linarith)
    have hrp : r ^ (2 * α) * r ^ 2 = r ^ (2 + 2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_add hr0]; congr 1; ring
    have h1i : (1 + r) ^ (-4 - 4 * α) * ((1 + r) ^ (e - 1)) ^ 2 =
        (1 + r) ^ (-3 - 4 * α) * (1 + r) ^ (2 * e - 3) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith),
        ← Real.rpow_add (by linarith)]; congr 1; ring
    rw [show ε ^ 3 * r ^ (2 * α) * (1 + r) ^ (-4 - 4 * α) * (solWeight α r) ^ 2 =
        (ε ^ 3 * (1 + r) ^ (2 * e - 3) * ((Real.log (2 + r)) ^ 2) ^ 2) * rhsWeight α r by
      rw [solWeight_def, rhsWeight_def]
      calc _ = (r ^ (2 * α) * r ^ 2) * ((1 + r) ^ (-4 - 4 * α) * ((1 + r) ^ (e - 1)) ^ 2) *
            (ε ^ 3 * ((Real.log (2 + r)) ^ 2) ^ 2) := by ring
        _ = _ := by rw [hrp, h1i]; ring]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
      (pow_le_pow_left₀ (sq_nonneg _) hlog2 2) (sq_nonneg _) (by positivity)).trans_eq ?_)
      (rhsWeight_nonneg hr0.le)
    rw [hε3]
    calc _ = 8 * (ε ^ (3 : ℝ) * ε ^ (2 * θ - 3)) * ((Real.log (2 + ε⁻¹)) ^ 2) ^ 2 := by ring
      _ = 8 * η ^ 2 := by
          rw [← Real.rpow_add hε, show (3 : ℝ) + (2 * θ - 3) = θ * 2 by ring,
            Real.rpow_mul hε.le, Real.rpow_two]; dsimp [η]; ring

private lemma eta_le_rpow {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ θ * (Real.log (2 + ε⁻¹)) ^ 2 ≤ (48 / θ ^ 2) * ε ^ (θ / 2) := by
  have h1 : Real.log (2 + ε⁻¹) ≤ (3 * ε⁻¹) ^ (θ / 4) / (θ / 4) :=
    (Real.log_le_rpow_div (by positivity) (by positivity)).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (by linarith [(one_le_inv₀ hε).mpr hε1]) (by positivity)) (by positivity))
  have h4 := pow_le_pow_left₀
    (by linarith [Real.one_half_le_log_two_add (inv_nonneg.mpr hε.le)]) h1 2
  have h5 : ((3 * ε⁻¹) ^ (θ / 4)) ^ 2 = 3 ^ (θ / 2) * ε ^ (-(θ / 2)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show θ / 4 * 2 = θ / 2 by ring, Real.mul_rpow zero_le_three (inv_nonneg.mpr hε.le),
      Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  have h3le : (3 : ℝ) ^ (θ / 2) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : θ / 2 ≤ 1)).trans_eq
      (Real.rpow_one 3)
  calc ε ^ θ * (Real.log (2 + ε⁻¹)) ^ 2
      ≤ ε ^ θ * (((3 * ε⁻¹) ^ (θ / 4) / (θ / 4)) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hε.le _)
    _ = 16 / θ ^ 2 * 3 ^ (θ / 2) * (ε ^ θ * ε ^ (-(θ / 2))) := by rw [div_pow, h5]; ring
    _ ≤ 48 / θ ^ 2 * ε ^ (θ / 2) := by
        rw [← Real.rpow_add hε, show θ + -(θ / 2) = θ / 2 by ring]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3le (by positivity)) (Real.rpow_nonneg hε.le _)).trans_eq
          (by ring)

/-- Uniform small-`ε` decay `ε^3 * solWeight α r ≤ C * ε ^ (min 1 (2 + 2 * α) / 2)` on
`Icc 0 ε⁻¹` for `-1 < α` and `0 < ε ≤ 1`. -/
theorem exists_eps_cube_mul_solWeight_decay {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ {ε r : ℝ}, 0 < ε → ε ≤ 1 → r ∈ Icc 0 ε⁻¹ →
      ε ^ 3 * solWeight α r ≤ C * ε ^ (min 1 (2 + 2 * α) / 2) := by
  let θ : ℝ := min 1 (2 + 2 * α)
  have hθ0 : 0 < θ := lt_min zero_lt_one (by linarith)
  refine ⟨8 * (48 / θ ^ 2), by positivity, fun {ε r} hε hε1 hr ↦ ?_⟩
  exact ((small_eps_eta_bounds hα hε hε1 hr).1.trans (mul_le_mul_of_nonneg_left
    (eta_le_rpow hθ0 (min_le_left _ _) hε hε1) (by norm_num))).trans_eq (by ring)

private lemma continuousOn_nqNonlin_of_bound {α R A : ℝ} (hα : -1 < α) (hR : 0 < R)
    {hε c d : ℂ → ℝ} (hhε : ContinuousOn hε (closedBall 0 R))
    (hc : ContinuousOn c (closedBall 0 R)) (hd : ContinuousOn d (closedBall 0 R))
    (hbd : ∀ y ∈ closedBall (0 : ℂ) R, |nqNonlin α hε c d y| ≤ A * rhsWeight α ‖y‖) :
    ContinuousOn (nqNonlin α hε c d) (closedBall 0 R) := by
  intro y hy; by_cases hy0 : y = 0
  · subst hy0
    have hB_cont : ContinuousOn (fun z : ℂ ↦ A * rhsWeight α ‖z‖) (closedBall 0 R) :=
      continuousOn_const.mul ((continuousOn_rhsWeight hα).comp continuous_norm.continuousOn
        fun z _ ↦ norm_nonneg z)
    have hB_tend : Tendsto (fun z : ℂ ↦ A * rhsWeight α ‖z‖)
        (𝓝[closedBall (0 : ℂ) R] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, norm_zero, rhsWeight_def,
        Real.zero_rpow (by linarith : (2 + 2 * α : ℝ) ≠ 0), zero_mul, mul_zero] using
        hB_cont (0 : ℂ) (mem_closedBall_self hR.le)
    rw [ContinuousWithinAt, nqNonlin_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB_tend.neg) hB_tend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using neg_le_of_abs_le (hbd z hz)
    · filter_upwards [self_mem_nhdsWithin] with z hz using le_of_abs_le (hbd z hz)
  · have hev : nqNonlin α hε c d =ᶠ[𝓝[closedBall (0 : ℂ) R] y] fun z ↦
        ‖z‖ ^ (2 * α) * Real.exp (standardBubble α z) *
          (hε z * Real.exp (c z) * (Real.exp (d z) - 1 - d z) +
            (hε z * Real.exp (c z) - 8 * (1 + α) ^ 2) * d z) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hy0)] with z hz
      have hz0 : z ≠ 0 := hz; simp [nqNonlin_def, hz0]
    have hce := (hhε y hy).mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hc y hy))
    have hde := Real.continuous_exp.continuousAt.comp_continuousWithinAt (hd y hy)
    exact ((((continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hy0))).continuousWithinAt.mul
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (continuousOn_standardBubble hα (closedBall 0 R) y hy))).mul
      ((hce.mul ((hde.sub continuousWithinAt_const).sub (hd y hy))).add
        ((hce.sub continuousWithinAt_const).mul (hd y hy))))).congr_of_eventuallyEq
      hev (by simp [nqNonlin_def, hy0])

private def picardSeq (T : (ℂ → ℝ) → ℂ → ℝ) : ℕ → ℂ → ℝ
  | 0 => 0
  | m + 1 => T (picardSeq T m)

/-- **Non-quantized fixed-point existence and `C²` punctured regularity**: for `-1 < α`,
`α ∉ ℕ`, and uniform bounds `C_E, K₁, K₂ > 0`, there exist `ε₀, C_d > 0` such that for all
`0 < ε < ε₀` and admissible `(hε, c, E)`, the nonlinear perturbation equation
`Δd + V_α d = -E - nqNonlin α hε c d` has a continuous solution `d` on `closedBall 0 ε⁻¹`
vanishing at `0`, bounded by `C_d ε³ solWeight α ‖y‖`, and `C²` on `ball 0 ε⁻¹ \ {0}`. -/
theorem exists_nonQuantizedFixedPoint {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    {C_E K₁ K₂ : ℝ} (hCE : 0 < C_E) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ ε₀ > 0, ∃ C_d > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ → ∀ {hε c E : ℂ → ℝ},
      ContinuousOn hε (closedBall 0 ε⁻¹) → ContinuousOn c (closedBall 0 ε⁻¹) →
      ContinuousOn E (closedBall 0 ε⁻¹) →
      ContDiffOn ℝ 1 hε (ball 0 ε⁻¹ \ {0}) → ContDiffOn ℝ 1 c (ball 0 ε⁻¹ \ {0}) →
      ContDiffOn ℝ 1 E (ball 0 ε⁻¹ \ {0}) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |E y| ≤ C_E * ε ^ 3 * rhsWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |hε y * Real.exp (c y)| ≤ K₁) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |hε y * Real.exp (c y) - 8 * (1 + α) ^ 2| ≤ K₂ * ε * ‖y‖) →
      ∃ d : ℂ → ℝ, ContinuousOn d (closedBall 0 ε⁻¹) ∧ d 0 = 0 ∧
        (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) ∧
        ContDiffOn ℝ 2 d (ball 0 ε⁻¹ \ {0}) ∧
        ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
          Laplacian.laplacian d y + bubblePotential α ‖y‖ * d y =
            -E y - nqNonlin α hε c d y := by
  obtain ⟨C_FG, hCFG, hFG⟩ := exists_fourierGreenOp_bound hα hα_nat
  let C_d : ℝ := 2 * C_FG * C_E; have hCd : 0 < C_d := by positivity
  let C_U : ℝ := 2 ^ (4 + 4 * α); have hCU : 0 < C_U := Real.rpow_pos_of_pos two_pos _
  let θ : ℝ := min 1 (2 + 2 * α)
  have hθ0 : 0 < θ := lt_min zero_lt_one (by linarith); have hθ1 : θ ≤ 1 := min_le_left _ _
  let δ : ℝ := min 1 (min ((16 * C_d)⁻¹) ((2 * C_FG * C_U * (64 * K₁ * C_d + 2 * K₂))⁻¹))
  have hδ0 : 0 < δ := by positivity
  let ε₀ : ℝ := min 1 ((δ * θ ^ 2 / 48) ^ (2 / θ))
  refine ⟨ε₀, lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _), C_d, hCd,
    fun {ε} hε hε_lt {hε_fn c E} hhε_c hc_c hE_c hhε_c1 hc_c1 hE_c1 hE_bd hK₁_bd hK₂_bd ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _); have hR : 0 < ε⁻¹ := inv_pos.mpr hε
  let η : ℝ := ε ^ θ * (Real.log (2 + ε⁻¹)) ^ 2
  have hη_nn : 0 ≤ η := mul_nonneg (Real.rpow_nonneg hε.le _) (sq_nonneg _)
  have hη_le : η ≤ δ := by
    have hpow := Real.rpow_le_rpow hε.le (hε_lt.trans_le (min_le_right _ _)).le
      (show 0 ≤ θ / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 / θ * (θ / 2) = 1 by field_simp [hθ0.ne'],
      Real.rpow_one] at hpow
    exact (eta_le_rpow hθ0 hθ1 hε hε1).trans ((mul_le_mul_of_nonneg_left hpow
      (by positivity)).trans_eq (by field_simp [hθ0.ne']))
  have hη1 : η ≤ 1 := hη_le.trans (min_le_left _ _)
  have hCd_η : C_d * (8 * η) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (show 0 ≤ 8 * C_d by positivity)
    have h2 : 8 * C_d * (16 * C_d)⁻¹ = 1 / 2 := by field_simp [hCd.ne']; norm_num
    linarith
  let L_N : ℝ := C_U * (64 * K₁ * C_d * η ^ 2 + 2 * K₂ * η); have hLN_nn : 0 ≤ L_N := by positivity
  have hLip_const : C_FG * L_N ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (show 0 ≤ C_FG * C_U * (64 * K₁ * C_d + 2 * K₂) by positivity)
    have h2 : C_FG * C_U * (64 * K₁ * C_d + 2 * K₂) *
        (2 * C_FG * C_U * (64 * K₁ * C_d + 2 * K₂))⁻¹ = 1 / 2 := by
      have hne : C_FG * C_U * (64 * K₁ * C_d + 2 * K₂) ≠ 0 := by positivity
      field_simp [hne]
    have h3 : L_N ≤ C_U * ((64 * K₁ * C_d + 2 * K₂) * η) :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (by positivity : 0 ≤ 64 * K₁ * C_d) hη_nn]) hCU.le
    nlinarith [mul_le_mul_of_nonneg_left h3 hCFG.le]
  have hN_lip : ∀ {d₁ d₂ : ℂ → ℝ} {D : ℝ}, 0 ≤ D →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₁ y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₂ y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₁ y - d₂ y| ≤ D * solWeight α ‖y‖) →
      ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
        |nqNonlin α hε_fn c d₁ y - nqNonlin α hε_fn c d₂ y| ≤ L_N * D * rhsWeight α ‖y‖ := by
    intro d₁ d₂ D hD hd₁ hd₂ hdiff y hy; by_cases hy0 : y = 0
    · subst hy0; simp [rhsWeight_def, Real.zero_rpow (by linarith : (2 + 2 * α : ℝ) ≠ 0)]
    · have hr0 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      obtain ⟨h_sm, h_lin, h_quad⟩ :=
        small_eps_eta_bounds hα hε hε1 ⟨hr0.le, mem_closedBall_zero_iff.mp hy⟩
      have hδy : C_d * ε ^ 3 * solWeight α ‖y‖ ≤ 1 / 2 :=
        (by ring : C_d * ε ^ 3 * solWeight α ‖y‖ = C_d * (ε ^ 3 * solWeight α ‖y‖)).trans_le
          ((mul_le_mul_of_nonneg_left h_sm hCd.le).trans hCd_η)
      rw [show nqNonlin α hε_fn c d₁ y - nqNonlin α hε_fn c d₂ y =
          ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
            (hε_fn y * Real.exp (c y) *
              ((Real.exp (d₁ y) - 1 - d₁ y) - (Real.exp (d₂ y) - 1 - d₂ y)) +
            (hε_fn y * Real.exp (c y) - 8 * (1 + α) ^ 2) * (d₁ y - d₂ y)) by
          simp only [nqNonlin_def, hy0, ↓reduceIte]; ring,
        abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.exp_pos _))]
      have ht1 : |hε_fn y * Real.exp (c y) *
          ((Real.exp (d₁ y) - 1 - d₁ y) - (Real.exp (d₂ y) - 1 - d₂ y))| ≤
          8 * K₁ * C_d * ε ^ 3 * D * (solWeight α ‖y‖) ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul (hK₁_bd y hy) ((abs_exp_sub_one_sub_id_diff_le hδy (hd₁ y hy)
          (hd₂ y hy)).trans (mul_le_mul_of_nonneg_left (hdiff y hy)
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) (solWeight_nonneg hr0.le)))))
          (abs_nonneg _) hK₁.le).trans_eq (by ring)
      have ht2 : |(hε_fn y * Real.exp (c y) - 8 * (1 + α) ^ 2) * (d₁ y - d₂ y)| ≤
          K₂ * (ε * ‖y‖) * D * solWeight α ‖y‖ := by
        rw [abs_mul]
        exact (mul_le_mul (hK₂_bd y hy) (hdiff y hy) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have hfac := mul_le_mul_of_nonneg_left (exp_standardBubble_le hα y)
        (Real.rpow_nonneg hr0.le (2 * α))
      calc ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) * |_|
          ≤ (‖y‖ ^ (2 * α) * (C_U * (1 + ‖y‖) ^ (-4 - 4 * α))) *
              (8 * K₁ * C_d * ε ^ 3 * D * (solWeight α ‖y‖) ^ 2 +
               K₂ * (ε * ‖y‖) * D * solWeight α ‖y‖) :=
            mul_le_mul hfac ((abs_add_le _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hr0.le _)
                (mul_nonneg hCU.le (Real.rpow_nonneg (by linarith) _)))
        _ = C_U * (8 * K₁ * C_d * D *
              (ε ^ 3 * ‖y‖ ^ (2 * α) * (1 + ‖y‖) ^ (-4 - 4 * α) * (solWeight α ‖y‖) ^ 2) +
            K₂ * D * (‖y‖ ^ (2 * α) * (1 + ‖y‖) ^ (-4 - 4 * α) * (ε * ‖y‖) *
              solWeight α ‖y‖)) := by ring
        _ ≤ C_U * (8 * K₁ * C_d * D * (8 * η ^ 2 * rhsWeight α ‖y‖) +
            K₂ * D * (2 * η * rhsWeight α ‖y‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (h_quad hr0) (by positivity))
              (mul_le_mul_of_nonneg_left (h_lin hr0) (by positivity))) hCU.le
        _ = L_N * D * rhsWeight α ‖y‖ := by dsimp [L_N]; ring
  let T : (ℂ → ℝ) → ℂ → ℝ := fun d ↦ fourierGreenOp α ε⁻¹ (fun y ↦ -E y - nqNonlin α hε_fn c d y)
  have hT_props : ∀ {d : ℂ → ℝ}, ContinuousOn d (closedBall 0 ε⁻¹) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) →
      ContinuousOn (fun y ↦ -E y - nqNonlin α hε_fn c d y) (closedBall 0 ε⁻¹) ∧
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |-E y - nqNonlin α hε_fn c d y| ≤
        (C_E + L_N * C_d) * ε ^ 3 * rhsWeight α ‖y‖) ∧
      ContinuousOn (T d) (closedBall 0 ε⁻¹) ∧ T d 0 = 0 ∧
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |T d y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) := by
    intro d hd_c hd_bd
    have hN_bd : ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |nqNonlin α hε_fn c d y| ≤
        (L_N * (C_d * ε ^ 3)) * rhsWeight α ‖y‖ := fun y hy ↦ by
      simpa using hN_lip (d₁ := d) (d₂ := 0) (D := C_d * ε ^ 3) (by positivity) hd_bd
        (fun z _ ↦ by
          simp [mul_nonneg (by positivity : 0 ≤ C_d * ε ^ 3) (solWeight_nonneg (norm_nonneg z))])
        (fun z hz ↦ by simpa using hd_bd z hz) y hy
    have hG_c := hE_c.neg.sub (continuousOn_nqNonlin_of_bound hα hR hhε_c hc_c hd_c hN_bd)
    have hG_bd : ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |-E y - nqNonlin α hε_fn c d y| ≤
        (C_E + L_N * C_d) * ε ^ 3 * rhsWeight α ‖y‖ := fun y hy ↦ by
      have hadd : |-E y - nqNonlin α hε_fn c d y| ≤ |E y| + |nqNonlin α hε_fn c d y| := by
        rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (-E y) (-nqNonlin α hε_fn c d y)
      exact (hadd.trans (add_le_add (hE_bd y hy) (hN_bd y hy))).trans_eq (by ring)
    obtain ⟨_, hTc, hT0, hTbd⟩ :=
      hFG ε⁻¹ hR ((C_E + L_N * C_d) * ε ^ 3) (by positivity) _ hG_c hG_bd
    refine ⟨hG_c, hG_bd, hTc, hT0, fun y hy ↦ (hTbd y hy).trans ?_⟩
    have hle : C_FG * ((C_E + L_N * C_d) * ε ^ 3) ≤ C_d * ε ^ 3 := by
      have : C_FG * (C_E + L_N * C_d) ≤ C_d := by dsimp [C_d]; nlinarith [hLip_const]
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ ε ^ 3)]
    exact mul_le_mul_of_nonneg_right hle (solWeight_nonneg (norm_nonneg y))
  have hT_lip : ∀ {d₁ d₂ : ℂ → ℝ} {D : ℝ}, 0 ≤ D →
      ContinuousOn d₁ (closedBall 0 ε⁻¹) → ContinuousOn d₂ (closedBall 0 ε⁻¹) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₁ y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₂ y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d₁ y - d₂ y| ≤ D * solWeight α ‖y‖) →
      ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |T d₁ y - T d₂ y| ≤ (1 / 2 : ℝ) * D * solWeight α ‖y‖ := by
    intro d₁ d₂ D hD hc₁ hc₂ hb₁ hb₂ hdiff y hy
    obtain ⟨hG₁c, hG₁b, _, _, _⟩ := hT_props hc₁ hb₁
    obtain ⟨hG₂c, hG₂b, _, _, _⟩ := hT_props hc₂ hb₂
    have hdiff_b : ∀ z ∈ closedBall (0 : ℂ) ε⁻¹,
        |(-E z - nqNonlin α hε_fn c d₁ z) - (-E z - nqNonlin α hε_fn c d₂ z)| ≤
        (L_N * D) * rhsWeight α ‖z‖ := fun z hz ↦ by
      rw [show (-E z - nqNonlin α hε_fn c d₁ z) - (-E z - nqNonlin α hε_fn c d₂ z) =
          -(nqNonlin α hε_fn c d₁ z - nqNonlin α hε_fn c d₂ z) by ring, abs_neg]
      exact hN_lip hD hb₁ hb₂ hdiff z hz
    obtain ⟨_, _, _, hbd⟩ := hFG ε⁻¹ hR (L_N * D) (by positivity) _ (hG₁c.sub hG₂c) hdiff_b
    rw [fourierGreenOp_sub hα hα_nat hR (by positivity) (by positivity) hG₁c hG₂c hG₁b hG₂b hy]
    exact (hbd y hy).trans (mul_le_mul_of_nonneg_right
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLip_const hD)
      (solWeight_nonneg (norm_nonneg y)))
  let dSeq : ℕ → ℂ → ℝ := picardSeq T
  have hdSeq_in : ∀ m : ℕ, ContinuousOn (dSeq m) (closedBall 0 ε⁻¹) ∧ dSeq m 0 = 0 ∧
      ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |dSeq m y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖ := fun m ↦ by
    induction m with
    | zero => exact ⟨continuousOn_const, rfl, fun y _ ↦ by
        change |(0 : ℝ)| ≤ _; rw [abs_zero]
        exact mul_nonneg (by positivity) (solWeight_nonneg (norm_nonneg y))⟩
    | succ k ih => obtain ⟨_, _, hTc, hT0, hTbd⟩ := hT_props ih.1 ih.2.2; exact ⟨hTc, hT0, hTbd⟩
  have hdSeq_step : ∀ m : ℕ, ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |dSeq (m + 1) y - dSeq m y| ≤ (1 / 2 : ℝ) ^ m * (C_d * ε ^ 3) * solWeight α ‖y‖ := fun m ↦ by
    induction m with
    | zero => intro y hy; rw [pow_zero, one_mul]
              simpa only [dSeq, picardSeq, Pi.zero_apply, sub_zero] using (hdSeq_in 1).2.2 y hy
    | succ k ih =>
      intro y hy; change |T (dSeq (k + 1)) y - T (dSeq k) y| ≤ _
      simpa only [pow_succ', mul_assoc] using
        hT_lip (D := (1 / 2 : ℝ) ^ k * (C_d * ε ^ 3)) (by positivity)
          (hdSeq_in (k + 1)).1 (hdSeq_in k).1 (hdSeq_in (k + 1)).2.2 (hdSeq_in k).2.2 ih y hy
  obtain ⟨S_w, hSw⟩ := (isCompact_closedBall (0 : ℂ) ε⁻¹).exists_bound_of_continuousOn
    ((continuousOn_solWeight α).comp continuous_norm.continuousOn fun z _ ↦ norm_nonneg z)
  let K_cb := closedBall (0 : ℂ) ε⁻¹
  have : CompactSpace K_cb := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) ε⁻¹)
  let seqC : ℕ → C(K_cb, ℝ) := fun m ↦
    ⟨fun x ↦ dSeq m x.1, continuousOn_iff_continuous_domRestrict.mp (hdSeq_in m).1⟩
  have hcauchy : CauchySeq seqC := cauchySeq_of_le_geometric (1 / 2)
    (C_d * ε ^ 3 * max S_w 0) (by norm_num) fun m ↦ by
    rw [ContinuousMap.dist_le (by positivity)]; intro x
    rw [Real.dist_eq, show seqC m x - seqC (m + 1) x = -(dSeq (m + 1) x.1 - dSeq m x.1) by
      change dSeq m x.1 - dSeq (m + 1) x.1 = _; ring, abs_neg]
    have hS : solWeight α ‖x.1‖ ≤ max S_w 0 := by
      have h := hSw x.1 x.2; dsimp only [Function.comp_apply] at h
      rw [Real.norm_of_nonneg (solWeight_nonneg (norm_nonneg x.1))] at h
      exact h.trans (le_max_left _ _)
    exact (hdSeq_step m x.1 x.2).trans
      ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring))
  obtain ⟨dLim, hdLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let d : ℂ → ℝ := Function.extend Subtype.val dLim 0
  have hd_eq : ∀ y : ℂ, (hy : y ∈ closedBall (0 : ℂ) ε⁻¹) → d y = dLim ⟨y, hy⟩ := fun y hy ↦
    Subtype.val_injective.extend_apply dLim 0 ⟨y, hy⟩
  have hd_pt : ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, Tendsto (fun m ↦ dSeq m y) atTop (𝓝 (d y)) :=
    fun y hy ↦ by
      rw [hd_eq y hy]
      exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp hdLim).tendsto_at ⟨y, hy⟩
  have hd_cont : ContinuousOn d (closedBall 0 ε⁻¹) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact dLim.continuous.congr fun x ↦ (hd_eq x.1 x.2).symm
  have hd0 : d 0 = 0 := tendsto_nhds_unique (hd_pt 0 (mem_closedBall_self hR.le))
    (tendsto_const_nhds.congr fun m ↦ (hdSeq_in m).2.1.symm)
  have hd_bd : ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖ := fun y hy ↦
    le_of_tendsto (hd_pt y hy).abs (Eventually.of_forall fun m ↦ (hdSeq_in m).2.2 y hy)
  have hd_tail : ∀ m : ℕ, ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |dSeq m y - d y| ≤ 2 * (1 / 2 : ℝ) ^ m * (C_d * ε ^ 3) * solWeight α ‖y‖ := fun m y hy ↦ by
    refine le_of_tendsto ((tendsto_const_nhds.sub
      ((hd_pt y hy).comp (tendsto_add_atTop_nat m))).abs) (Eventually.of_forall fun k ↦ ?_)
    have h1 : dSeq (k + m) y - dSeq m y =
        ∑ j ∈ Finset.range k, (dSeq (j + m + 1) y - dSeq (j + m) y) := by
      induction k with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_add]; ring
    dsimp only [Function.comp_apply]; rw [abs_sub_comm, h1]
    calc |∑ j ∈ Finset.range k, (dSeq (j + m + 1) y - dSeq (j + m) y)|
        ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + m) * (C_d * ε ^ 3) * solWeight α ‖y‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ hdSeq_step (j + m) y hy)
      _ = (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) *
          ((1 / 2 : ℝ) ^ m * (C_d * ε ^ 3) * solWeight α ‖y‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ m * (C_d * ε ^ 3) * solWeight α ‖y‖ := by
          rw [geom_sum_eq (by norm_num),
            show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k by ring]
          have h2le : 2 - 2 * (1 / 2 : ℝ) ^ k ≤ 2 := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
          exact (mul_le_mul_of_nonneg_right h2le
            (mul_nonneg (by positivity) (solWeight_nonneg (norm_nonneg y)))).trans_eq (by ring)
  have hd_fix : ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, d y = T d y := fun y hy ↦ by
    refine tendsto_nhds_unique ((hd_pt y hy).comp (tendsto_add_atTop_nat 1)) ?_
    rw [Metric.tendsto_nhds]; intro r hr
    have hgeom : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (C_d * ε ^ 3 * solWeight α ‖y‖))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (C_d * ε ^ 3 * solWeight α ‖y‖)
    filter_upwards [hgeom.eventually (gt_mem_nhds hr)] with m hm
    rw [Real.dist_eq]
    exact (hT_lip (D := 2 * (1 / 2 : ℝ) ^ m * (C_d * ε ^ 3)) (by positivity) (hdSeq_in m).1
      hd_cont (hdSeq_in m).2.2 hd_bd (hd_tail m) y hy).trans_lt (by linarith)
  obtain ⟨hG_c, hG_bd, _, _, _⟩ := hT_props hd_cont hd_bd
  let U₀ : Opens ℂ := ⟨ball (0 : ℂ) ε⁻¹ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let F_d : ℂ → ℝ := fun y ↦ -bubblePotential α ‖y‖ * d y - E y - nqNonlin α hε_fn c d y
  have hsub_U₀ : (U₀ : Set ℂ) ⊆ closedBall 0 ε⁻¹ := sdiff_subset.trans ball_subset_closedBall
  have hdist_d : ∀ ψ : 𝓓(U₀, ℝ),
      ∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * d y = ∫ y : ℂ, (ψ : ℂ → ℝ) y * F_d y := by
    intro ψ
    have hdeq := fourierGreenOp_distributional_pde hα hα_nat hR (by positivity) hG_c hG_bd ψ
    have hswap1 : ∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * T d y =
        ∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * d y :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; by_cases hy : y ∈ closedBall (0 : ℂ) ε⁻¹
        · rw [hd_fix y hy]
        · have hnot : y ∉ tsupport (ψ : ℂ → ℝ) := fun h ↦
            hy (ball_subset_closedBall (ψ.tsupport_subset h).1)
          simp [image_eq_zero_of_notMem_tsupport fun h ↦
            hnot (TauCeti.tsupport_laplacian_subset _ h)])
    have hswap2 : ∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * T d y) =
        ∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * d y) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; by_cases hy : y ∈ closedBall (0 : ℂ) ε⁻¹
        · rw [hd_fix y hy]
        · simp [ψ.zero_on_compl fun h ↦ hy (ball_subset_closedBall h.1)])
    have hdiff_int : (∫ y : ℂ, (ψ : ℂ → ℝ) y * (-E y - nqNonlin α hε_fn c d y)) -
        (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * d y)) =
        ∫ y : ℂ, (ψ : ℂ → ℝ) y * F_d y := by
      have hint : ∀ {q : ℂ → ℝ}, ContinuousOn q (tsupport (ψ : ℂ → ℝ)) →
          Integrable (fun y : ℂ ↦ (ψ : ℂ → ℝ) y * q y) volume := fun hq ↦
        (integrableOn_iff_integrable_of_support_subset fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy))).mp
          ((ψ.continuous.continuousOn.mul hq).integrableOn_compact ψ.hasCompactSupport)
      rw [← integral_sub (hint (hG_c.mono (ψ.tsupport_subset.trans hsub_U₀)))
        (hint (q := fun y ↦ bubblePotential α ‖y‖ * d y)
          (((continuousOn_bubblePotential_punctured hα).mul (hd_cont.mono hsub_U₀)).mono
            ψ.tsupport_subset))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [F_d]; ring)
    change (∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * T d y) +
      (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * T d y)) = _ at hdeq
    rw [hswap1, hswap2] at hdeq; linarith
  have hU_c1 : ContDiffOn ℝ 1 (standardBubble α) U₀ :=
    U₀.isOpen.contDiffOn_iff.mpr fun y hy ↦ ((standardBubble_pde_ne_zero hy.2).1).of_le one_le_two
  have hr2α_c1 : ContDiffOn ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ (2 * α)) U₀ :=
    U₀.isOpen.contDiffOn_iff.mpr fun y hy ↦
      (Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hy.2)).comp y (contDiffAt_norm ℝ hy.2)
  have hV_c1 : ContDiffOn ℝ 1 (fun y : ℂ ↦ bubblePotential α ‖y‖) U₀ :=
    ((contDiffOn_const.mul hr2α_c1).mul hU_c1.exp).congr fun y _ ↦ by
      rw [bubblePotential_def, ← standardBubble_eq_radialBubble]
  have hd_c1 : ContDiffOn ℝ 1 d U₀ := contDiffOn_one_of_distributional_laplacian U₀
    (hd_cont.mono hsub_U₀)
    (((hV_c1.continuousOn.neg.mul (hd_cont.mono hsub_U₀)).sub (hE_c.mono hsub_U₀)).sub
      (((hE_c.neg.sub hG_c).congr fun y _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply]; ring).mono
        hsub_U₀)) hdist_d
  have hN_c1 : ContDiffOn ℝ 1 (nqNonlin α hε_fn c d) U₀ :=
    (((hr2α_c1.mul hU_c1.exp).mul (((hhε_c1.mul hc_c1.exp).mul
      ((hd_c1.exp.sub (contDiffOn_const (c := (1 : ℝ)))).sub hd_c1)).add
      (((hhε_c1.mul hc_c1.exp).sub (contDiffOn_const (c := 8 * (1 + α) ^ 2))).mul hd_c1)))).congr
        fun y hy ↦ by have hy0 : y ≠ 0 := hy.2; simp [nqNonlin_def, hy0]
  obtain ⟨hd_c2, hd_lap⟩ := contDiffOn_two_of_distributional_laplacian_c1 U₀
    (hd_cont.mono hsub_U₀) (((hV_c1.neg.mul hd_c1).sub hE_c1).sub hN_c1) hdist_d
  exact ⟨d, hd_cont, hd0, hd_bd, hd_c2, fun y hy ↦ by linarith [hd_lap y hy]⟩

/-! ### Part 4: Full Rescaled Singular Liouville Solution `v = U + c + d` -/

private lemma holderOnWith_mul_of_norm_le {f g : ℂ → ℝ} {K₁ K₂ M₁ M₂ γ : ℝ≥0} {s : Set ℂ}
    (hf : HolderOnWith K₁ γ f s) (hg : HolderOnWith K₂ γ g s)
    (hfM : ∀ x ∈ s, |f x| ≤ M₁) (hgM : ∀ x ∈ s, |g x| ≤ M₂) :
    HolderOnWith (M₁ * K₂ + M₂ * K₁) γ (fun x ↦ f x * g x) s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have h1 := holderOnWith_iff_dist_le.mp hf x hx y hy
    have h2 := holderOnWith_iff_dist_le.mp hg x hx y hy
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
      _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
          simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
      _ ≤ (M₁ : ℝ) * ((K₂ : ℝ) * dist x y ^ (γ : ℝ)) +
          ((K₁ : ℝ) * dist x y ^ (γ : ℝ)) * (M₂ : ℝ) :=
          add_le_add (mul_le_mul (hfM x hx) h2 (abs_nonneg _) M₁.coe_nonneg)
            (mul_le_mul h1 (hgM y hy) (abs_nonneg _) (by positivity))
      _ = ((M₁ * K₂ + M₂ * K₁ : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by push_cast; ring

private lemma lipschitzOnWith_of_contDiffOn_one {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℝ}
    (hg : ContDiffOn ℝ 1 g U) {x₀ : ℂ} {r : ℝ} (hcb : closedBall x₀ r ⊆ U) :
    ∃ L M : ℝ≥0, LipschitzOnWith L g (ball x₀ r) ∧ ∀ x ∈ ball x₀ r, ‖g x‖ ≤ M := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcb)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hg.continuousOn.mono hcb)
  refine ⟨L₀.toNNReal, M₀.toNNReal, (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ (hg.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hcb (ball_subset_closedBall hx))))
    (fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hL₀ x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal L₀)),
    fun x hx ↦ (hM₀ x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal M₀)⟩

private lemma lipschitzOnWith_norm_rpow_of_one_le {p : ℝ} (hp : 1 ≤ p) {x₀ : ℂ} {r : ℝ} :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun y : ℂ ↦ ‖y‖ ^ p) (ball x₀ r) := by
  let B : ℝ := ‖x₀‖ + r; let L : ℝ≥0 := (p * B ^ (p - 1)).toNNReal
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hB_le : ∀ {z : ℂ}, z ∈ ball x₀ r → ‖z‖ ≤ B := fun {z} hz ↦ by
    have h := mem_ball.mp hz; rw [dist_eq_norm] at h
    exact (by abel_nf : ‖z‖ = ‖(z - x₀) + x₀‖).trans_le
      ((norm_add_le _ _).trans (by dsimp [B]; linarith))
  have h_mvt : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ B → |b ^ p - a ^ p| ≤ L * |b - a| := fun
      {a b} ha hab hbB ↦ by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hlt (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt ht.1).ne')
    have hc_le : p * c ^ (p - 1) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha.trans hc.1.le) (hc.2.le.trans hbB) (by linarith))
      (by linarith)).trans (Real.le_coe_toNNReal _)
    have hba : 0 < b - a := sub_pos.mpr hlt; rw [eq_div_iff hba.ne'] at hceq
    rw [← hceq, abs_mul, abs_of_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (ha.trans hc.1.le) _)), abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right hc_le hba.le
  rw [Real.dist_eq]
  have htri : |‖x‖ - ‖y‖| ≤ dist x y := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le x y
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [abs_sub_comm]; rw [abs_sub_comm] at htri
    exact (h_mvt (norm_nonneg x) hxy (hB_le hy)).trans (mul_le_mul_of_nonneg_left htri L.coe_nonneg)
  · exact (h_mvt (norm_nonneg y) hyx (hB_le hx)).trans (mul_le_mul_of_nonneg_left htri L.coe_nonneg)

/-- Given an approximate profile `u0 = standardBubble α + c` with residual `E` and a fixed-point
perturbation `d`, the sum `v = u0 + d` is a full classical and distributional solution of
`Δv + ‖y‖ ^ (2 α) hε e^v = 0` on `ball 0 ε⁻¹`, and is `C²` across `0` when `0 ≤ α`. -/
theorem nonQuantizedRescaledSol_of_fixedPoint {α ε : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) {hε c E d : ℂ → ℝ}
    (hhε_cont : ContinuousOn hε (closedBall 0 ε⁻¹))
    (hhε_c1 : 0 ≤ α → ContDiffOn ℝ 1 hε (ball 0 ε⁻¹))
    (hc_cont : ContinuousOn c (closedBall 0 ε⁻¹)) (hc0 : c 0 = 0)
    (hu0_c2 : ContDiffOn ℝ 2 (fun y ↦ standardBubble α y + c y) (ball 0 ε⁻¹ \ {0}))
    (hu0_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      Laplacian.laplacian (fun z ↦ standardBubble α z + c z) y +
        ‖y‖ ^ (2 * α) * hε y * Real.exp (standardBubble α y + c y) = E y)
    (hd_cont : ContinuousOn d (closedBall 0 ε⁻¹)) (hd0 : d 0 = 0)
    (hd_c2 : ContDiffOn ℝ 2 d (ball 0 ε⁻¹ \ {0}))
    (hd_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      Laplacian.laplacian d y + bubblePotential α ‖y‖ * d y = -E y - nqNonlin α hε c d y) :
    let v : ℂ → ℝ := fun y ↦ standardBubble α y + c y + d y
    ContinuousOn v (closedBall 0 ε⁻¹) ∧ ContDiffOn ℝ 2 v (ball 0 ε⁻¹ \ {0}) ∧
    (0 ≤ α → ContDiffOn ℝ 2 v (ball 0 ε⁻¹)) ∧ v 0 = 0 ∧
    (∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      Laplacian.laplacian v y + ‖y‖ ^ (2 * α) * hε y * Real.exp (v y) = 0) ∧
    IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * hε y * Real.exp (v y)) (ball 0 ε⁻¹) ∧
    ∀ φ : 𝓓(openBall (0 : ℂ) ε⁻¹, ℝ),
      (∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v y) +
        (∫ y : ℂ, ‖y‖ ^ (2 * α) * hε y * Real.exp (v y) * (φ : ℂ → ℝ) y) = 0 := by
  intro v
  have hv_cont : ContinuousOn v (closedBall 0 ε⁻¹) :=
    ((continuousOn_standardBubble hα (closedBall 0 ε⁻¹)).add hc_cont).add hd_cont
  have hv_c2 : ContDiffOn ℝ 2 v (ball 0 ε⁻¹ \ {0}) := hu0_c2.add hd_c2
  have hv0 : v 0 = 0 := by
    dsimp only [v]; rw [standardBubble_eq_radialBubble, norm_zero, radialBubble_zero hα, hc0, hd0]
    ring
  have hv_pde : ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
      Laplacian.laplacian v y + ‖y‖ ^ (2 * α) * hε y * Real.exp (v y) = 0 := fun y hy ↦ by
    have hU₀ := (isOpen_ball.sdiff isClosed_singleton).mem_nhds hy
    have hadd := (hu0_c2.contDiffAt hU₀).laplacian_add (hd_c2.contDiffAt hU₀)
    have h_u0 := hu0_pde y hy; have h_d := hd_pde y hy; have hy0 : y ≠ 0 := hy.2
    rw [nqNonlin_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
      bubblePotential_def, ← standardBubble_eq_radialBubble] at h_d
    change Laplacian.laplacian v y =
      Laplacian.laplacian (fun z ↦ standardBubble α z + c z) y + Laplacian.laplacian d y at hadd
    have hexp_v : Real.exp (v y) =
        Real.exp (standardBubble α y) * Real.exp (c y) * Real.exp (d y) := by
      dsimp only [v]; rw [Real.exp_add, Real.exp_add]
    rw [Real.exp_add] at h_u0; rw [hadd, hexp_v]; linear_combination h_u0 + h_d
  have hv_int : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * hε y * Real.exp (v y)) (ball 0 ε⁻¹) :=
    integrableOn_singular_liouville_rhs hα hhε_cont hv_cont
  have hdist_full : ∀ φ : 𝓓(openBall (0 : ℂ) ε⁻¹, ℝ),
      ∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v y =
        ∫ y : ℂ, (φ : ℂ → ℝ) y * (-(‖y‖ ^ (2 * α) * hε y * Real.exp (v y))) := by
    let U₀ : Opens ℂ :=
      ⟨(openBall (0 : ℂ) ε⁻¹ : Set ℂ) \ {0},
        (openBall (0 : ℂ) ε⁻¹).isOpen.sdiff isClosed_singleton⟩
    refine distributional_laplacian_punctured_to_full (openBall (0 : ℂ) ε⁻¹)
      (hv_cont.mono ball_subset_closedBall) hv_int.neg.locallyIntegrableOn fun ψ ↦ ?_
    rw [integral_laplacian_mul_eq_integral_mul_laplacian U₀ hv_c2 ψ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ (U₀ : Set ℂ)
    · linear_combination (ψ : ℂ → ℝ) y * hv_pde y hy
    · simp only [ψ.zero_on_compl hy, Pi.zero_apply, zero_mul]
  have hv_c2_full : 0 ≤ α → ContDiffOn ℝ 2 v (ball 0 ε⁻¹) := fun hα0 ↦ by
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm (by simpa using hα_nat 0))
    have hv_c1 : ContDiffOn ℝ 1 v (ball 0 ε⁻¹) :=
      contDiffOn_one_of_distributional_laplacian (openBall (0 : ℂ) ε⁻¹)
        (hv_cont.mono ball_subset_closedBall)
        ((((continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul
          (hhε_cont.mono ball_subset_closedBall)).mul
          (Real.continuous_exp.comp_continuousOn (hv_cont.mono ball_subset_closedBall))).neg)
        hdist_full
    let γ : ℝ≥0 := if 2 * α < 1 then (2 * α).toNNReal else 1 / 2
    have hγ0 : 0 < γ := by
      dsimp only [γ]; split_ifs
      · exact Real.toNNReal_pos.mpr (by positivity)
      · norm_num
    have hγ1 : γ < 1 := by
      dsimp only [γ]; split_ifs with hlt
      · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ (by positivity)]; exact hlt)
      · norm_num
    refine (contDiffOn_two_of_distributional_laplacian_holder (openBall (0 : ℂ) ε⁻¹)
      (hv_cont.mono ball_subset_closedBall) hγ0 hγ1 (fun x hx ↦ ?_) hdist_full).1
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    obtain ⟨Lg, Mg, hg_lip, hg_M⟩ :=
      lipschitzOnWith_of_contDiffOn_one isOpen_ball (((hhε_c1 hα0).mul hv_c1.exp).neg) hcb
    obtain ⟨Mp_raw, hMp_raw⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity) :
        ContinuousOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α)) (closedBall x r))
    let Mp : ℝ≥0 := Mp_raw.toNNReal
    have hp_M : ∀ y ∈ ball x r, |‖y‖ ^ (2 * α)| ≤ Mp := fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using
        (hMp_raw y (ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal _)
    have hp_H : ∃ Kp : ℝ≥0, HolderOnWith Kp γ (fun y : ℂ ↦ ‖y‖ ^ (2 * α)) (ball x r) := by
      by_cases hlt : 2 * α < 1
      · have hγ_eq : (γ : ℝ) = 2 * α := by
          simp only [γ, hlt, ↓reduceIte]; exact Real.coe_toNNReal _ (by positivity)
        exact ⟨1, by simpa only [hγ_eq] using
          (TauCeti.holderWith_norm_rpow (E := ℂ) hγ1.le).holderOnWith _⟩
      · obtain ⟨Lp, hp_lip⟩ :=
          lipschitzOnWith_norm_rpow_of_one_le (x₀ := x) (r := r) (not_lt.mp hlt)
        exact ⟨Lp + 2 * Mp, hp_lip.holderOnWith_of_norm_le (fun y hy ↦ by
          simpa only [Real.norm_eq_abs] using hp_M y hy) hγ1.le⟩
    obtain ⟨Kp, hKp⟩ := hp_H
    refine ⟨r, hr, ball_subset_closedBall.trans hcb, Mp * (Lg + 2 * Mg) + Mg * Kp, ?_⟩
    rw [show (fun y ↦ -(‖y‖ ^ (2 * α) * hε y * Real.exp (v y))) =
        fun y ↦ ‖y‖ ^ (2 * α) * -(hε y * Real.exp (v y)) from funext fun _ ↦ by ring]
    exact holderOnWith_mul_of_norm_le hKp (hg_lip.holderOnWith_of_norm_le hg_M hγ1.le) hp_M
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hg_M y hy)
  refine ⟨hv_cont, hv_c2, hv_c2_full, hv0, hv_pde, hv_int, fun φ ↦ ?_⟩
  rw [hdist_full φ,
    show (fun y : ℂ ↦ (φ : ℂ → ℝ) y * (-(‖y‖ ^ (2 * α) * hε y * Real.exp (v y)))) =
      fun y ↦ -(‖y‖ ^ (2 * α) * hε y * Real.exp (v y) * (φ : ℂ → ℝ) y) from
      funext fun _ ↦ by ring,
    integral_neg, neg_add_cancel]

/-- Combined non-quantized rescaled solution existence theorem: given admissible `(hε, c, E)` with
approximate PDE `Δ(U + c) + ‖y‖^(2α) hε e^(U + c) = E` on `ball 0 ε⁻¹ \ {0}`, produces
`d` and `v = U + c + d` satisfying all classical, weighted, and distributional properties. -/
theorem exists_nonQuantizedRescaledSol {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    {C_E K₁ K₂ : ℝ} (hCE : 0 < C_E) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ ε₀ > 0, ∃ C_d > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ → ∀ {hε c E : ℂ → ℝ},
      ContinuousOn hε (closedBall 0 ε⁻¹) → (0 ≤ α → ContDiffOn ℝ 1 hε (ball 0 ε⁻¹)) →
      ContinuousOn c (closedBall 0 ε⁻¹) → c 0 = 0 → ContinuousOn E (closedBall 0 ε⁻¹) →
      ContDiffOn ℝ 1 hε (ball 0 ε⁻¹ \ {0}) → ContDiffOn ℝ 1 c (ball 0 ε⁻¹ \ {0}) →
      ContDiffOn ℝ 1 E (ball 0 ε⁻¹ \ {0}) →
      ContDiffOn ℝ 2 (fun y ↦ standardBubble α y + c y) (ball 0 ε⁻¹ \ {0}) →
      (∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
        Laplacian.laplacian (fun z ↦ standardBubble α z + c z) y +
          ‖y‖ ^ (2 * α) * hε y * Real.exp (standardBubble α y + c y) = E y) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |E y| ≤ C_E * ε ^ 3 * rhsWeight α ‖y‖) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |hε y * Real.exp (c y)| ≤ K₁) →
      (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |hε y * Real.exp (c y) - 8 * (1 + α) ^ 2| ≤ K₂ * ε * ‖y‖) →
      ∃ d : ℂ → ℝ,
        (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |d y| ≤ C_d * ε ^ 3 * solWeight α ‖y‖) ∧
        let v : ℂ → ℝ := fun y ↦ standardBubble α y + c y + d y
        ContinuousOn v (closedBall 0 ε⁻¹) ∧ ContDiffOn ℝ 2 v (ball 0 ε⁻¹ \ {0}) ∧
        (0 ≤ α → ContDiffOn ℝ 2 v (ball 0 ε⁻¹)) ∧ v 0 = 0 ∧
        (∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
          Laplacian.laplacian v y + ‖y‖ ^ (2 * α) * hε y * Real.exp (v y) = 0) ∧
        IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * hε y * Real.exp (v y)) (ball 0 ε⁻¹) ∧
        ∀ φ : 𝓓(openBall (0 : ℂ) ε⁻¹, ℝ),
          (∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v y) +
            (∫ y : ℂ, ‖y‖ ^ (2 * α) * hε y * Real.exp (v y) * (φ : ℂ → ℝ) y) = 0 := by
  obtain ⟨ε₀, hε₀, C_d, hCd, hFP⟩ := exists_nonQuantizedFixedPoint hα hα_nat hCE hK₁ hK₂
  refine ⟨ε₀, hε₀, C_d, hCd, fun {ε} hε hε_lt {hε_fn c E} hhε_c hhε_c1_full hc_c hc0 hE_c
      hhε_c1 hc_c1 hE_c1 hu0_c2 hu0_pde hE_bd hK₁_bd hK₂_bd ↦ ?_⟩
  obtain ⟨d, hd_c, hd0, hd_bd, hd_c2, hd_pde⟩ :=
    hFP hε hε_lt hhε_c hc_c hE_c hhε_c1 hc_c1 hE_c1 hE_bd hK₁_bd hK₂_bd
  exact ⟨d, hd_bd, nonQuantizedRescaledSol_of_fixedPoint hα hα_nat hhε_c hhε_c1_full hc_c hc0
    hu0_c2 hu0_pde hd_c hd0 hd_c2 hd_pde⟩

end Papers.arxiv_2305_07264

end
