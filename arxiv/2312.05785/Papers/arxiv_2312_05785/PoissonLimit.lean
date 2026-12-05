module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2312_05785.InfiniteLimits

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Canonical Poisson Measure Realization of the `r_D = \infty` Hierarchy

Connects the large negative selection (`r_D \to \infty`) hierarchical moment ODE
`\partial_t \mathcal{M}_k = \gamma \sum_{w=0}^{k-1} \binom{k}{w} \mathcal{M}_w` from Appendix B.2
of Ottino-Loffler and Victora, *On Possible Indicators of Negative Selection in Germinal Centers*
(`arXiv:2312.05785v1`), to the canonical Poisson measure `Po(\mathbb{R}, (\gamma t)_{\ge 0})`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Exact agreement of the `k = 0, 1, 2, 3` raw moments (`poisson_moment_zero_eq` through
  `poisson_moment_three_eq`) with `1`, `infDeathM1`, `infDeathM2`, and `infDeathM3`,
- Verification that the raw moments of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` solve
  `infDeathMomentDot` for every `k : \mathbb{N}`,
- Exact second and third central moments (`= \gamma t`) and standardized skewness
  `(\gamma t)^{-1/2} \to 0` as `t \to \infty`.
-/

public section
noncomputable section

namespace Papers.arxiv_2312_05785

open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

private def touchardPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * x ^ j

private def touchardDeriv (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (Nat.stirlingSecond k j : ℝ) * x ^ (j - 1)

private lemma hasDerivAt_touchardPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (touchardPoly k) (touchardDeriv k x) x := by
  unfold touchardPoly touchardDeriv
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hp := (hasDerivAt_pow j x).const_mul (Nat.stirlingSecond k j : ℝ)
  convert hp using 1; ring

private lemma touchardPoly_succ_eq (k : ℕ) (x : ℝ) :
    touchardPoly (k + 1) x = x * (touchardPoly k x + touchardDeriv k x) := by
  unfold touchardPoly touchardDeriv
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  simp_rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul,
    Finset.sum_add_distrib]
  have hsum2 :
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * x ^ (j + 1) =
        x * ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * x ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum1 :
      ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : ℕ) : ℝ) * (Nat.stirlingSecond k (j + 1) : ℝ) * x ^ (j + 1) =
        x * ∑ j ∈ Finset.range (k + 1),
          (j : ℝ) * (Nat.stirlingSecond k j : ℝ) * x ^ (j - 1) := by
    rw [Finset.sum_range_succ _ k,
      Nat.stirlingSecond_eq_zero_of_lt k.lt_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, Finset.mul_sum, Finset.sum_range_succ' _ k]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.add_sub_cancel]; ring
  rw [hsum1, hsum2]; ring

private lemma touchardDeriv_eq_sum_choose (k : ℕ) :
    ∀ x : ℝ, touchardDeriv k x =
      ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardPoly w x := by
  induction k with
  | zero => intro x; simp [touchardDeriv]
  | succ k ih =>
    intro x
    have hd_sum :
        HasDerivAt (touchardDeriv k)
          (∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardDeriv w x) x := by
      have hd0 :
          HasDerivAt (fun y : ℝ ↦ ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardPoly w y)
            (∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardDeriv w x) x :=
        HasDerivAt.fun_sum fun w _ ↦ (hasDerivAt_touchardPoly w x).const_mul (Nat.choose k w : ℝ)
      have hfun : touchardDeriv k =
          fun y : ℝ ↦ ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardPoly w y :=
        funext ih
      rwa [hfun]
    have hd_prod :
        HasDerivAt (fun y : ℝ ↦ y * (touchardPoly k y + touchardDeriv k y))
          (1 * (touchardPoly k x + touchardDeriv k x) +
            x * (touchardDeriv k x +
              ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardDeriv w x)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_touchardPoly k x).add hd_sum)
    have hfun_succ : touchardPoly (k + 1) =
        fun y : ℝ ↦ y * (touchardPoly k y + touchardDeriv k y) :=
      funext (touchardPoly_succ_eq k)
    rw [← hfun_succ] at hd_prod
    have heq := (hasDerivAt_touchardPoly (k + 1) x).unique hd_prod
    rw [heq, ih x, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hstep :
        ∑ w ∈ Finset.range k,
            (x * ((Nat.choose k w : ℝ) * touchardPoly w x) +
              x * ((Nat.choose k w : ℝ) * touchardDeriv w x)) =
          ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardPoly (w + 1) x := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [touchardPoly_succ_eq w x]; ring
    have hL :
        touchardPoly k x + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * touchardPoly w x =
          ∑ w ∈ Finset.range (k + 1), (Nat.choose k w : ℝ) * touchardPoly w x := by
      rw [Finset.sum_range_succ _ k, Nat.choose_self, Nat.cast_one, one_mul, add_comm]
    rw [hstep, hL, Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simp only [Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.cast_one]
    ring

/-- Zeroth raw moment of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `1`. -/
theorem poisson_moment_zero_eq (gamma t : ℝ) :
    ProbabilityTheory.moment id 0 Po(ℝ, (gamma * t).toNNReal) = 1 := by
  simp

/-- First raw moment of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `infDeathM1 gamma 0 t` for
`\gamma, t \ge 0`. -/
theorem poisson_moment_one_eq {gamma t : ℝ} (hgamma : 0 ≤ gamma) (ht : 0 ≤ t) :
    ProbabilityTheory.moment id 1 Po(ℝ, (gamma * t).toNNReal) = infDeathM1 gamma 0 t := by
  rw [ProbabilityTheory.moment_id_map_cast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hgamma ht), infDeathM1_def]
  simp [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Second raw moment of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `infDeathM2 gamma 0 0 t` for
`\gamma, t \ge 0`. -/
theorem poisson_moment_two_eq {gamma t : ℝ} (hgamma : 0 ≤ gamma) (ht : 0 ≤ t) :
    ProbabilityTheory.moment id 2 Po(ℝ, (gamma * t).toNNReal) = infDeathM2 gamma 0 0 t := by
  rw [ProbabilityTheory.moment_id_map_cast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hgamma ht), infDeathM2_def]
  simp [Finset.sum_range_succ, Nat.stirlingSecond]; ring

/-- Third raw moment of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `infDeathM3 gamma 0 0 0 t`
for `\gamma, t \ge 0`. -/
theorem poisson_moment_three_eq {gamma t : ℝ} (hgamma : 0 ≤ gamma) (ht : 0 ≤ t) :
    ProbabilityTheory.moment id 3 Po(ℝ, (gamma * t).toNNReal) = infDeathM3 gamma 0 0 0 t := by
  rw [ProbabilityTheory.moment_id_map_cast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hgamma ht), infDeathM3_def]
  simp [Finset.sum_range_succ, Nat.stirlingSecond]; ring

/-- For every `k : \mathbb{N}`, `\gamma > 0`, and `t > 0`, the `k`-th raw moment of the Poisson
distribution `Po(\mathbb{R}, (\gamma t)_{\ge 0})` solves the exact `r_D = \infty` hierarchical
moment ODE `\partial_t \mathcal{M}_k = \gamma \sum_{w=0}^{k-1} \binom{k}{w} \mathcal{M}_w`. -/
theorem hasDerivAt_poisson_moment {gamma t : ℝ} (hgamma : 0 < gamma) (ht : 0 < t) (k : ℕ) :
    HasDerivAt
      (fun s : ℝ ↦ ProbabilityTheory.moment id k Po(ℝ, (gamma * s).toNNReal))
      (infDeathMomentDot gamma
        (fun w ↦ ProbabilityTheory.moment id w Po(ℝ, (gamma * t).toNNReal)) k) t := by
  have hd_chain :
      HasDerivAt (fun s : ℝ ↦ touchardPoly k (gamma * s))
        (touchardDeriv k (gamma * t) * gamma) t :=
    (hasDerivAt_touchardPoly k (gamma * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul gamma)
  have hev : (fun s : ℝ ↦ ProbabilityTheory.moment id k Po(ℝ, (gamma * s).toNNReal)) =ᶠ[nhds t]
      fun s : ℝ ↦ touchardPoly k (gamma * s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [ProbabilityTheory.moment_id_map_cast_poissonMeasure,
      Real.coe_toNNReal _ (mul_nonneg (le_of_lt hgamma) (le_of_lt hs))]
    rfl
  rw [Filter.EventuallyEq.hasDerivAt_iff hev]
  convert hd_chain using 1
  rw [infDeathMomentDot_def, touchardDeriv_eq_sum_choose, mul_comm _ gamma]
  refine congrArg (gamma * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [ProbabilityTheory.moment_id_map_cast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg (le_of_lt hgamma) (le_of_lt ht))]
  rfl

/-- Second central moment (variance) of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `\gamma t`
for `\gamma, t \ge 0` (matching `infDeathC2 gamma 0 0 t`). -/
theorem poisson_centralMoment_two_eq {gamma t : ℝ} (hgamma : 0 ≤ gamma) (ht : 0 ≤ t) :
    ProbabilityTheory.centralMoment id 2 Po(ℝ, (gamma * t).toNNReal) = gamma * t := by
  set r : ℝ≥0 := (gamma * t).toNNReal
  have hLp : MeasureTheory.MemLp (id : ℝ → ℝ) 2 Po(ℝ, r) := by
    simpa using TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
  rw [ProbabilityTheory.centralMoment_two_eq hLp,
    poisson_moment_two_eq hgamma ht, poisson_moment_one_eq hgamma ht,
    infDeathM2_def, infDeathM1_def]
  ring

/-- Third central moment of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `\gamma t` for
`\gamma, t \ge 0` (matching `infDeathC3 gamma 0 0 0 t`). -/
theorem poisson_centralMoment_three_eq {gamma t : ℝ} (hgamma : 0 ≤ gamma) (ht : 0 ≤ t) :
    ProbabilityTheory.centralMoment id 3 Po(ℝ, (gamma * t).toNNReal) = gamma * t := by
  set r : ℝ≥0 := (gamma * t).toNNReal
  have hLp : MeasureTheory.MemLp (id : ℝ → ℝ) 3 Po(ℝ, r) := by
    simpa using TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 3
  rw [ProbabilityTheory.centralMoment_three_eq hLp,
    poisson_moment_three_eq hgamma ht, poisson_moment_two_eq hgamma ht,
    poisson_moment_one_eq hgamma ht,
    infDeathM3_def, infDeathM2_def, infDeathM1_def]
  ring

/-- Standardized skewness of `Po(\mathbb{R}, (\gamma t)_{\ge 0})` equals `(\gamma t)^{-1/2}`
for `\gamma, t > 0` and converges to `0` as `t \to \infty` (Appendix B.2, line 842). -/
theorem poisson_skewness_eq {gamma t : ℝ} (hgamma : 0 < gamma) (ht : 0 < t) :
    ProbabilityTheory.centralMoment id 3 Po(ℝ, (gamma * t).toNNReal) /
        (ProbabilityTheory.centralMoment id 2 Po(ℝ, (gamma * t).toNNReal)) ^ ((3 : ℝ) / 2) =
      (gamma * t) ^ (-(1 / 2 : ℝ)) := by
  have hgt : 0 < gamma * t := mul_pos hgamma ht
  rw [poisson_centralMoment_three_eq (le_of_lt hgamma) (le_of_lt ht),
    poisson_centralMoment_two_eq (le_of_lt hgamma) (le_of_lt ht)]
  conv_lhs => lhs; rw [← Real.rpow_one (gamma * t)]
  rw [← Real.rpow_sub hgt]; norm_num

/-- Long-time skewness decay `\lim_{t \to \infty} \mathrm{Skew}(Po(\mathbb{R}, (\gamma t)_{\ge 0}))
= 0` for `\gamma > 0`. -/
theorem tendsto_poisson_skewness_atTop {gamma : ℝ} (hgamma : 0 < gamma) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ProbabilityTheory.centralMoment id 3 Po(ℝ, (gamma * t).toNNReal) /
          (ProbabilityTheory.centralMoment id 2 Po(ℝ, (gamma * t).toNNReal)) ^ ((3 : ℝ) / 2))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (infDeathSkewness gamma 0 0 0) Filter.atTop (nhds 0) :=
    tendsto_infDeathSkewness_atTop hgamma 0 0 0
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [poisson_centralMoment_three_eq (le_of_lt hgamma) (le_of_lt ht),
    poisson_centralMoment_two_eq (le_of_lt hgamma) (le_of_lt ht),
    infDeathSkewness_def, infDeathC3_eq, infDeathC2_eq]
  ring

end Papers.arxiv_2312_05785
