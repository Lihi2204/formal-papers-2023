module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v1), https://arxiv.org/abs/2310.05351v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_05351.Setup

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Margin Equivalency and Asymptotic Margin Bounds (`arXiv:2310.05351v1`, Section 3.3 & Appendix C.8)

Formalization of the mutual comparison between one-vs-rest and one-vs-one spherical margins,
Gautschi's inequality for Gamma function ratios, circular (`d = 2`) and general-dimension packing
and covering bounds on the unit sphere `S^{d-1}`, and the resulting upper and lower bounds for
optimal Softmax Codes (`arXiv:2310.05351v1`, Section 3.3 and Appendix C.8):

1. **One-vs-rest vs. one-vs-one margin equivalency**: for every `W : OB d K` (`2 ≤ K`),
   `rhoOneVsOne W ^ 2 / 2 ≤ rhoOneVsRest W ≤ rhoOneVsOne W`.
2. **Gautschi's inequality**: for `0 < a` and `s ∈ (0, 1)`,
   `a ^ (1 - s) < Γ(a + 1) / Γ(a + s) < (a + 1) ^ (1 - s)`.
3. **Circular (`d = 2`) pairwise upper bound**: for `W : OB 2 K` (`2 ≤ K`),
   `rhoOneVsOne W ≤ 2 * sin (π / K) ≤ 2 * π / K`.
4. **Spherical cap covering lower bound**: for `2 ≤ d` and `2 ≤ K`, there exists `W : OB d K`
   with `rhoOneVsOne W ≥ (√π / K * (Γ((d + 1) / 2) / Γ(d / 2 + 1))) ^ (1 / (d - 1))`.
5. **Moore (1974) pairwise upper bound**: for `2 ≤ d`, `2 ≤ K`, and `W : OB d K`,
   `rhoOneVsOne W ≤ 2 * (2 * √π / K * (Γ((d + 1) / 2) / Γ(d / 2))) ^ (1 / (d - 1))`.
6. **Softmax Code margin bounds and Gautschi-simplified corollary**: upper and lower bounds on
   `max_{W ∈ OB(d, K)} rhoOneVsRest W` (and on `rhoOneVsRest W` for any `IsSoftmaxCode W`)
   under `K ≥ √(2 π √e d)`.

## Main declarations

* `Papers.arxiv_2310_05351.rhoOneVsRest_le_rhoOneVsOne`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_sq_div_two_le_rhoOneVsRest`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_sq_div_two_le_rhoOneVsRest_and_le`.
* `Papers.arxiv_2310_05351.gautschi_gamma_lt`, `Papers.arxiv_2310_05351.gautschi_gamma_le`,
  `Papers.arxiv_2310_05351.gautschi_gamma_lt_right`,
  `Papers.arxiv_2310_05351.gautschi_gamma_lt_left`.
* `Papers.arxiv_2310_05351.circleAngle`, `Papers.arxiv_2310_05351.circleAngle_bounds`,
  `Papers.arxiv_2310_05351.cos_sin_circleAngle`,
  `Papers.arxiv_2310_05351.coe_eq_cos_sin_circleAngle`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_circle_le`.
* `Papers.arxiv_2310_05351.exists_rhoOneVsOne_ge_lowerBound`,
  `Papers.arxiv_2310_05351.onevsone_lowerbound`.
* `Papers.arxiv_2310_05351.rhoOneVsOne_le_moore_upperBound`.
* `Papers.arxiv_2310_05351.softmax_code_objective_bound`,
  `Papers.arxiv_2310_05351.softmax_code_objective_bound_of_isSoftmaxCode`,
  `Papers.arxiv_2310_05351.softmax_code_objective_bound_simplified`,
  `Papers.arxiv_2310_05351.softmax_code_objective_bound_simplified_of_isSoftmaxCode`.

## Source correspondence

* Appendix C.8: `rhoOneVsOne_sq_div_two_le_rhoOneVsRest_and_le`.
* Appendix C.8 (Gautschi's inequality): `gautschi_gamma_lt`, `gautschi_gamma_le`.
* Appendix C.8: `exists_rhoOneVsOne_ge_lowerBound`,
  `onevsone_lowerbound`.
* Appendix C.8 (Moore 1974 upper bound): `rhoOneVsOne_circle_le`,
  `rhoOneVsOne_le_moore_upperBound`.
* Section 3.3 & App. C.8:
  `softmax_code_objective_bound`, `softmax_code_objective_bound_simplified`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05351

/-! ### 1. Margin Equivalency (`rhoOneVsOne ^ 2 / 2 ≤ rhoOneVsRest ≤ rhoOneVsOne`) -/

/-- The global one-vs-rest margin is at most the global one-vs-one margin (`2 ≤ K`). -/
theorem rhoOneVsRest_le_rhoOneVsOne {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W ≤ rhoOneVsOne W := by
  obtain ⟨k, j, hkj, hdist⟩ := exists_eq_rhoOneVsOne hK W
  have hj_mem : (W j : EuclideanSpace ℝ (Fin d)) ∈ otherWeightsHull W k :=
    subset_convexHull ℝ _ ⟨j, Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩, rfl⟩
  calc
    rhoOneVsRest W ≤ oneVsRestDist W k := rhoOneVsRest_le W k
    _ ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ :=
        oneVsRestDist_le_norm_sub hj_mem
    _ = rhoOneVsOne W := hdist.symm

/-- Half the squared one-vs-one margin is at most the one-vs-rest margin (`2 ≤ K`). -/
theorem rhoOneVsOne_sq_div_two_le_rhoOneVsRest {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsOne W ^ 2 / 2 ≤ rhoOneVsRest W := by
  rw [le_rhoOneVsRest_iff hK W]
  intro k
  rw [le_oneVsRestDist_iff hK]
  intro y hy
  obtain ⟨w, hw_nonneg, hwk, hw_sum, rfl⟩ := (mem_otherWeightsHull_iff W k).1 hy
  let wk : EuclideanSpace ℝ (Fin d) := (W k : EuclideanSpace ℝ (Fin d))
  let yv : EuclideanSpace ℝ (Fin d) := ∑ j : Fin K, w j • (W j : EuclideanSpace ℝ (Fin d))
  have hcs : ⟪wk - yv, wk⟫ ≤ ‖wk - yv‖ := by
    simpa [wk, ob_norm_eq_one W k, mul_one] using real_inner_le_norm (wk - yv) wk
  have hinner_eq :
      ⟪wk - yv, wk⟫ = ∑ j : Fin K, w j * (1 - ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫) := by
    have hsub : ∑ j : Fin K, w j * (1 - ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫) =
        (∑ j : Fin K, w j) - ∑ j : Fin K, w j * ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫ := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hsub, hw_sum, inner_sub_left, ob_inner_self_eq_one W k, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
  have hterm_le : ∀ j : Fin K,
      w j * (rhoOneVsOne W ^ 2 / 2) ≤ w j * (1 - ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp [hwk]
    · have hrho_le : rhoOneVsOne W ≤ ‖wk - (W j : EuclideanSpace ℝ (Fin d))‖ :=
        rhoOneVsOne_le hK W (Ne.symm hjk)
      have hsq_le : rhoOneVsOne W ^ 2 ≤ ‖wk - (W j : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
        pow_le_pow_left₀ (rhoOneVsOne_nonneg hK W) hrho_le 2
      have hnorm_sq : ‖wk - (W j : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
          2 - 2 * ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫ := by
        rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j,
          real_inner_comm wk (W j : EuclideanSpace ℝ (Fin d))]
        ring
      have hhalf : rhoOneVsOne W ^ 2 / 2 ≤ 1 - ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫ := by
        linarith
      exact mul_le_mul_of_nonneg_left hhalf (hw_nonneg j)
  have hsum_le : rhoOneVsOne W ^ 2 / 2 ≤ ⟪wk - yv, wk⟫ := by
    calc
      rhoOneVsOne W ^ 2 / 2 = ∑ j : Fin K, w j * (rhoOneVsOne W ^ 2 / 2) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ j : Fin K, w j * (1 - ⟪(W j : EuclideanSpace ℝ (Fin d)), wk⟫) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ⟪wk - yv, wk⟫ := hinner_eq.symm
  exact hsum_le.trans hcs

/-- Mutual comparison between one-vs-rest and one-vs-one margins for any `W : OB d K` (`2 ≤ K`):
`rhoOneVsRest W ≤ rhoOneVsOne W` and `rhoOneVsOne W ^ 2 / 2 ≤ rhoOneVsRest W`. -/
theorem rhoOneVsOne_sq_div_two_le_rhoOneVsRest_and_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W ≤ rhoOneVsOne W ∧ rhoOneVsOne W ^ 2 / 2 ≤ rhoOneVsRest W :=
  ⟨rhoOneVsRest_le_rhoOneVsOne hK W, rhoOneVsOne_sq_div_two_le_rhoOneVsRest hK W⟩

/-! ### 2. Gautschi's Inequality for Ratios of Gamma Functions -/

/-- Helper from log-convexity of `Gamma`: for `0 < x` and `s ∈ (0, 1)`,
`Gamma (x + s) ≤ x ^ s * Gamma x`. -/
private lemma gamma_add_le_rpow_mul_gamma {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo 0 1) :
    Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hx1 h1s hs.1
    (sub_add_cancel 1 s)
  have harg : (1 - s) * x + s * (x + 1) = x + s := by ring
  rw [harg, Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at hconv
  calc
    Real.Gamma (x + s) ≤ Real.Gamma x ^ (1 - s) * (x ^ s * Real.Gamma x ^ s) := hconv
    _ = x ^ s * (Real.Gamma x ^ (1 - s) * Real.Gamma x ^ s) := by ring
    _ = x ^ s * Real.Gamma x := by
      rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx), sub_add_cancel, Real.rpow_one]

/-- Non-strict lower bound in Gautschi's inequality: `a ^ (1 - s) ≤ Γ(a + 1) / Γ(a + s)`. -/
private lemma rpow_one_sub_le_gamma_div {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Ioo 0 1) :
    a ^ (1 - s) ≤ Real.Gamma (a + 1) / Real.Gamma (a + s) := by
  have hle := gamma_add_le_rpow_mul_gamma ha hs
  have hGpos : 0 < Real.Gamma (a + s) := Real.Gamma_pos_of_pos (by linarith [hs.1])
  rw [le_div_iff₀ hGpos]
  calc
    a ^ (1 - s) * Real.Gamma (a + s) ≤ a ^ (1 - s) * (a ^ s * Real.Gamma a) :=
      mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ha.le _)
    _ = (a ^ (1 - s) * a ^ s) * Real.Gamma a := by ring
    _ = Real.Gamma (a + 1) := by
      rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one, Real.Gamma_add_one ha.ne']

/-- Strict Gautschi inequality for the Gamma function: for all `a > 0` and `s ∈ (0, 1)`,
`a ^ (1 - s) < Real.Gamma (a + 1) / Real.Gamma (a + s) < (a + 1) ^ (1 - s)`. -/
theorem gautschi_gamma_lt {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Ioo 0 1) :
    a ^ (1 - s) < Real.Gamma (a + 1) / Real.Gamma (a + s) ∧
      Real.Gamma (a + 1) / Real.Gamma (a + s) < (a + 1) ^ (1 - s) := by
  have has_pos : 0 < a + s := by linarith [hs.1]
  have h1s_mem : 1 - s ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
  have hG_as_pos : 0 < Real.Gamma (a + s) := Real.Gamma_pos_of_pos has_pos
  have hupper_le : Real.Gamma (a + 1) / Real.Gamma (a + s) ≤ (a + s) ^ (1 - s) := by
    have hle := gamma_add_le_rpow_mul_gamma has_pos h1s_mem
    have harg : a + s + (1 - s) = a + 1 := by ring
    rw [harg] at hle
    exact (div_le_iff₀ hG_as_pos).2 hle
  have hupper : Real.Gamma (a + 1) / Real.Gamma (a + s) < (a + 1) ^ (1 - s) :=
    lt_of_le_of_lt hupper_le (Real.rpow_lt_rpow has_pos.le (by linarith [hs.2]) (sub_pos.mpr hs.2))
  have hnext := rpow_one_sub_le_gamma_div (a := a + 1) (s := s) (by linarith) hs
  have hnext_eq : Real.Gamma (a + 1 + 1) / Real.Gamma (a + 1 + s) =
      ((a + 1) / (a + s)) * (Real.Gamma (a + 1) / Real.Gamma (a + s)) := by
    have h1 : Real.Gamma (a + 1 + 1) = (a + 1) * Real.Gamma (a + 1) :=
      Real.Gamma_add_one (by linarith)
    have h2 : Real.Gamma (a + 1 + s) = (a + s) * Real.Gamma (a + s) := by
      rw [show a + 1 + s = (a + s) + 1 by ring, Real.Gamma_add_one has_pos.ne']
    rw [h1, h2, div_mul_div_comm]
  rw [hnext_eq] at hnext
  have ha1_pos : 0 < a + 1 := by linarith
  have hratio_ge : (a + s) * (a + 1) ^ (-s) ≤ Real.Gamma (a + 1) / Real.Gamma (a + s) := by
    have h1 : (a + s) / (a + 1) * (a + 1) ^ (1 - s) ≤
        Real.Gamma (a + 1) / Real.Gamma (a + s) := by
      have hmul := mul_le_mul_of_nonneg_left hnext (by positivity : 0 ≤ (a + s) / (a + 1))
      have hcancel : (a + s) / (a + 1) *
          (((a + 1) / (a + s)) * (Real.Gamma (a + 1) / Real.Gamma (a + s))) =
          Real.Gamma (a + 1) / Real.Gamma (a + s) := by
        rw [← mul_assoc, div_mul_div_cancel₀ ha1_pos.ne', div_self has_pos.ne', one_mul]
      rwa [hcancel] at hmul
    have hpow : (a + s) / (a + 1) * (a + 1) ^ (1 - s) = (a + s) * (a + 1) ^ (-s) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (a + 1), ← Real.rpow_add ha1_pos]
      congr 2
      ring
    rwa [hpow] at h1
  have hlog : (1 - s) * Real.log a + s * Real.log (a + 1) <
      Real.log ((1 - s) * a + s * (a + 1)) :=
    strictConcaveOn_log_Ioi.2 ha ha1_pos (by linarith : a ≠ a + 1)
      (sub_pos.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hmean : a ^ (1 - s) * (a + 1) ^ s < a + s := by
    have harg : (1 - s) * a + s * (a + 1) = a + s := by ring
    rw [harg, ← Real.log_rpow ha (1 - s), ← Real.log_rpow ha1_pos s,
      ← Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos ha1_pos _).ne'] at hlog
    exact (Real.log_lt_log_iff (by positivity) has_pos).1 hlog
  have hlower : a ^ (1 - s) < Real.Gamma (a + 1) / Real.Gamma (a + s) := by
    refine lt_of_lt_of_le ?_ hratio_ge
    have hmul := mul_lt_mul_of_pos_right hmean (Real.rpow_pos_of_pos ha1_pos (-s))
    have hcancel : (a ^ (1 - s) * (a + 1) ^ s) * (a + 1) ^ (-s) = a ^ (1 - s) := by
      rw [mul_assoc, ← Real.rpow_add ha1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    rwa [hcancel] at hmul
  exact ⟨hlower, hupper⟩

/-- Non-strict Gautschi inequality for the Gamma function: for all `a > 0` and `s ∈ (0, 1)`,
`a ^ (1 - s) ≤ Real.Gamma (a + 1) / Real.Gamma (a + s) ≤ (a + 1) ^ (1 - s)`. -/
theorem gautschi_gamma_le {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Ioo 0 1) :
    a ^ (1 - s) ≤ Real.Gamma (a + 1) / Real.Gamma (a + s) ∧
      Real.Gamma (a + 1) / Real.Gamma (a + s) ≤ (a + 1) ^ (1 - s) :=
  ⟨(gautschi_gamma_lt ha hs).1.le, (gautschi_gamma_lt ha hs).2.le⟩

/-- Strict lower bound in Gautschi's inequality for `0 < a` and `s ∈ (0, 1)`. -/
theorem gautschi_gamma_lt_left {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Ioo 0 1) :
    a ^ (1 - s) < Real.Gamma (a + 1) / Real.Gamma (a + s) :=
  (gautschi_gamma_lt ha hs).1

/-- Strict upper bound in Gautschi's inequality for `0 < a` and `s ∈ (0, 1)`. -/
theorem gautschi_gamma_lt_right {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Ioo 0 1) :
    Real.Gamma (a + 1) / Real.Gamma (a + s) < (a + 1) ^ (1 - s) :=
  (gautschi_gamma_lt ha hs).2

/-! ### 3. Circular (`d = 2`) Pairwise Upper Bound -/

/-- Polar angle in `[0, 2π)` of a unit vector `u` on the unit circle `S¹ ⊆ ℝ²`. -/
noncomputable def circleAngle (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  let θ := Complex.arg ⟨(u : EuclideanSpace ℝ (Fin 2)) 0, (u : EuclideanSpace ℝ (Fin 2)) 1⟩
  if 0 ≤ θ then θ else θ + 2 * Real.pi

/-- Definitional unfolding of `circleAngle`. -/
theorem circleAngle_def (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleAngle u =
      let θ := Complex.arg ⟨(u : EuclideanSpace ℝ (Fin 2)) 0, (u : EuclideanSpace ℝ (Fin 2)) 1⟩
      if 0 ≤ θ then θ else θ + 2 * Real.pi :=
  rfl

/-- `circleAngle u` lies in `[0, 2π)`. -/
theorem circleAngle_bounds (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 ≤ circleAngle u ∧ circleAngle u < 2 * Real.pi := by
  let z : ℂ := ⟨(u : EuclideanSpace ℝ (Fin 2)) 0, (u : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hmem := Complex.arg_mem_Ioc z
  dsimp only [circleAngle]
  change (0 ≤ if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) ∧
    (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) < 2 * Real.pi
  split_ifs with h
  · exact ⟨h, by linarith [hmem.2, Real.pi_pos]⟩
  · exact ⟨by linarith [hmem.1], by linarith [not_le.1 h]⟩

/-- Cosine and sine of `circleAngle u` recover the two Cartesian coordinates of `u`. -/
theorem cos_sin_circleAngle (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Real.cos (circleAngle u) = (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
      Real.sin (circleAngle u) = (u : EuclideanSpace ℝ (Fin 2)) 1 := by
  let z : ℂ := ⟨(u : EuclideanSpace ℝ (Fin 2)) 0, (u : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hnorm_sq :
      (u : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h1 : ‖(u : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 u.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, hnorm_sq]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hcos : Real.cos (Complex.arg z) = (u : EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin (Complex.arg z) = (u : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Complex.sin_arg, hz_norm, div_one]
  dsimp only [circleAngle]
  change Real.cos (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = _ ∧
    Real.sin (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = _
  split_ifs
  · exact ⟨hcos, hsin⟩
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨hcos, hsin⟩

/-- Cartesian coordinate representation of `u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` via
`circleAngle u`. -/
theorem coe_eq_cos_sin_circleAngle (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (u : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (circleAngle u), Real.sin (circleAngle u)] := by
  ext i; fin_cases i
  · exact (cos_sin_circleAngle u).1.symm
  · exact (cos_sin_circleAngle u).2.symm

private lemma norm_sub_circle_eq (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2π : δ ≤ 2 * Real.pi)
    (hcos : Real.cos (circleAngle v - circleAngle u) = Real.cos δ) :
    ‖(u : EuclideanSpace ℝ (Fin 2)) - (v : EuclideanSpace ℝ (Fin 2))‖ =
      2 * Real.sin (δ / 2) := by
  have hu := cos_sin_circleAngle u; have hv := cos_sin_circleAngle v
  have hsq : ‖(u : EuclideanSpace ℝ (Fin 2)) - (v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (2 * Real.sin (δ / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← hu.1, ← hu.2,
      ← hv.1, ← hv.2]
    have hid : (Real.cos (circleAngle u) - Real.cos (circleAngle v)) ^ 2 +
        (Real.sin (circleAngle u) - Real.sin (circleAngle v)) ^ 2 =
        2 - 2 * Real.cos (circleAngle v - circleAngle u) := by
      rw [Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq (circleAngle u) +
        Real.cos_sq_add_sin_sq (circleAngle v)
    have hhalf : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h2 : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
        simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (δ / 2)
      linarith [Real.cos_sq_add_sin_sq (δ / 2)]
    rw [hid, hcos, hhalf]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))).1 hsq

/-- Pairwise margin upper bound on the unit circle (`d = 2`): for `2 ≤ K` and `W : OB 2 K`,
`rhoOneVsOne W ≤ 2 * Real.sin (Real.pi / K)` and `rhoOneVsOne W ≤ 2 * Real.pi / K`. -/
theorem rhoOneVsOne_circle_le {K : ℕ} (hK : 2 ≤ K) (W : OB 2 K) :
    rhoOneVsOne W ≤ 2 * Real.sin (Real.pi / K) ∧ rhoOneVsOne W ≤ 2 * Real.pi / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpiK_nonneg : 0 ≤ Real.pi / K := div_nonneg Real.pi_pos.le hK_pos.le
  have hsin_le_pi : 2 * Real.sin (Real.pi / K) ≤ 2 * Real.pi / K := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Real.sin_le hpiK_nonneg) (by norm_num)
  suffices hsin : rhoOneVsOne W ≤ 2 * Real.sin (Real.pi / K) from
    ⟨hsin, hsin.trans hsin_le_pi⟩
  by_cases hinj : Function.Injective W
  · let φ : Fin K → ℝ := fun k ↦ circleAngle (W k)
    have hφ_inj : Function.Injective φ := by
      intro k j hkj
      apply hinj
      ext i
      fin_cases i
      · change (W k : EuclideanSpace ℝ (Fin 2)) 0 = (W j : EuclideanSpace ℝ (Fin 2)) 0
        rw [← (cos_sin_circleAngle (W k)).1, ← (cos_sin_circleAngle (W j)).1]
        exact congrArg Real.cos hkj
      · change (W k : EuclideanSpace ℝ (Fin 2)) 1 = (W j : EuclideanSpace ℝ (Fin 2)) 1
        rw [← (cos_sin_circleAngle (W k)).2, ← (cos_sin_circleAngle (W j)).2]
        exact congrArg Real.sin hkj
    let S : Finset ℝ := Finset.univ.image φ
    have hS_card : S.card = K := by
      rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ, Fintype.card_fin]
    let e : Fin K ↪o ℝ := S.orderEmbOfFin hS_card
    have he_mem : ∀ i : Fin K, e i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hS_card i
    have he_bounds : ∀ i : Fin K, 0 ≤ e i ∧ e i < 2 * Real.pi := by
      intro i
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 (he_mem i)
      rw [← hk]
      exact circleAngle_bounds (W k)
    let nextIdx : Fin K → Fin K := fun i ↦
      if h : i.1 + 1 < K then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
    let gap : Fin K → ℝ := fun i ↦
      if h : i.1 + 1 < K then e ⟨i.1 + 1, h⟩ - e i else e ⟨0, by omega⟩ + 2 * Real.pi - e i
    have hgap_pos : ∀ i : Fin K, 0 < gap i := by
      intro i
      dsimp only [gap]
      split_ifs with h
      · exact sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1)))
      · linarith [(he_bounds i).2, (he_bounds ⟨0, by omega⟩).1]
    have hgap_sum : ∑ i : Fin K, gap i = 2 * Real.pi := by
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      have h1 : ∑ i : Fin (m + 1), gap i =
          (∑ i : Fin (m + 1),
            if h : i.1 + 1 < m + 1 then e ⟨i.1 + 1, h⟩ else e ⟨0, by omega⟩ + 2 * Real.pi) -
            ∑ i : Fin (m + 1), e i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [gap]
        split_ifs <;> ring
      rw [h1]
      have hA : (∑ i : Fin (m + 1),
          if h : i.1 + 1 < m + 1 then e ⟨i.1 + 1, h⟩ else e ⟨0, by omega⟩ + 2 * Real.pi) =
          (∑ j : Fin m, e j.succ) + (e 0 + 2 * Real.pi) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dite_eq_left (by simp [j.isLt] : j.castSucc.1 + 1 < m + 1)]
          rfl
        · rw [dite_eq_right (by simp : ¬ ((Fin.last m).1 + 1 < m + 1))]
          rfl
      rw [hA, Fin.sum_univ_succ e]
      ring
    obtain ⟨i₀, _, hi₀_le⟩ : ∃ i ∈ (Finset.univ : Finset (Fin K)), gap i ≤ 2 * Real.pi / K := by
      by_contra hnot
      push Not at hnot
      have hlt : ∑ _i : Fin K, (2 * Real.pi / K) < ∑ i : Fin K, gap i :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i hi ↦ hnot i hi
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hK_pos.ne'] at hlt
      linarith
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.1 (he_mem i₀)
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.1 (he_mem (nextIdx i₀))
    have hk_ne : k₁ ≠ k₂ := by
      intro heq
      have hij : i₀ = nextIdx i₀ := e.injective (by rw [← hk₁, ← hk₂, heq])
      dsimp only [nextIdx] at hij
      split_ifs at hij with h
      · exact (Nat.ne_of_lt (Nat.lt_succ_self i₀.1)) (congrArg Fin.val hij)
      · have hval : i₀.1 = 0 := congrArg Fin.val hij
        omega
    have hcos_eq : Real.cos (circleAngle (W k₂) - circleAngle (W k₁)) = Real.cos (gap i₀) := by
      change Real.cos (φ k₂ - φ k₁) = Real.cos (gap i₀)
      rw [hk₁, hk₂]
      dsimp only [nextIdx, gap]
      split_ifs with h
      · rfl
      · have harg : e ⟨0, by omega⟩ - e i₀ =
            (e ⟨0, by omega⟩ + 2 * Real.pi - e i₀) - 2 * Real.pi := by ring
        rw [harg, Real.cos_sub_two_pi]
    have hgap_pi : gap i₀ ≤ Real.pi := by
      have h2K : (2 : ℝ) ≤ K := by exact_mod_cast hK
      calc
        gap i₀ ≤ 2 * Real.pi / K := hi₀_le
        _ ≤ 2 * Real.pi / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2K
        _ = Real.pi := by ring
    have hdist : ‖(W k₁ : EuclideanSpace ℝ (Fin 2)) - (W k₂ : EuclideanSpace ℝ (Fin 2))‖ =
        2 * Real.sin (gap i₀ / 2) :=
      norm_sub_circle_eq (W k₁) (W k₂) (hgap_pos i₀).le (by linarith [hgap_pi, Real.pi_pos]) hcos_eq
    have hsin_mono : Real.sin (gap i₀ / 2) ≤ Real.sin (Real.pi / K) := by
      have h2K : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hpi_half : Real.pi / K ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2K
      have hgap_half : gap i₀ / 2 ≤ Real.pi / K := by
        rw [div_le_div_iff₀ (by norm_num) hK_pos]
        rw [le_div_iff₀ hK_pos] at hi₀_le
        linarith
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hgap_pos i₀, Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hpi_half⟩ hgap_half
    calc
      rhoOneVsOne W ≤
          ‖(W k₁ : EuclideanSpace ℝ (Fin 2)) - (W k₂ : EuclideanSpace ℝ (Fin 2))‖ :=
        rhoOneVsOne_le hK W hk_ne
      _ = 2 * Real.sin (gap i₀ / 2) := hdist
      _ ≤ 2 * Real.sin (Real.pi / K) := by linarith
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨k, j, hWkj, hkj⟩ := hinj
    have hnorm0 : ‖(W k : EuclideanSpace ℝ (Fin 2)) - (W j : EuclideanSpace ℝ (Fin 2))‖ = 0 := by
      rw [hWkj, sub_self, norm_zero]
    have hsin_nonneg : 0 ≤ 2 * Real.sin (Real.pi / K) := by
      have h2K : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hle : Real.pi / K ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hpiK_nonneg hle)
    calc
      rhoOneVsOne W ≤
          ‖(W k : EuclideanSpace ℝ (Fin 2)) - (W j : EuclideanSpace ℝ (Fin 2))‖ :=
        rhoOneVsOne_le hK W hkj
      _ = 0 := hnorm0
      _ ≤ 2 * Real.sin (Real.pi / K) := hsin_nonneg

/-! ### 4. Sphere Coordinate Expectation Formula & Lemma C.13 (`thm:onevsone-lowerbound`) -/

/-- Beta value `B(1 / 2, (d - 1) / 2)` expressed via `Gamma((d + 1) / 2) / Gamma(d / 2)`. -/
private lemma beta_one_half_eq {d : ℕ} (hd : 2 ≤ d) :
    beta (1 / 2) (((d : ℝ) - 1) / 2) =
      2 * Real.sqrt Real.pi / ((d : ℝ) - 1) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  change beta (1 / 2) a =
    2 * Real.sqrt Real.pi / ((d : ℝ) - 1) *
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))
  have ha : 0 < a := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  have h2a : (d : ℝ) - 1 = 2 * a := by dsimp [a]; ring
  have h12a : (1 / 2 : ℝ) + a = (d : ℝ) / 2 := by dsimp [a]; ring
  have ha1 : a + 1 = ((d : ℝ) + 1) / 2 := by dsimp [a]; ring
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, h12a]
  have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hGa_eq : Real.Gamma a = Real.Gamma (a + 1) / a :=
    (eq_div_iff ha.ne').2 ((mul_comm (Real.Gamma a) a).trans hGa1.symm)
  rw [hGa_eq, h2a, ha1]
  have hGd_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  field_simp [ha.ne', hGd_pos.ne']

/-- For `2 ≤ d` and `w ∈ S^{d-1}`, integrating `u ↦ g ⟪w, u⟫` against `uniformSphereMeasure`
reduces to the Beta-weighted interval integral on `[-1, 1]`. -/
private lemma integral_comp_inner_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ⟪(w : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ *
        ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (((d : ℝ) - 1) / 2 - 1) * g z := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  change ∫ u : sphere (0 : E) 1, g ⟪(w : E), (u : E)⟫ ∂uniformSphereMeasure E =
    (beta (1 / 2) a)⁻¹ * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a - 1) * g z
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hwnorm : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hmap : (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪(w : E), (u : E)⟫) =
      (betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) := by
    simpa [E, a, hfin, hwnorm] using
      TauCeti.Probability.map_inner_uniformSphereMeasure (E := E) (by omega) (w : E)
  obtain ⟨C, hC⟩ := hg_bdd
  have hinner_meas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪(w : E), (u : E)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have haff_meas : Measurable (fun x : ℝ ↦ -1 + 2 * x) := by fun_prop
  have hg_int1 : Integrable g
      ((uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪(w : E), (u : E)⟫)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hC z)
  have hg_int2 : Integrable g ((betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x)) := by
    rw [← hmap]; exact hg_int1
  have hstep1 : ∫ u : sphere (0 : E) 1, g ⟪(w : E), (u : E)⟫ ∂uniformSphereMeasure E =
      ∫ x : ℝ, betaPDFReal a a x * g (-1 + 2 * x) := by
    rw [← integral_map hinner_meas.aemeasurable hg_int1.aestronglyMeasurable, hmap,
      integral_map haff_meas.aemeasurable hg_int2.aestronglyMeasurable,
      TauCeti.Probability.integral_betaMeasure_eq ha ha]
    simp_rw [smul_eq_mul]
  have hsupp : Function.support (fun x : ℝ ↦ betaPDFReal a a x * g (-1 + 2 * x)) ⊆
      Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    have hpdf0 : betaPDFReal a a x = 0 := by
      rw [betaPDFReal, ite_eq_right]
      intro hlt
      exact hx_not ⟨hlt.1, hlt.2.le⟩
    exact hx (by simp [hpdf0])
  have hstep2 : (∫ x : ℝ, betaPDFReal a a x * g (-1 + 2 * x)) =
      (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, betaPDFReal a a ((z + 1) / 2) * g z := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun z ↦ betaPDFReal a a ((z + 1) / 2) * g z) two_ne_zero (-1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    have hlim0 : (2 : ℝ) * 0 + -1 = -1 := by ring
    have hlim1 : (2 : ℝ) * 1 + -1 = 1 := by ring
    rw [hlim0, hlim1, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hx1 : (2 * x + -1 + 1) / 2 = x := by ring
    have hx2 : 2 * x + -1 = -1 + 2 * x := by ring
    rw [hx1, hx2]
  have hcongr : (∫ z in (-1 : ℝ)..1, betaPDFReal a a ((z + 1) / 2) * g z) =
      ∫ z in (-1 : ℝ)..1, (2 * (beta (1 / 2) a)⁻¹) * ((1 - z ^ 2) ^ (a - 1) * g z) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun z hz ↦ ?_
    rw [TauCeti.Probability.betaPDFReal_self_add_one_div_two a hz]
    ring
  have hpull : (∫ z in (-1 : ℝ)..1, (2 * (beta (1 / 2) a)⁻¹) * ((1 - z ^ 2) ^ (a - 1) * g z)) =
      (2 * (beta (1 / 2) a)⁻¹) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a - 1) * g z :=
    intervalIntegral.integral_const_mul _ _
  rw [hstep1, hstep2, hcongr, hpull]
  ring

/-- Antiderivative evaluation: for `0 < a` and `-1 ≤ u ≤ 1`,
`∫ z in u..1, z * (1 - z ^ 2) ^ (a - 1) = (1 - u ^ 2) ^ a / (2 * a)`. -/
private lemma intervalIntegral_mul_one_sub_sq_rpow {a u : ℝ} (ha : 0 < a)
    (hu_lo : -1 ≤ u) (hu_hi : u ≤ 1) :
    ∫ z in u..1, z * (1 - z ^ 2) ^ (a - 1) = (1 - u ^ 2) ^ a / (2 * a) := by
  let f : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (a - 1)
  have hf_all : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hf_u1 : IntervalIntegrable f volume u 1 :=
    hf_all.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨hu_lo, hu_hi⟩) Set.right_mem_uIcc)
  have hint : IntervalIntegrable (fun z ↦ z * (1 - z ^ 2) ^ (a - 1)) volume u 1 := by
    simpa [f] using hf_u1.continuousOn_mul (g := id) continuous_id.continuousOn
  let F : ℝ → ℝ := fun z ↦ -(1 - z ^ 2) ^ a / (2 * a)
  have hF_cont : ContinuousOn F (Set.Icc u 1) := (by fun_prop : Continuous F).continuousOn
  have hF_deriv : ∀ z ∈ Set.Ioo u 1, HasDerivAt F (z * (1 - z ^ 2) ^ (a - 1)) z := by
    intro z hz
    have hz1 : z < 1 := hz.2
    have hzm1 : -1 < z := lt_of_le_of_lt hu_lo hz.1
    have hpos : 0 < 1 - z ^ 2 := by nlinarith
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * z) z := by
      convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1
      simp
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ a)
        (a * (1 - z ^ 2) ^ (a - 1) * (-2 * z)) z := by
      convert hinner.rpow_const (Or.inl hpos.ne') using 1
      ring
    have hdiv : HasDerivAt F (-(a * (1 - z ^ 2) ^ (a - 1) * (-2 * z)) / (2 * a)) z :=
      hrpow.neg.div_const (2 * a)
    convert hdiv using 1
    field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu_hi hF_cont hF_deriv hint]
  simp only [F, one_pow, sub_self, Real.zero_rpow ha.ne', neg_zero, zero_div, zero_sub]
  ring

/-- Spherical cap measure identity: for `2 ≤ d`, `w ∈ S^{d-1}`, and `t ∈ (-1, 1)`,
`(uniformSphereMeasure E).real {v | t ≤ ⟪w, v⟫}` equals
`(B(1/2, (d-1)/2))⁻¹ * ∫ z in t..1, (1 - z^2)^((d-3)/2)`. -/
private lemma uniformSphereMeasure_cap_eq {d : ℕ} (hd : 2 ≤ d)
    (w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht_lo : -1 < t) (ht_hi : t < 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          t ≤ ⟪(w : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫} =
      (beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ *
        ∫ z in t..1, (1 - z ^ 2) ^ (((d : ℝ) - 1) / 2 - 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  let S : Set (sphere (0 : E) 1) := {v | t ≤ ⟪(w : E), (v : E)⟫}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_const.inner continuous_subtype_val).measurable
  let g : ℝ → ℝ := (Set.Ici t).indicator (fun _ ↦ 1)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ici
  have hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C := ⟨1, fun z ↦ by
    dsimp only [g]
    by_cases hz : z ∈ Set.Ici t <;> simp [hz]⟩
  have hind : (uniformSphereMeasure E).real S =
      ∫ u : sphere (0 : E) 1, g ⟪(w : E), (u : E)⟫ ∂uniformSphereMeasure E := by
    rw [← integral_indicator_one hS_meas]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : t ≤ ⟪(w : E), (u : E)⟫
    · simp [S, g, Set.mem_ofPred_eq, hu]
    · simp [S, g, Set.mem_ofPred_eq, hu]
  rw [hind, integral_comp_inner_uniformSphereMeasure hd w hg_meas hg_bdd]
  congr 1
  let f : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (a - 1)
  have hf_all : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hfg_all : IntervalIntegrable (fun z ↦ f z * g z) volume (-1) 1 := by
    refine hf_all.mono_fun ?_ (ae_of_all _ fun z ↦ ?_)
    · rw [Set.uIoc_of_le (by norm_num)]
      exact hf_all.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
    · dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hg1 : |g z| ≤ 1 := by
        by_cases hz : t ≤ z
        · simp [g, hz]
        · simp [g, hz]
      exact mul_le_of_le_one_right (abs_nonneg _) hg1
  have hfg1 : IntervalIntegrable (fun z ↦ f z * g z) volume (-1) t :=
    hfg_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le ht_lo.le ht_hi.le))
  have hfg2 : IntervalIntegrable (fun z ↦ f z * g z) volume t 1 :=
    hfg_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht_lo.le ht_hi.le)
      Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hfg1 hfg2]
  have hzero : (∫ z in (-1 : ℝ)..t, f z * g z) = 0 := by
    have hcongr : (∫ z in (-1 : ℝ)..t, f z * g z) = ∫ _z in (-1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ht_lo.le fun z hz ↦ ?_
      have hnot : z ∉ Set.Ici t := not_le.mpr hz.2
      simp [g, hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  have hone : (∫ z in t..1, f z * g z) = ∫ z in t..1, f z := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht_hi.le fun z hz ↦ ?_
    have hmem : z ∈ Set.Ici t := hz.1.le
    simp [g, hmem]
  rw [hzero, zero_add, hone]

/-- Existence of a `K`-point spherical code on `S^{d-1}` achieving the covering lower bound
for `2 ≤ d` and `2 ≤ K`. -/
theorem exists_rhoOneVsOne_ge_lowerBound {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) :
    ∃ W : OB d K,
      (Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ ((1 : ℝ) / (d - 1)) ≤
        rhoOneVsOne W := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let base : ℝ := Real.sqrt Real.pi / K *
    (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))
  have hbase_pos : 0 < base := by
    have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact mul_pos (div_pos h1 hK_pos) (div_pos h2 h3)
  let ρ₀ : ℝ := base ^ ((1 : ℝ) / (d - 1))
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos hbase_pos _
  have hρ₀_pow : ρ₀ ^ ((d : ℝ) - 1) = base := by
    dsimp only [ρ₀]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
  have hbase_lt_one : base < 1 := by
    have hgautschi := (gautschi_gamma_lt (a := (d : ℝ) / 2) (s := 1 / 2)
      (by positivity) ⟨by norm_num, by norm_num⟩).1
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have harg : (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 := by ring
    rw [h12, harg] at hgautschi
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hge1 : (1 : ℝ) ≤ ((d : ℝ) / 2) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hG_ratio_le : Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) ≤ 1 := by
      have hlt : 1 < Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2) :=
        lt_of_le_of_lt hge1 hgautschi
      have hinv := inv_lt_one_of_one_lt₀ hlt
      simpa [inv_div] using hinv.le
    have hsqrt_lt : Real.sqrt Real.pi / K < 1 := by
      have hpi4 : Real.sqrt Real.pi < 2 := by
        have h2sq : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        rw [h2sq]
        exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
      have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      calc
        Real.sqrt Real.pi / K < 2 / K := div_lt_div_of_pos_right hpi4 hK_pos
        _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
        _ = 1 := by norm_num
    calc
      base = Real.sqrt Real.pi / K *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := rfl
      _ ≤ Real.sqrt Real.pi / K * 1 :=
        mul_le_mul_of_nonneg_left hG_ratio_le (div_nonneg (Real.sqrt_nonneg _) hK_pos.le)
      _ < 1 := by simpa using hsqrt_lt
  have hρ₀_lt_one : ρ₀ < 1 := by
    by_contra hnot
    have hge : 1 ≤ ρ₀ := le_of_not_gt hnot
    have hpow_ge : 1 ≤ ρ₀ ^ ((d : ℝ) - 1) := Real.one_le_rpow hge hd1_pos.le
    linarith [hρ₀_pow]
  -- Existence of a maximal `> ρ₀`-separated finite subset on the sphere
  let IsSep : Finset (sphere (0 : E) 1) → Prop :=
    fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ₀ < dist x y
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have huniv_comp : IsCompact (Set.univ : Set (sphere (0 : E) 1)) := isCompact_univ
  obtain ⟨C, hC⟩ := huniv_comp.elim_finite_subcover
    (fun c : sphere (0 : E) 1 ↦ Metric.ball c (ρ₀ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos hρ₀_pos)⟩)
  have hcard_le : ∀ T : Finset (sphere (0 : E) 1), IsSep T → T.card ≤ C.card := by
    intro T hT
    have hex : ∀ x ∈ T, ∃ c ∈ C, x ∈ Metric.ball c (ρ₀ / 2) := fun x _ ↦ by
      have hx : x ∈ ⋃ c ∈ C, Metric.ball c (ρ₀ / 2) := hC (Set.mem_univ x)
      simpa only [Set.mem_iUnion, exists_prop] using hx
    choose f hfC hfball using hex
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ T then f x hx else x) ?_ ?_
    · intro x hx
      dsimp only
      split_ifs with h
      · exact hfC x h
      · exact absurd hx h
    · intro x hx y hy hxy
      dsimp only at hxy
      split_ifs at hxy with h1 h2
      · by_contra hne
        have hsep := hT x hx y hy hne
        have hdx : dist x (f x h1) < ρ₀ / 2 := Metric.mem_ball.1 (hfball x h1)
        have hdy : dist y (f y h2) < ρ₀ / 2 := Metric.mem_ball.1 (hfball y h2)
        rw [hxy] at hdx
        have htri : dist x y ≤ dist x (f y h2) + dist (f y h2) y := dist_triangle x (f y h2) y
        rw [dist_comm (f y h2) y] at htri
        linarith
      · exact absurd hy h2
      · exact absurd hx h1
      · exact absurd hx h1
  let N : Set ℕ := {n : ℕ | ∃ T : Finset (sphere (0 : E) 1), IsSep T ∧ T.card = n}
  have hN_ne : N.Nonempty := ⟨0, ∅, fun _ hx ↦ absurd hx (Finset.notMem_empty _), rfl⟩
  have hN_bdd : BddAbove N := ⟨C.card, by rintro n ⟨T, hT, rfl⟩; exact hcard_le T hT⟩
  obtain ⟨S, hS_sep, hS_card⟩ := Nat.sSup_mem hN_ne hN_bdd
  have hS_cover : ∀ v : sphere (0 : E) 1, ∃ w ∈ S, dist v w ≤ ρ₀ := by
    intro v
    by_contra hnot
    push Not at hnot
    have hv_notMem : v ∉ S := fun hv ↦ by
      have hself := hnot v hv
      simp only [dist_self] at hself
      linarith
    have hins_sep : IsSep (insert v S) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hxS <;>
        rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact absurd rfl hxy
      · exact hnot y hyS
      · rw [dist_comm]
        exact hnot x hxS
      · exact hS_sep x hxS y hyS hxy
    have hmem : S.card + 1 ∈ N :=
      ⟨insert v S, hins_sep, Finset.card_insert_of_notMem hv_notMem⟩
    have hle := le_csSup hN_bdd hmem
    omega
  -- Upper bound on spherical cap measure
  let t : ℝ := 1 - ρ₀ ^ 2 / 2
  have ht_lo : (1 : ℝ) / d < t := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1d : (1 : ℝ) / d ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hd2
    have hρ1 : ρ₀ ^ 2 < 1 := by nlinarith
    dsimp [t]
    linarith
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hd_pos) ht_lo
  have ht_m1 : -1 < t := by linarith
  have ht_hi : t < 1 := by
    have hsq : 0 < ρ₀ ^ 2 / 2 := by positivity
    dsimp [t]
    linarith
  have hcap_lt : ∀ w : sphere (0 : E) 1,
      (uniformSphereMeasure E).real {v : sphere (0 : E) 1 | dist v w ≤ ρ₀} < 1 / (K : ℝ) := by
    intro w
    have hset : {v : sphere (0 : E) 1 | dist v w ≤ ρ₀} =
        {v : sphere (0 : E) 1 | t ≤ ⟪(w : E), (v : E)⟫} := by
      ext v
      simp only [Set.mem_ofPred_eq, Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖(v : E) - (w : E)‖ ^ 2 = 2 - 2 * ⟪(w : E), (v : E)⟫ := by
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 w.2,
          real_inner_comm (v : E) (w : E)]
        ring
      constructor
      · intro h
        have h2 : ‖(v : E) - (w : E)‖ ^ 2 ≤ ρ₀ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
        dsimp [t]
        linarith
      · intro h
        have h2 : ‖(v : E) - (w : E)‖ ^ 2 ≤ ρ₀ ^ 2 := by
          dsimp [t] at h
          linarith
        exact (abs_le_of_sq_le_sq' h2 hρ₀_pos.le).2
    rw [hset, uniformSphereMeasure_cap_eq hd w ht_m1 ht_hi]
    let a : ℝ := ((d : ℝ) - 1) / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hint_le : (∫ z in t..1, (1 - z ^ 2) ^ (a - 1)) ≤
        t⁻¹ * ∫ z in t..1, z * (1 - z ^ 2) ^ (a - 1) := by
      have hf_all : IntervalIntegrable (fun z ↦ (1 - z ^ 2) ^ (a - 1)) volume (-1) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
          (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
      have hf_t1 : IntervalIntegrable (fun z ↦ (1 - z ^ 2) ^ (a - 1)) volume t 1 :=
        hf_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht_m1.le ht_hi.le)
          Set.right_mem_uIcc)
      have hzf_t1 : IntervalIntegrable (fun z ↦ z * (1 - z ^ 2) ^ (a - 1)) volume t 1 := by
        simpa using hf_t1.continuousOn_mul (g := id) continuous_id.continuousOn
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht_hi.le hf_t1 (hzf_t1.const_mul t⁻¹) fun z hz ↦ ?_
      have h1z : 1 ≤ t⁻¹ * z := by
        rw [inv_mul_eq_div, one_le_div ht_pos]
        exact hz.1
      have hpow_nn : 0 ≤ (1 - z ^ 2) ^ (a - 1) :=
        Real.rpow_nonneg (by nlinarith [hz.1, hz.2, ht_pos]) _
      calc
        (1 - z ^ 2) ^ (a - 1) = 1 * (1 - z ^ 2) ^ (a - 1) := (one_mul _).symm
        _ ≤ (t⁻¹ * z) * (1 - z ^ 2) ^ (a - 1) := mul_le_mul_of_nonneg_right h1z hpow_nn
        _ = t⁻¹ * (z * (1 - z ^ 2) ^ (a - 1)) := by ring
    have hint_val : ∫ z in t..1, z * (1 - z ^ 2) ^ (a - 1) = (1 - t ^ 2) ^ a / (2 * a) :=
      intervalIntegral_mul_one_sub_sq_rpow ha ht_m1.le ht_hi.le
    have h1t2_le : (1 - t ^ 2) ^ a ≤ ρ₀ ^ ((d : ℝ) - 1) := by
      have h1t2_eq : 1 - t ^ 2 = ρ₀ ^ 2 * (1 - ρ₀ ^ 2 / 4) := by
        dsimp [t]
        ring
      have h1t2_nonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht_pos, ht_hi]
      have h1t2_le_ρ : 1 - t ^ 2 ≤ ρ₀ ^ 2 := by
        rw [h1t2_eq]
        have hfac : 1 - ρ₀ ^ 2 / 4 ≤ 1 := by linarith [sq_nonneg ρ₀]
        exact mul_le_of_le_one_right (sq_nonneg ρ₀) hfac
      calc
        (1 - t ^ 2) ^ a ≤ (ρ₀ ^ 2) ^ a := Real.rpow_le_rpow h1t2_nonneg h1t2_le_ρ ha.le
        _ = ρ₀ ^ (2 * a) := by
          rw [← Real.rpow_natCast ρ₀ 2, ← Real.rpow_mul hρ₀_pos.le]
          norm_num
        _ = ρ₀ ^ ((d : ℝ) - 1) := by congr 1; dsimp [a]; ring
    have ht_inv_lt : t⁻¹ < d := by
      rw [inv_lt_comm₀ ht_pos hd_pos]
      simpa [one_div] using ht_lo
    have hbeta_pos : 0 < (beta (1 / 2) a)⁻¹ :=
      inv_pos.mpr (ProbabilityTheory.beta_pos (by norm_num) ha)
    have hpos_prod : 0 < (beta (1 / 2) a)⁻¹ * (2 * a)⁻¹ * (1 - t ^ 2) ^ a := by
      have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_pos, ht_hi]
      positivity
    calc
      (beta (1 / 2) a)⁻¹ * ∫ z in t..1, (1 - z ^ 2) ^ (a - 1)
          ≤ (beta (1 / 2) a)⁻¹ * (t⁻¹ * ((1 - t ^ 2) ^ a / (2 * a))) := by
        refine mul_le_mul_of_nonneg_left ?_ hbeta_pos.le
        simpa [hint_val] using hint_le
      _ = t⁻¹ * ((beta (1 / 2) a)⁻¹ * (2 * a)⁻¹ * (1 - t ^ 2) ^ a) := by ring
      _ < d * ((beta (1 / 2) a)⁻¹ * (2 * a)⁻¹ * (1 - t ^ 2) ^ a) :=
        mul_lt_mul_of_pos_right ht_inv_lt hpos_prod
      _ ≤ d * ((beta (1 / 2) a)⁻¹ * (2 * a)⁻¹ * ρ₀ ^ ((d : ℝ) - 1)) := by
        gcongr
      _ = 1 / (K : ℝ) := by
        have h2a : 2 * a = (d : ℝ) - 1 := by dsimp [a]; ring
        have hGd1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
          Real.Gamma_add_one (by positivity)
        have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have h2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have h3 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        change d * ((beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ * (2 * a)⁻¹ * ρ₀ ^ ((d : ℝ) - 1)) =
          1 / (K : ℝ)
        rw [beta_one_half_eq hd, h2a, hρ₀_pow]
        dsimp only [base]
        rw [hGd1]
        field_simp [hd_pos.ne', hK_pos.ne', hd1_pos.ne', h1.ne', h2.ne', h3.ne']
  -- Union bound gives `K ≤ S.card`
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀⟩ := (⟨stdUnitVec (by omega : 1 ≤ d)⟩ : Nonempty (sphere (0 : E) 1))
    obtain ⟨w₀, hw₀, _⟩ := hS_cover v₀
    exact ⟨w₀, hw₀⟩
  have hNontrivE : Nontrivial E := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : E ↦ x ⟨0, by omega⟩) h
    simp at h0
  have huniv_le : (1 : ℝ) ≤ ∑ w ∈ S,
      (uniformSphereMeasure E).real {v : sphere (0 : E) 1 | dist v w ≤ ρ₀} := by
    have huniv : (Set.univ : Set (sphere (0 : E) 1)) ⊆
        ⋃ w ∈ S, {v : sphere (0 : E) 1 | dist v w ≤ ρ₀} := fun v _ ↦ by
      obtain ⟨w, hw, hvw⟩ := hS_cover v
      exact Set.mem_biUnion hw hvw
    calc
      (1 : ℝ) = (uniformSphereMeasure E).real Set.univ := by simp
      _ ≤ (uniformSphereMeasure E).real (⋃ w ∈ S, {v : sphere (0 : E) 1 | dist v w ≤ ρ₀}) :=
        measureReal_mono huniv (measure_ne_top _ _)
      _ ≤ ∑ w ∈ S, (uniformSphereMeasure E).real {v : sphere (0 : E) 1 | dist v w ≤ ρ₀} :=
        measureReal_biUnion_finset_le S _
  have hK_lt_S : (K : ℝ) < S.card := by
    have hsum_lt : (∑ w ∈ S, (uniformSphereMeasure E).real
        {v : sphere (0 : E) 1 | dist v w ≤ ρ₀}) < ∑ _w ∈ S, (1 / (K : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hS_ne fun w _ ↦ hcap_lt w
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsum_lt
    have h1_lt : (1 : ℝ) < (S.card : ℝ) / K := lt_of_le_of_lt huniv_le hsum_lt
    exact (one_lt_div hK_pos).1 h1_lt
  have hK_le_S : K ≤ S.card := Nat.le_of_lt (Nat.cast_lt.1 hK_lt_S)
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hK_le_S
  let eK : Fin K ≃ S' := (Finset.equivFinOfCardEq hS'_card).symm
  let W : OB d K := fun k ↦ (eK k).1
  refine ⟨W, (le_rhoOneVsOne_iff hK W).2 fun k j hkj ↦ ?_⟩
  have hne : (eK k).1 ≠ (eK j).1 := fun heq ↦ hkj (eK.injective (Subtype.ext heq))
  have hsep := hS_sep (eK k).1 (hS'_sub (eK k).2) (eK j).1 (hS'_sub (eK j).2) hne
  simpa [W, ρ₀, base, Subtype.dist_eq, dist_eq_norm] using hsep.le

/-- Lower bound on the supremum of `rhoOneVsOne` over `OB d K` (`2 ≤ d`, `2 ≤ K`). -/
theorem onevsone_lowerbound {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) :
    (Real.sqrt Real.pi / K *
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ ((1 : ℝ) / (d - 1)) ≤
      sSup (Set.range (rhoOneVsOne (d := d) (K := K))) := by
  obtain ⟨W, hW⟩ := exists_rhoOneVsOne_ge_lowerBound hd hK
  have hbdd : BddAbove (Set.range (rhoOneVsOne (d := d) (K := K))) := by
    refine ⟨2, Set.forall_mem_range.2 fun W' ↦ ?_⟩
    let k0 : Fin K := ⟨0, by omega⟩
    let k1 : Fin K := ⟨1, by omega⟩
    have hk01 : k0 ≠ k1 := fun h ↦ by simp [k0, k1] at h
    have htri : ‖(W' k0 : EuclideanSpace ℝ (Fin d)) - (W' k1 : EuclideanSpace ℝ (Fin d))‖ ≤
        ‖(W' k0 : EuclideanSpace ℝ (Fin d))‖ + ‖(W' k1 : EuclideanSpace ℝ (Fin d))‖ :=
      norm_sub_le _ _
    rw [ob_norm_eq_one W' k0, ob_norm_eq_one W' k1] at htri
    exact (rhoOneVsOne_le hK W' hk01).trans (by linarith)
  exact hW.trans (le_csSup hbdd ⟨W, rfl⟩)

/-! ### 5. Moore (1974) Upper Bound on One-vs-One Margin -/

/-- Pointwise cap excess sum inequality for Moore's (1974) upper bound:
if `0 < r ≤ 1` and `2 * r ≤ ‖W k - W j‖` for all `k ≠ j`, then for every `x ∈ S^{d-1}`,
`∑ k : Fin K, max 0 (⟪W k, x⟫ - (1 - r ^ 2)) ≤ r ^ 2`. -/
private lemma moore_pointwise_sum_le {d K : ℕ} (W : OB d K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsep : ∀ k j : Fin K, k ≠ j → 2 * r ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) -
      (W j : EuclideanSpace ℝ (Fin d))‖)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∑ k : Fin K, max 0 (⟪(W k : EuclideanSpace ℝ (Fin d)),
      (x : EuclideanSpace ℝ (Fin d))⟫ - (1 - r ^ 2)) ≤ r ^ 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let t : ℝ := 1 - r ^ 2
  have ht_nonneg : 0 ≤ t := by dsimp [t]; nlinarith
  let S : Finset (Fin K) := Finset.univ.filter fun k ↦ t < ⟪(W k : E), (x : E)⟫
  have hsum_eq : (∑ k : Fin K, max 0 (⟪(W k : E), (x : E)⟫ - t)) =
      (∑ k ∈ S, ⟪(W k : E), (x : E)⟫) - (S.card : ℝ) * t := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin K ↦ t < ⟪(W k : E), (x : E)⟫)
      (fun k : Fin K ↦ max 0 (⟪(W k : E), (x : E)⟫ - t))).symm
    have hS_pos : ∑ k ∈ S, max 0 (⟪(W k : E), (x : E)⟫ - t) =
        ∑ k ∈ S, (⟪(W k : E), (x : E)⟫ - t) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact max_eq_right (sub_pos.mpr (Finset.mem_filter.1 hk).2).le
    have hS_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬ t < ⟪(W k : E), (x : E)⟫),
        max 0 (⟪(W k : E), (x : E)⟫ - t) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact max_eq_left (sub_nonpos.mpr (not_lt.1 (Finset.mem_filter.1 hk).2))
    rw [hsplit, hS_pos, hS_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  rcases Nat.eq_zero_or_pos S.card with hm0 | hm_pos
  · have hS_empty : S = ∅ := Finset.card_eq_zero.1 hm0
    simp [hS_empty, sq_nonneg r]
  let m : ℝ := (S.card : ℝ)
  let u : E := ∑ k ∈ S, (W k : E)
  let s_sum : ℝ := ∑ k ∈ S, ⟪(W k : E), (x : E)⟫
  have hs_nonneg : 0 ≤ s_sum := Finset.sum_nonneg fun k hk ↦ by
    have hlt : t < ⟪(W k : E), (x : E)⟫ := (Finset.mem_filter.1 hk).2
    linarith
  have hcs : s_sum ≤ ‖u‖ := by
    have hux : s_sum = ⟪u, (x : E)⟫ := by dsimp only [s_sum, u]; rw [sum_inner]
    rw [hux]
    simpa [mem_sphere_zero_iff_norm.1 x.2, mul_one] using real_inner_le_norm u (x : E)
  have hu_sq : ‖u‖ ^ 2 ≤ m * (1 + (m - 1) * (1 - 2 * r ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    rw [sum_inner]
    have hrow : ∀ k ∈ S, ⟪(W k : E), ∑ j ∈ S, (W j : E)⟫ ≤ 1 + (m - 1) * (1 - 2 * r ^ 2) := by
      intro k hk
      rw [inner_sum, ← Finset.add_sum_erase S (fun j ↦ ⟪(W k : E), (W j : E)⟫) hk,
        ob_inner_self_eq_one W k]
      have hoff : ∑ j ∈ S.erase k, ⟪(W k : E), (W j : E)⟫ ≤ (m - 1) * (1 - 2 * r ^ 2) := by
        have hterm : ∀ j ∈ S.erase k, ⟪(W k : E), (W j : E)⟫ ≤ 1 - 2 * r ^ 2 := by
          intro j hj
          have hkj : k ≠ j := (Finset.mem_erase.1 hj).1.symm
          have hsq : (2 * r) ^ 2 ≤ ‖(W k : E) - (W j : E)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hsep k j hkj) 2
          rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j] at hsq
          linarith
        calc
          ∑ j ∈ S.erase k, ⟪(W k : E), (W j : E)⟫ ≤ ∑ _j ∈ S.erase k, (1 - 2 * r ^ 2) :=
            Finset.sum_le_sum hterm
          _ = ((S.erase k).card : ℝ) * (1 - 2 * r ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = (m - 1) * (1 - 2 * r ^ 2) := by
            congr 1
            rw [Finset.card_erase_of_mem hk, Nat.cast_sub hm_pos]
            simp [m]
      linarith
    calc
      ∑ k ∈ S, ⟪(W k : E), ∑ j ∈ S, (W j : E)⟫ ≤ ∑ _k ∈ S, (1 + (m - 1) * (1 - 2 * r ^ 2)) :=
        Finset.sum_le_sum hrow
      _ = m * (1 + (m - 1) * (1 - 2 * r ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hpoly : m * (1 + (m - 1) * (1 - 2 * r ^ 2)) ≤ (m * t + r ^ 2) ^ 2 := by
    have hid : (m * t + r ^ 2) ^ 2 - m * (1 + (m - 1) * (1 - 2 * r ^ 2)) =
        ((m - 1) * r ^ 2) ^ 2 := by
      dsimp [t]; ring
    nlinarith [sq_nonneg ((m - 1) * r ^ 2)]
  have hsq_le : s_sum ^ 2 ≤ (m * t + r ^ 2) ^ 2 :=
    (pow_le_pow_left₀ hs_nonneg hcs 2).trans (hu_sq.trans hpoly)
  have hrhs_nonneg : 0 ≤ m * t + r ^ 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht_nonneg) (sq_nonneg r)
  have hs_le : s_sum ≤ m * t + r ^ 2 := (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg).2
  change s_sum - m * t ≤ r ^ 2
  linarith

/-- Moore's (1974) upper bound on the global one-vs-one margin of any `W : OB d K`
(`2 ≤ d`, `2 ≤ K`):
`rhoOneVsOne W ≤ 2 * (2 * √π / K * (Γ((d + 1) / 2) / Γ(d / 2))) ^ (1 / (d - 1))`. -/
theorem rhoOneVsOne_le_moore_upperBound {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsOne W ≤
      2 * (2 * Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))) ^ ((1 : ℝ) / (d - 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let base : ℝ := 2 * Real.sqrt Real.pi / K *
    (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))
  have hbase_pos : 0 < base := by
    have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact mul_pos (div_pos (mul_pos two_pos h1) hK_pos) (div_pos h2 h3)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hrhs : 2 * base ^ ((1 : ℝ) / ((2 : ℕ) - 1)) = 2 * Real.pi / K := by
      have hexp : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
      have hG32 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      have hG22 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
        rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
      rw [hexp, Real.rpow_one]
      dsimp only [base]
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hG32, hG22]
      calc
        2 * (2 * Real.sqrt Real.pi / K * ((1 / 2 : ℝ) * Real.sqrt Real.pi / 1)) =
            2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / K := by ring
        _ = 2 * Real.pi / K := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    rw [hrhs]
    exact (rhoOneVsOne_circle_le hK W).2
  let r : ℝ := rhoOneVsOne W / 2
  have hr_nonneg : 0 ≤ r := div_nonneg (rhoOneVsOne_nonneg hK W) (by norm_num)
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hrho0 : rhoOneVsOne W = 0 := by change 0 = rhoOneVsOne W / 2 at hr0; linarith
    rw [hrho0]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hbase_pos.le _)
  let E := EuclideanSpace ℝ (Fin d)
  have hr_le_one : r ≤ 1 := by
    let k0 : Fin K := ⟨0, by omega⟩
    let k1 : Fin K := ⟨1, by omega⟩
    have hk01 : k0 ≠ k1 := fun h ↦ by simp [k0, k1] at h
    have hle := rhoOneVsOne_le hK W hk01
    have htri : ‖(W k0 : E) - (W k1 : E)‖ ≤ ‖(W k0 : E)‖ + ‖(W k1 : E)‖ := norm_sub_le _ _
    rw [ob_norm_eq_one W k0, ob_norm_eq_one W k1] at htri
    dsimp [r]; linarith
  let t : ℝ := 1 - r ^ 2
  have ht_nonneg : 0 ≤ t := by dsimp [t]; nlinarith
  have ht_m1 : -1 < t := by linarith
  have ht_hi : t < 1 := by have hsq : 0 < r ^ 2 := sq_pos_of_pos hr_pos; dsimp [t]; linarith
  have hNontrivE : Nontrivial E := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : E ↦ x ⟨0, by omega⟩) h
    simp at h0
  let g : ℝ → ℝ := fun z ↦ max 0 (min z 1 - t)
  have hg_meas : Measurable g :=
    (continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)).measurable
  have hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C := ⟨1, fun z ↦ by
    dsimp only [g]
    have h1 : min z 1 - t ≤ 1 := by linarith [min_le_right z 1]
    have h2 : 0 ≤ max 0 (min z 1 - t) := le_max_left _ _
    rw [abs_of_nonneg h2]
    exact max_le (by norm_num) h1⟩
  have hint_sphere : ∑ k : Fin K,
      (∫ x : sphere (0 : E) 1, g ⟪(W k : E), (x : E)⟫ ∂uniformSphereMeasure E) ≤ r ^ 2 := by
    have hint_k : ∀ k : Fin K,
        Integrable (fun x : sphere (0 : E) 1 ↦ g ⟪(W k : E), (x : E)⟫)
          (uniformSphereMeasure E) := fun k ↦ by
      obtain ⟨C, hC⟩ := hg_bdd
      refine Integrable.of_bound ?_ C (ae_of_all _ fun x ↦ ?_)
      · have hinner : Measurable (fun x : sphere (0 : E) 1 ↦ ⟪(W k : E), (x : E)⟫) :=
          (continuous_const.inner continuous_subtype_val).measurable
        exact (hg_meas.comp hinner).aestronglyMeasurable
      · simpa [Real.norm_eq_abs] using hC _
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    calc
      (∫ x : sphere (0 : E) 1, ∑ k : Fin K, g ⟪(W k : E), (x : E)⟫ ∂uniformSphereMeasure E)
          ≤ ∫ _x : sphere (0 : E) 1, r ^ 2 ∂uniformSphereMeasure E := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x ↦
          Finset.sum_nonneg fun k _ ↦ le_max_left _ _) (integrable_const _)
          (ae_of_all _ fun x ↦ ?_)
        have hcongr : (∑ k : Fin K, g ⟪(W k : E), (x : E)⟫) =
            ∑ k : Fin K, max 0 (⟪(W k : E), (x : E)⟫ - t) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcs : ⟪(W k : E), (x : E)⟫ ≤ 1 := by
            simpa [ob_norm_eq_one W k, mem_sphere_zero_iff_norm.1 x.2, mul_one] using
              real_inner_le_norm (W k : E) (x : E)
          simp [g, min_eq_left hcs]
        change (∑ k : Fin K, g ⟪(W k : E), (x : E)⟫) ≤ r ^ 2
        rw [hcongr]
        exact moore_pointwise_sum_le W hr_nonneg hr_le_one
          (fun k j hkj ↦ by have h := rhoOneVsOne_le hK W hkj; dsimp [r]; linarith) x
      _ = r ^ 2 := by simp
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha1 : 1 ≤ a := by
    have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    dsimp [a]
    linarith
  have ha : 0 < a := by linarith
  have hterm_ge : ∀ k : Fin K,
      (beta (1 / 2) a)⁻¹ * (r ^ (d + 1 : ℕ) / ((d : ℝ) - 1)) ≤
        ∫ x : sphere (0 : E) 1, g ⟪(W k : E), (x : E)⟫ ∂uniformSphereMeasure E := by
    intro k
    rw [integral_comp_inner_uniformSphereMeasure hd (W k) hg_meas hg_bdd]
    change (beta (1 / 2) a)⁻¹ * (r ^ (d + 1 : ℕ) / ((d : ℝ) - 1)) ≤
      (beta (1 / 2) a)⁻¹ * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (a - 1) * g z
    have hbeta_pos : 0 < (beta (1 / 2) a)⁻¹ :=
      inv_pos.mpr (ProbabilityTheory.beta_pos (by norm_num) ha)
    refine mul_le_mul_of_nonneg_left ?_ hbeta_pos.le
    let f : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (a - 1) * g z
    have hf_cont : Continuous f := by
      have ha1_nn : 0 ≤ a - 1 := sub_nonneg.mpr ha1
      dsimp only [f]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-1) t) (hf_cont.intervalIntegrable t 1)]
    have hzero : (∫ z in (-1 : ℝ)..t, f z) = 0 := by
      have hcongr : (∫ z in (-1 : ℝ)..t, f z) = ∫ _z in (-1 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le ht_m1.le] at hz
        have hmin : min z 1 - t ≤ 0 := by linarith [min_le_left z 1, hz.2]
        simp [f, g, max_eq_left hmin]
      rw [hcongr, intervalIntegral.integral_zero]
    have ht1_eq : (∫ z in t..1, f z) = ∫ z in t..1, (z - t) * (1 - z ^ 2) ^ (a - 1) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le ht_hi.le] at hz
      dsimp only [f, g]
      rw [min_eq_left hz.2, max_eq_right (sub_nonneg.mpr hz.1), mul_comm]
    rw [hzero, zero_add, ht1_eq]
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    have hsub : (∫ z in t..1, (z - t) * (1 - z ^ 2) ^ (a - 1)) =
        r ^ 2 * ∫ s in (0 : ℝ)..1,
          (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) := by
      have hcomp := intervalIntegral.integral_comp_add_mul
        (fun z ↦ (z - t) * (1 - z ^ 2) ^ (a - 1)) hr2_ne t (a := (0 : ℝ)) (b := 1)
      have h0 : t + r ^ 2 * 0 = t := by ring
      have h1 : t + r ^ 2 * 1 = 1 := by simp only [t]; ring
      rw [h0, h1, smul_eq_mul] at hcomp
      have hcongr : (∫ s in (0 : ℝ)..1, (t + r ^ 2 * s - t) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1)) =
          ∫ s in (0 : ℝ)..1, (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring_nf
      rw [hcongr] at hcomp
      have hmul := congrArg (fun v : ℝ ↦ r ^ 2 * v) hcomp
      change r ^ 2 * _ = r ^ 2 * ((r ^ 2)⁻¹ * _) at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hr2_ne, one_mul] at hmul
      exact hmul.symm
    rw [hsub]
    have ha1_nn : 0 ≤ a - 1 := sub_nonneg.mpr ha1
    have hmono : (∫ s in (0 : ℝ)..1, (r ^ 2) ^ a * (s * (1 - s ^ 2) ^ (a - 1))) ≤
        ∫ s in (0 : ℝ)..1, (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) := by
      have hintL : IntervalIntegrable
          (fun s : ℝ ↦ (r ^ 2) ^ a * (s * (1 - s ^ 2) ^ (a - 1))) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (r ^ 2) ^ a * (s * (1 - s ^ 2) ^ (a - 1))).intervalIntegrable 0 1
      have hintR : IntervalIntegrable
          (fun s : ℝ ↦ (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1)) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1)).intervalIntegrable 0 1
      refine intervalIntegral.integral_mono_on zero_le_one hintL hintR fun s hs ↦ ?_
      have h1s2_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hbase_le : r ^ 2 * (1 - s ^ 2) ≤ 1 - (t + r ^ 2 * s) ^ 2 := by
        have hid : (1 - (t + r ^ 2 * s) ^ 2) - r ^ 2 * (1 - s ^ 2) =
            r ^ 2 * (1 - s) ^ 2 * (1 - r ^ 2) := by
          dsimp [t]; ring
        have hr1_sq : 0 ≤ 1 - r ^ 2 := by nlinarith
        have hdiff_nn : 0 ≤ (1 - (t + r ^ 2 * s) ^ 2) - r ^ 2 * (1 - s ^ 2) := by
          rw [hid]
          exact mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg (1 - s))) hr1_sq
        linarith
      have hrpow_le : (r ^ 2) ^ (a - 1) * (1 - s ^ 2) ^ (a - 1) ≤
          (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) := by
        rw [← Real.mul_rpow (sq_nonneg r) h1s2_nn]
        exact Real.rpow_le_rpow (mul_nonneg (sq_nonneg r) h1s2_nn) hbase_le ha1_nn
      calc
        (r ^ 2) ^ a * (s * (1 - s ^ 2) ^ (a - 1)) =
            (r ^ 2 * s) * ((r ^ 2) ^ (a - 1) * (1 - s ^ 2) ^ (a - 1)) := by
          have ha_split : a = 1 + (a - 1) := by ring
          nth_rw 1 [ha_split, Real.rpow_add (sq_pos_of_pos hr_pos), Real.rpow_one]
          ring
        _ ≤ (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (sq_nonneg r) hs.1)
    have hint_s : ∫ s in (0 : ℝ)..1, s * (1 - s ^ 2) ^ (a - 1) = 1 / (2 * a) := by
      simpa using intervalIntegral_mul_one_sub_sq_rpow ha (by norm_num) zero_le_one
    calc
      r ^ (d + 1 : ℕ) / ((d : ℝ) - 1) = r ^ 2 * ((r ^ 2) ^ a * (1 / (2 * a))) := by
        have hd_exp : ((d + 1 : ℕ) : ℝ) = 2 + 2 * a := by push_cast; dsimp [a]; ring
        have h2a_eq : 2 * a = (d : ℝ) - 1 := by dsimp [a]; ring
        rw [← Real.rpow_natCast r (d + 1), hd_exp, Real.rpow_add hr_pos, Real.rpow_two,
          Real.rpow_mul hr_pos.le 2 a, Real.rpow_two, h2a_eq]
        ring
      _ = r ^ 2 * ∫ s in (0 : ℝ)..1, (r ^ 2) ^ a * (s * (1 - s ^ 2) ^ (a - 1)) := by
        rw [intervalIntegral.integral_const_mul, hint_s]
      _ ≤ r ^ 2 * ∫ s in (0 : ℝ)..1, (r ^ 2 * s) * (1 - (t + r ^ 2 * s) ^ 2) ^ (a - 1) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg r)
  have hsum_ge : (K : ℝ) * ((beta (1 / 2) a)⁻¹ * (r ^ (d + 1 : ℕ) / ((d : ℝ) - 1))) ≤ r ^ 2 := by
    calc
      (K : ℝ) * ((beta (1 / 2) a)⁻¹ * (r ^ (d + 1 : ℕ) / ((d : ℝ) - 1))) =
          ∑ _k : Fin K, (beta (1 / 2) a)⁻¹ * (r ^ (d + 1 : ℕ) / ((d : ℝ) - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin K,
          ∫ x : sphere (0 : E) 1, g ⟪(W k : E), (x : E)⟫ ∂uniformSphereMeasure E :=
        Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ ≤ r ^ 2 := hint_sphere
  have hr_pow_le : r ^ ((d : ℝ) - 1) ≤ base := by
    have hsplit : r ^ (d + 1 : ℕ) = r ^ ((d : ℝ) - 1) * r ^ 2 := by
      have hd_exp : ((d + 1 : ℕ) : ℝ) = ((d : ℝ) - 1) + 2 := by push_cast; ring
      rw [← Real.rpow_natCast r (d + 1), hd_exp, Real.rpow_add hr_pos, Real.rpow_two]
    rw [hsplit] at hsum_ge
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have h1 : (K : ℝ) * (beta (1 / 2) a)⁻¹ * r ^ ((d : ℝ) - 1) / ((d : ℝ) - 1) ≤ 1 := by
      have h2 : ((K : ℝ) * (beta (1 / 2) a)⁻¹ * r ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) * r ^ 2 ≤
          1 * r ^ 2 := by
        have hrew : ((K : ℝ) * (beta (1 / 2) a)⁻¹ * r ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) * r ^ 2 =
            (K : ℝ) * ((beta (1 / 2) a)⁻¹ * (r ^ ((d : ℝ) - 1) * r ^ 2 / ((d : ℝ) - 1))) := by
          ring
        linarith
      exact le_of_mul_le_mul_right h2 hr2_pos
    have hbeta_pos : 0 < beta (1 / 2) a := ProbabilityTheory.beta_pos (by norm_num) ha
    have h2 : r ^ ((d : ℝ) - 1) ≤ ((d : ℝ) - 1) * beta (1 / 2) a / K := by
      have hmul := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hd1_pos.le (div_nonneg hbeta_pos.le hK_pos.le))
      have hcancel : ((d : ℝ) - 1) * (beta (1 / 2) a / K) *
          ((K : ℝ) * (beta (1 / 2) a)⁻¹ * r ^ ((d : ℝ) - 1) / ((d : ℝ) - 1)) =
          r ^ ((d : ℝ) - 1) := by
        field_simp [hd1_pos.ne', hbeta_pos.ne', hK_pos.ne']
      have hrhs_eq : ((d : ℝ) - 1) * (beta (1 / 2) a / K) * 1 =
          ((d : ℝ) - 1) * beta (1 / 2) a / K := by ring
      linarith
    have hconst : ((d : ℝ) - 1) * beta (1 / 2) a / K = base := by
      change ((d : ℝ) - 1) * beta (1 / 2) (((d : ℝ) - 1) / 2) / K = base
      rw [beta_one_half_eq hd]
      dsimp only [base]
      field_simp [hd1_pos.ne', hK_pos.ne']
    exact h2.trans_eq hconst
  have hr_le : r ≤ base ^ ((1 : ℝ) / (d - 1)) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_nonneg _) hr_pow_le
      (one_div_nonneg.mpr hd1_pos.le)
    rw [← Real.rpow_mul hr_nonneg, mul_one_div_cancel hd1_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hrho_eq : rhoOneVsOne W = 2 * r := by dsimp [r]; ring
  rw [hrho_eq]
  linarith

/-! ### 6. Theorem 3.9 (`thm:softmax-code-objective-bound`) & Simplified Gautschi Corollary -/

/-- The sample-complexity condition `√(2 π √e d) ≤ K` with `2 ≤ d` implies `2 ≤ K`. -/
private lemma two_le_of_sqrt_two_pi_mul_le {d K : ℕ} (hd : 2 ≤ d)
    (hK : Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) ≤ K) : 2 ≤ K := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hexp1 : (1 : ℝ) < Real.sqrt (Real.exp 1) := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    nth_rw 1 [show (1 : ℝ) = Real.sqrt (1 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hprod : (4 : ℝ) < 2 * Real.pi * Real.sqrt (Real.exp 1) * d := by
    have h1 : (4 : ℝ) ≤ 2 * Real.pi * 1 * d := by nlinarith
    have h2 : 2 * Real.pi * 1 * d < 2 * Real.pi * Real.sqrt (Real.exp 1) * d := by gcongr
    exact lt_of_le_of_lt h1 h2
  have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) := by
    have h4 : (2 ^ 2 : ℝ) < 2 * Real.pi * Real.sqrt (Real.exp 1) * d := by
      norm_num
      exact hprod
    nth_rw 1 [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h4
  exact Nat.le_of_lt (Nat.cast_lt.1 (lt_of_lt_of_le hsqrt hK))

/-- Boundedness above of `Set.range (rhoOneVsRest (d := d) (K := K))` when `2 ≤ K`. -/
private lemma bddAbove_range_rhoOneVsRest {d K : ℕ} (hK : 2 ≤ K) :
    BddAbove (Set.range (rhoOneVsRest (d := d) (K := K))) := by
  refine ⟨2, Set.forall_mem_range.2 fun W ↦ ?_⟩
  let k0 : Fin K := ⟨0, by omega⟩
  let k1 : Fin K := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := fun h ↦ by simp [k0, k1] at h
  have htri : ‖(W k0 : EuclideanSpace ℝ (Fin d)) - (W k1 : EuclideanSpace ℝ (Fin d))‖ ≤
      ‖(W k0 : EuclideanSpace ℝ (Fin d))‖ + ‖(W k1 : EuclideanSpace ℝ (Fin d))‖ :=
    norm_sub_le _ _
  rw [ob_norm_eq_one W k0, ob_norm_eq_one W k1] at htri
  exact (rhoOneVsRest_le_rhoOneVsOne hK W).trans ((rhoOneVsOne_le hK W hk01).trans (by linarith))

/-- For any `IsSoftmaxCode W`, `rhoOneVsRest W` equals `sSup (Set.range rhoOneVsRest)`. -/
private lemma rhoOneVsRest_eq_sSup_of_isSoftmaxCode {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K)
    {W : OB d K} (hW : IsSoftmaxCode W) :
    rhoOneVsRest W = sSup (Set.range (rhoOneVsRest (d := d) (K := K))) := by
  have : Nonempty (OB d K) := nonempty_ob hd
  exact le_antisymm
    (le_csSup (bddAbove_range_rhoOneVsRest hK) ⟨W, rfl⟩)
    (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 hW))

/-- Upper and lower bounds on the optimal one-vs-rest margin `max_{W ∈ OB(d, K)} rhoOneVsRest W`
for `2 ≤ d` and `√(2 π √e d) ≤ K`. -/
theorem softmax_code_objective_bound {d K : ℕ} (hd : 2 ≤ d)
    (hK : Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) ≤ K) :
    (1 / 2) * (Real.sqrt Real.pi / K *
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
      sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ∧
    sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ≤
      2 * (2 * Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))) ^ ((1 : ℝ) / (d - 1)) := by
  have hK_two : 2 ≤ K := two_le_of_sqrt_two_pi_mul_le hd hK
  let baseL : ℝ := Real.sqrt Real.pi / K *
    (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))
  have hbaseL_nonneg : 0 ≤ baseL := by positivity
  have hlower : (1 / 2) * baseL ^ ((2 : ℝ) / (d - 1)) ≤
      sSup (Set.range (rhoOneVsRest (d := d) (K := K))) := by
    obtain ⟨W₀, hW₀⟩ := exists_rhoOneVsOne_ge_lowerBound hd hK_two
    have hsq : (baseL ^ ((1 : ℝ) / (d - 1))) ^ 2 ≤ rhoOneVsOne W₀ ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hbaseL_nonneg _) hW₀ 2
    rw [← Real.rpow_natCast (baseL ^ ((1 : ℝ) / (d - 1))) 2,
      ← Real.rpow_mul hbaseL_nonneg] at hsq
    have hexp : (1 : ℝ) / (d - 1) * ((2 : ℕ) : ℝ) = (2 : ℝ) / (d - 1) := by push_cast; ring
    rw [hexp] at hsq
    have h1 := (rhoOneVsOne_sq_div_two_le_rhoOneVsRest_and_le hK_two W₀).2
    exact (by linarith : (1 / 2) * baseL ^ ((2 : ℝ) / (d - 1)) ≤ rhoOneVsRest W₀).trans
      (le_csSup (bddAbove_range_rhoOneVsRest hK_two) ⟨W₀, rfl⟩)
  have hupper : sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ≤
      2 * (2 * Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))) ^ ((1 : ℝ) / (d - 1)) := by
    have : Nonempty (OB d K) := nonempty_ob (by omega)
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 fun W ↦ ?_)
    exact (rhoOneVsOne_sq_div_two_le_rhoOneVsRest_and_le hK_two W).1.trans
      (rhoOneVsOne_le_moore_upperBound hd hK_two W)
  exact ⟨hlower, hupper⟩

/-- Upper and lower bounds on `rhoOneVsRest W` for any Softmax Code `W : OB d K`
when `2 ≤ d` and `√(2 π √e d) ≤ K`. -/
theorem softmax_code_objective_bound_of_isSoftmaxCode {d K : ℕ} (hd : 2 ≤ d)
    (hK : Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) ≤ K)
    {W : OB d K} (hW : IsSoftmaxCode W) :
    (1 / 2) * (Real.sqrt Real.pi / K *
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
      rhoOneVsRest W ∧
    rhoOneVsRest W ≤
      2 * (2 * Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))) ^ ((1 : ℝ) / (d - 1)) := by
  rw [rhoOneVsRest_eq_sSup_of_isSoftmaxCode (by omega) (two_le_of_sqrt_two_pi_mul_le hd hK) hW]
  exact softmax_code_objective_bound hd hK

/-- Gautschi-simplified upper and lower bounds on `max_{W ∈ OB(d, K)} rhoOneVsRest W`
for `2 ≤ d` and `√(2 π √e d) ≤ K`. -/
theorem softmax_code_objective_bound_simplified {d K : ℕ} (hd : 2 ≤ d)
    (hK : Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) ≤ K) :
    (1 / 2) * (Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
      sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ∧
    sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ≤
      2 * (2 * Real.sqrt (Real.pi * (((d : ℝ) + 1) / 2)) / K) ^ ((1 : ℝ) / (d - 1)) := by
  have hK_two : 2 ≤ K := two_le_of_sqrt_two_pi_mul_le hd hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨hmainL, hmainU⟩ := softmax_code_objective_bound hd hK
  have hlower : (1 / 2) *
      (Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
      sSup (Set.range (rhoOneVsRest (d := d) (K := K))) := by
    have hgautschi := gautschi_gamma_lt_right (a := (d : ℝ) / 2) (s := 1 / 2)
      (by positivity) ⟨by norm_num, by norm_num⟩
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have harg : (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 := by ring
    rw [h12, harg, ← Real.sqrt_eq_rpow] at hgautschi
    have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2) :=
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
    have hinv_le : (Real.sqrt ((d : ℝ) / 2 + 1))⁻¹ ≤
        Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
      have h := (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) hG_pos).2 hgautschi.le
      simpa [inv_div] using h
    have hbase_le : Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1)) ≤
        Real.sqrt Real.pi / K *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
      rw [show Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1)) =
        Real.sqrt Real.pi / K * (Real.sqrt ((d : ℝ) / 2 + 1))⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg (Real.sqrt_nonneg _) hK_pos.le)
    have hpow_le : (Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
        (Real.sqrt Real.pi / K *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) ^
          ((2 : ℝ) / (d - 1)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hmainL
  have hupper : sSup (Set.range (rhoOneVsRest (d := d) (K := K))) ≤
      2 * (2 * Real.sqrt (Real.pi * (((d : ℝ) + 1) / 2)) / K) ^ ((1 : ℝ) / (d - 1)) := by
    have hgautschi := gautschi_gamma_lt_right (a := ((d : ℝ) - 1) / 2) (s := 1 / 2)
      (by positivity) ⟨by norm_num, by norm_num⟩
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have harg1 : ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 := by ring
    have harg2 : ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 := by ring
    rw [h12, harg1, harg2, ← Real.sqrt_eq_rpow] at hgautschi
    have hbase_le : 2 * Real.sqrt Real.pi / K *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ≤
        2 * Real.sqrt (Real.pi * (((d : ℝ) + 1) / 2)) / K := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      have h1 := mul_le_mul_of_nonneg_left hgautschi.le
        (by positivity : 0 ≤ 2 * Real.sqrt Real.pi / K)
      linarith [show 2 * Real.sqrt Real.pi / K * Real.sqrt (((d : ℝ) + 1) / 2) =
        2 * (Real.sqrt Real.pi * Real.sqrt (((d : ℝ) + 1) / 2)) / K by ring]
    have hpow_le := Real.rpow_le_rpow (by positivity) hbase_le
      (by positivity : 0 ≤ (1 : ℝ) / (d - 1))
    exact hmainU.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 2))
  exact ⟨hlower, hupper⟩

/-- Gautschi-simplified upper and lower bounds on `rhoOneVsRest W` for any Softmax Code
`W : OB d K` when `2 ≤ d` and `√(2 π √e d) ≤ K`. -/
theorem softmax_code_objective_bound_simplified_of_isSoftmaxCode {d K : ℕ} (hd : 2 ≤ d)
    (hK : Real.sqrt (2 * Real.pi * Real.sqrt (Real.exp 1) * d) ≤ K)
    {W : OB d K} (hW : IsSoftmaxCode W) :
    (1 / 2) * (Real.sqrt Real.pi / (K * Real.sqrt ((d : ℝ) / 2 + 1))) ^ ((2 : ℝ) / (d - 1)) ≤
      rhoOneVsRest W ∧
    rhoOneVsRest W ≤
      2 * (2 * Real.sqrt (Real.pi * (((d : ℝ) + 1) / 2)) / K) ^ ((1 : ℝ) / (d - 1)) := by
  rw [rhoOneVsRest_eq_sSup_of_isSoftmaxCode (by omega) (two_le_of_sqrt_two_pi_mul_le hd hK) hW]
  exact softmax_code_objective_bound_simplified hd hK

end Papers.arxiv_2310_05351
