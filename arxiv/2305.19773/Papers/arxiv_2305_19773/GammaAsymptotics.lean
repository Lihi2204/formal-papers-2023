module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gamma-Ratio Asymptotics, Laurent Surrogate, and Group-Size Optimization

This module formalizes the analytic, algebraic, and combinatorial ingredients of the Pareto
frontier derivation in Matteo Nerini and Bruno Clerckx, *"Pareto Frontier for the
Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable Intelligent Surfaces"*
(`arXiv:2305.19773v2`, Section IV and Appendix D).

Specifically, we formalize:
1. The squared Gamma ratio `gammaRatioSq m = (Γ(m + 1 / 2) / Γ m)^2`, its base value `π / 4`,
   exact recurrence, identity in terms of the Wallis product `Real.Wallis.W`, and limit
   `gammaRatioSq m / m → 1`.
2. The three-term Laurent approximation `gammaRatioLaurentApprox m = m - 1 / 4 + 1 / (32 * m)`,
   tight uniform lower and upper bounds for all `1 ≤ m`, superadditivity, the `O(m⁻²)` error
   estimate, strict monotonicity of the relative error `relErrorGammaRatio`, and the sharp
   bound `relErrorGammaRatio m < 0.006`.
3. The exact algebraic expansion of the pairwise Laurent surrogate into `surrogateExpectedPower`,
   showing equivalence with maximizing the reciprocal sum `∑ g, 1 / n g`.
4. Exact maximization of `reciprocalSum n` over positive integer partitions of `N` into `G`
   groups, including full uniqueness up to permutation of group sizes.
5. Exact maximization of the unapproximated objective `exactComponentPower n` using strict
   convexity of `gammaRatioSq` and a two-element spread inequality, proving that the same
   group-size profile `(1, …, 1, N - G + 1)` maximizes both the Laurent surrogate and the exact
   expected received power.

## Main declarations

* `Papers.«arxiv-2305.19773».gammaRatioSq`, `gammaRatioSq_succ`, `gammaRatioSq_succ_eq_wallis`,
  `tendsto_gammaRatioSq_div_nat_one`
* `Papers.«arxiv-2305.19773».gammaRatioLaurentApprox`, `gammaRatioLaurentApprox_lt_gammaRatioSq`,
  `gammaRatioSq_lt_upper_24`, `gammaRatioSq_lt_laurent_add`, `gammaRatioSq_lt_self`,
  `gammaRatioSq_add_lt`, `gammaRatioSq_isBigO_laurent`
* `Papers.«arxiv-2305.19773».relErrorGammaRatio`, `relErrorGammaRatio_pos`,
  `relErrorGammaRatio_lt`
* `Papers.«arxiv-2305.19773».laurentPairApprox`, `surrogateExpectedPower`,
  `sum_laurentPairApprox_eq_surrogateExpectedPower`, `four_mul_sub_add_one_pos`
* `Papers.«arxiv-2305.19773».reciprocalSum`, `optimalGroupSizes`, `reciprocalSum_le_optimal`,
  `reciprocalSum_eq_optimal_iff`, `reciprocalSum_eq_optimal_iff_perm`
* `Papers.«arxiv-2305.19773».exactComponentPower`, `gammaRatioSq_strictConvex_nat`,
  `pair_power_lt_spread`, `exactComponentPower_le_optimal`,
  `exactComponentPower_eq_optimal_iff`, `exactComponentPower_eq_optimal_iff_perm`

## Source correspondence

* Equation `(8)` (`\eqref{eq:EPR1}`) and Equation `(9)` of Section IV (together with the relative
  error `δ` and `\label{fig:relative-error}` from `v1`, which are commented out in the `v2` `.tex`
  source) correspond to `gammaRatioSq`, `gammaRatioLaurentApprox`,
  `gammaRatioSq_isBigO_laurent`, `relErrorGammaRatio_pos`, and `relErrorGammaRatio_lt`.
* Equations `(10)`–`(15)` (`\eqref{eq:EPR2}`–`\eqref{eq:EPR3}`) correspond to `laurentPairApprox`,
  `surrogateExpectedPower`, `sum_laurentPairApprox_eq_surrogateExpectedPower`, and
  `four_mul_sub_add_one_pos`.
* Problem `(16)`–`(17)` (`\eqref{eq:p2-obj}`–`\eqref{eq:p2-c}`), Proposition 2 (Equations
  `(18)`–`(19)`, `\eqref{eq:opt-NG1}`–`\eqref{eq:opt-NGG}`), and Appendix D correspond to
  `optimalGroupSizes`, `reciprocalSum_le_optimal`, and `reciprocalSum_eq_optimal_iff`.
* Exact optimality of `(1, …, 1, N - G + 1)` for the unapproximated Equation `(8)`
  (`\eqref{eq:EPR1}`) is proved unconditionally in `exactComponentPower_le_optimal` and
  `exactComponentPower_eq_optimal_iff`.
-/

@[expose] public section

open Filter Topology
open scoped Nat Asymptotics BigOperators

namespace Papers.arxiv_2305_19773

/-! ### Section 1: Gamma ratio function and exact recurrence -/

/-- The squared Gamma ratio `(Γ(m + 1 / 2) / Γ(m))^2`, equal to `(E[‖h_{R,g}‖])^2` for a
standard complex Gaussian vector of dimension `m`. -/
noncomputable def gammaRatioSq (m : ℕ) : ℝ :=
  (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma m) ^ 2

/-- Unfolding lemma for `gammaRatioSq`. -/
theorem gammaRatioSq_def (m : ℕ) :
    gammaRatioSq m = (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma m) ^ 2 :=
  rfl

/-- At `m = 0`, `gammaRatioSq 0 = 0` by the convention `Real.Gamma 0 = 0`. -/
@[simp]
theorem gammaRatioSq_zero : gammaRatioSq 0 = 0 := by
  simp [gammaRatioSq]

/-- At `m = 1`, `(Γ(3 / 2) / Γ(1))^2 = π / 4`. -/
@[simp]
theorem gammaRatioSq_one : gammaRatioSq 1 = Real.pi / 4 := by
  have h1 : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
    have h := Real.Gamma_nat_add_half_eq_factorial 1
    norm_num [Nat.factorial] at h
    linarith
  rw [gammaRatioSq_def, Nat.cast_one, h1, Real.Gamma_one, div_one, div_pow,
    Real.sq_sqrt Real.pi_nonneg]
  norm_num

/-- For `1 ≤ m`, `gammaRatioSq m` is strictly positive. -/
theorem gammaRatioSq_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gammaRatioSq m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm_pos
  rw [gammaRatioSq_def]
  positivity

/-- For all `m`, `gammaRatioSq m` is nonnegative. -/
theorem gammaRatioSq_nonneg (m : ℕ) : 0 ≤ gammaRatioSq m := by
  rw [gammaRatioSq_def]
  positivity

/-- Exact recurrence `gammaRatioSq (m + 1) = ((2 * m + 1)^2 / (4 * m^2)) * gammaRatioSq m`
for `1 ≤ m`. -/
theorem gammaRatioSq_succ {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq (m + 1) = ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) * gammaRatioSq m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hhalf_ne : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
  rw [gammaRatioSq_def, gammaRatioSq_def, Nat.cast_add, Nat.cast_one]
  have hnum : Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
      ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    rw [show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one hhalf_ne
  have hden : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma m := Real.Gamma_add_one hm_ne
  rw [hnum, hden]
  have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hm)).ne'
  field_simp
  ring

/-- Expression of `gammaRatioSq (n + 1)` in terms of the Wallis product `Real.Wallis.W n`. -/
theorem gammaRatioSq_succ_eq_wallis (n : ℕ) :
    gammaRatioSq (n + 1) = (2 * (n : ℝ) + 1) * (Real.pi / 4) / Real.Wallis.W n := by
  have hhalf_ne : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hnum : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
      ((n : ℝ) + 1 / 2) * ((2 * n)! * Real.sqrt Real.pi / (4 ^ n * n !)) := by
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hhalf_ne, Real.Gamma_nat_add_half_eq_factorial n]
  have hden : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial n
  have hfour : (4 : ℝ) ^ (2 * n) = 2 ^ (4 * n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  have hsq : ((4 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (4 * n) := by
    rw [← pow_mul, mul_comm n 2]
    exact hfour
  rw [gammaRatioSq_def, hnum, hden, Real.Wallis.W_eq_factorial_ratio n, div_pow, mul_pow,
    div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg, hsq]
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2fac_ne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hW_pos : 0 < (2 : ℝ) ^ (4 * n) * (n ! : ℝ) ^ 4 := by positivity
  have h2n1_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Asymptotic limit `gammaRatioSq m / m → 1` as `m → ∞`, deduced from the Wallis product. -/
theorem tendsto_gammaRatioSq_div_nat_one :
    Tendsto (fun m : ℕ ↦ gammaRatioSq m / m) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hrew : (fun n : ℕ ↦ gammaRatioSq (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * (Real.pi / 4) / Real.Wallis.W n := by
    funext n
    rw [gammaRatioSq_succ_eq_wallis n, Nat.cast_add, Nat.cast_one]
    ring
  rw [hrew]
  have hlin : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    have hcon : (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) =ᶠ[atTop]
        fun n : ℕ ↦ (2 + 1 / (n : ℝ)) / (1 + 1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      field_simp
    refine Tendsto.congr' hcon.symm ?_
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add hinv
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hdiv : Tendsto (fun n : ℕ ↦ (2 + 1 / (n : ℝ)) / (1 + 1 / (n : ℝ))) atTop (𝓝 2) := by
      convert hnum.div hden (by norm_num)
      norm_num
    exact hdiv
  have hnum_lim : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * (Real.pi / 4))
      atTop (𝓝 (2 * (Real.pi / 4))) :=
    hlin.mul tendsto_const_nhds
  have hdiv_lim : Tendsto
      (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * (Real.pi / 4) / Real.Wallis.W n)
      atTop (𝓝 (2 * (Real.pi / 4) / (Real.pi / 2))) :=
    hnum_lim.div Real.Wallis.tendsto_W_nhds_pi_div_two (ne_of_gt Real.pi_div_two_pos)
  have heq : 2 * (Real.pi / 4) / (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  rwa [heq] at hdiv_lim

/-! ### Section 2: Laurent approximation, relative error, and sharp bounds -/

/-- Three-term Laurent approximation `m - 1 / 4 + 1 / (32 * m)` for `gammaRatioSq m`. -/
noncomputable def gammaRatioLaurentApprox (m : ℕ) : ℝ :=
  (m : ℝ) - 1 / 4 + 1 / (32 * m)

/-- Unfolding lemma for `gammaRatioLaurentApprox`. -/
theorem gammaRatioLaurentApprox_def (m : ℕ) :
    gammaRatioLaurentApprox m = (m : ℝ) - 1 / 4 + 1 / (32 * m) :=
  rfl

/-- Relative error `(gammaRatioSq m - gammaRatioLaurentApprox m) / gammaRatioSq m`. -/
noncomputable def relErrorGammaRatio (m : ℕ) : ℝ :=
  (gammaRatioSq m - gammaRatioLaurentApprox m) / gammaRatioSq m

/-- Unfolding lemma for `relErrorGammaRatio`. -/
theorem relErrorGammaRatio_def (m : ℕ) :
    relErrorGammaRatio m = (gammaRatioSq m - gammaRatioLaurentApprox m) / gammaRatioSq m :=
  rfl

/-- For `1 ≤ m`, `gammaRatioLaurentApprox m` is strictly positive. -/
theorem gammaRatioLaurentApprox_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gammaRatioLaurentApprox m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [gammaRatioLaurentApprox_def]
  have hinv : 0 < 1 / (32 * (m : ℝ)) := by positivity
  linarith

private lemma tendsto_one_sub_inv_add_inv_sq (c : ℝ) :
    Tendsto (fun m : ℕ ↦ 1 - 1 / (4 * (m : ℝ)) + c / (m : ℝ) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ 1 / (4 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun m : ℕ ↦ c / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds.sub h1).add h2

private lemma tendsto_ratio_one_of_tendsto_div_nat {Q : ℕ → ℝ}
    (hQ_lim : Tendsto (fun m : ℕ ↦ Q m / m) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ gammaRatioSq m / Q m) atTop (𝓝 1) := by
  have hcon : (fun m : ℕ ↦ gammaRatioSq m / Q m) =ᶠ[atTop]
      fun m : ℕ ↦ (gammaRatioSq m / m) / (Q m / m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    field_simp
  have hdiv : Tendsto (fun m : ℕ ↦ (gammaRatioSq m / m) / (Q m / m)) atTop (𝓝 1) := by
    convert tendsto_gammaRatioSq_div_nat_one.div hQ_lim one_ne_zero
    norm_num
  exact Tendsto.congr' hcon.symm hdiv

private lemma ratio_strictAnti_step {Q : ℕ → ℝ}
    (hQ_pos : ∀ m : ℕ, 1 ≤ m → 0 < Q m)
    (hstep : ∀ m : ℕ, 1 ≤ m → (2 * (m : ℝ) + 1) ^ 2 * Q m < 4 * (m : ℝ) ^ 2 * Q (m + 1))
    {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq (m + 1) / Q (m + 1) < gammaRatioSq m / Q m := by
  have hQm : 0 < Q m := hQ_pos m hm
  have hQm1 : 0 < Q (m + 1) := hQ_pos (m + 1) (Nat.le_add_left 1 m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_pos : 0 < gammaRatioSq m := gammaRatioSq_pos hm
  rw [gammaRatioSq_succ hm, div_lt_div_iff₀ hQm1 hQm]
  have hmul : ((2 * (m : ℝ) + 1) ^ 2 * Q m) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) <
      (4 * (m : ℝ) ^ 2 * Q (m + 1)) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_right (hstep m hm) (by positivity)
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  calc
    (2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2) * gammaRatioSq m * Q m
      = ((2 * (m : ℝ) + 1) ^ 2 * Q m) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) := by ring
    _ < (4 * (m : ℝ) ^ 2 * Q (m + 1)) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) := hmul
    _ = gammaRatioSq m * Q (m + 1) := by field_simp

private lemma ratio_strictMono_step {Q : ℕ → ℝ}
    (hQ_pos : ∀ m : ℕ, 1 ≤ m → 0 < Q m)
    (hstep : ∀ m : ℕ, 1 ≤ m → 4 * (m : ℝ) ^ 2 * Q (m + 1) < (2 * (m : ℝ) + 1) ^ 2 * Q m)
    {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq m / Q m < gammaRatioSq (m + 1) / Q (m + 1) := by
  have hQm : 0 < Q m := hQ_pos m hm
  have hQm1 : 0 < Q (m + 1) := hQ_pos (m + 1) (Nat.le_add_left 1 m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_pos : 0 < gammaRatioSq m := gammaRatioSq_pos hm
  rw [gammaRatioSq_succ hm, div_lt_div_iff₀ hQm hQm1]
  have hmul : (4 * (m : ℝ) ^ 2 * Q (m + 1)) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) <
      ((2 * (m : ℝ) + 1) ^ 2 * Q m) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_right (hstep m hm) (by positivity)
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  calc
    gammaRatioSq m * Q (m + 1)
      = (4 * (m : ℝ) ^ 2 * Q (m + 1)) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) := by field_simp
    _ < ((2 * (m : ℝ) + 1) ^ 2 * Q m) * (gammaRatioSq m / (4 * (m : ℝ) ^ 2)) := hmul
    _ = (2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2) * gammaRatioSq m * Q m := by ring

private lemma lt_gammaRatioSq_of_strictAnti {Q : ℕ → ℝ}
    (hQ_pos : ∀ m : ℕ, 1 ≤ m → 0 < Q m)
    (hQ_lim : Tendsto (fun m : ℕ ↦ Q m / m) atTop (𝓝 1))
    (hstep : ∀ m : ℕ, 1 ≤ m → (2 * (m : ℝ) + 1) ^ 2 * Q m < 4 * (m : ℝ) ^ 2 * Q (m + 1))
    {m : ℕ} (hm : 1 ≤ m) : Q m < gammaRatioSq m := by
  let F : ℕ → ℝ := fun k ↦ gammaRatioSq k / Q k
  have hF_step : ∀ k : ℕ, 1 ≤ k → F (k + 1) < F k :=
    fun k hk ↦ ratio_strictAnti_step hQ_pos hstep hk
  have hF_le : ∀ k : ℕ, m + 1 ≤ k → F k ≤ F (m + 1) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : 1 ≤ m + 1 + d := by omega
      exact (hF_step (m + 1 + d) h1).le.trans (ih (by omega))
  have h1_le : 1 ≤ F (m + 1) :=
    le_of_tendsto (tendsto_ratio_one_of_tendsto_div_nat hQ_lim)
      (eventually_atTop.mpr ⟨m + 1, hF_le⟩)
  have h1_lt : 1 < F m := lt_of_le_of_lt h1_le (hF_step m hm)
  exact (one_lt_div (hQ_pos m hm)).mp h1_lt

private lemma gammaRatioSq_lt_of_strictMono {Q : ℕ → ℝ}
    (hQ_pos : ∀ m : ℕ, 1 ≤ m → 0 < Q m)
    (hQ_lim : Tendsto (fun m : ℕ ↦ Q m / m) atTop (𝓝 1))
    (hstep : ∀ m : ℕ, 1 ≤ m → 4 * (m : ℝ) ^ 2 * Q (m + 1) < (2 * (m : ℝ) + 1) ^ 2 * Q m)
    {m : ℕ} (hm : 1 ≤ m) : gammaRatioSq m < Q m := by
  let F : ℕ → ℝ := fun k ↦ gammaRatioSq k / Q k
  have hF_step : ∀ k : ℕ, 1 ≤ k → F k < F (k + 1) :=
    fun k hk ↦ ratio_strictMono_step hQ_pos hstep hk
  have hF_le : ∀ k : ℕ, m + 1 ≤ k → F (m + 1) ≤ F k := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : 1 ≤ m + 1 + d := by omega
      exact (ih (by omega)).trans (hF_step (m + 1 + d) h1).le
  have h_le1 : F (m + 1) ≤ 1 :=
    ge_of_tendsto (tendsto_ratio_one_of_tendsto_div_nat hQ_lim)
      (eventually_atTop.mpr ⟨m + 1, hF_le⟩)
  have h_lt1 : F m < 1 := lt_of_lt_of_le (hF_step m hm) h_le1
  exact (div_lt_one (hQ_pos m hm)).mp h_lt1

private lemma laurent_step_ineq {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ) + 1) ^ 2 * gammaRatioLaurentApprox m <
      4 * (m : ℝ) ^ 2 * gammaRatioLaurentApprox (m + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hid : 4 * (m : ℝ) ^ 2 * gammaRatioLaurentApprox (m + 1) -
      (2 * (m : ℝ) + 1) ^ 2 * gammaRatioLaurentApprox m =
      (3 * (m : ℝ) - 1) / (32 * (m : ℝ) * ((m : ℝ) + 1)) := by
    rw [gammaRatioLaurentApprox_def, gammaRatioLaurentApprox_def, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hpos : 0 < (3 * (m : ℝ) - 1) / (32 * (m : ℝ) * ((m : ℝ) + 1)) := by
    refine div_pos (by linarith) (by positivity)
  linarith

private lemma laurent_div_nat_tendsto :
    Tendsto (fun m : ℕ ↦ gammaRatioLaurentApprox m / m) atTop (𝓝 1) := by
  have hcon : (fun m : ℕ ↦ gammaRatioLaurentApprox m / m) =ᶠ[atTop]
      fun m : ℕ ↦ 1 - 1 / (4 * (m : ℝ)) + (1 / 32 : ℝ) / (m : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    rw [gammaRatioLaurentApprox_def]
    field_simp
  exact Tendsto.congr' hcon.symm (tendsto_one_sub_inv_add_inv_sq (1 / 32))

/-- Strict lower bound `gammaRatioLaurentApprox m < gammaRatioSq m` for all `1 ≤ m`. -/
theorem gammaRatioLaurentApprox_lt_gammaRatioSq {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioLaurentApprox m < gammaRatioSq m :=
  lt_gammaRatioSq_of_strictAnti (fun _ hk ↦ gammaRatioLaurentApprox_pos hk)
    laurent_div_nat_tendsto (fun _ hk ↦ laurent_step_ineq hk) hm

/-- Sharp rational upper bound `gammaRatioSq m < m - 1 / 4 + 1 / (24 * m)` for all `1 ≤ m`. -/
theorem gammaRatioSq_lt_upper_24 {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq m < (m : ℝ) - 1 / 4 + 1 / (24 * m) := by
  let Q : ℕ → ℝ := fun k ↦ (k : ℝ) - 1 / 4 + 1 / (24 * k)
  have hQ_pos : ∀ k : ℕ, 1 ≤ k → 0 < Q k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hinv : 0 < 1 / (24 * (k : ℝ)) := by positivity
    dsimp [Q]
    linarith
  have hQ_lim : Tendsto (fun k : ℕ ↦ Q k / k) atTop (𝓝 1) := by
    have hcon : (fun k : ℕ ↦ Q k / k) =ᶠ[atTop]
        fun k : ℕ ↦ 1 - 1 / (4 * (k : ℝ)) + (1 / 24 : ℝ) / (k : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
      dsimp [Q]
      field_simp
    exact Tendsto.congr' hcon.symm (tendsto_one_sub_inv_add_inv_sq (1 / 24))
  have hstep : ∀ k : ℕ, 1 ≤ k → 4 * (k : ℝ) ^ 2 * Q (k + 1) < (2 * (k : ℝ) + 1) ^ 2 * Q k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hid : (2 * (k : ℝ) + 1) ^ 2 * Q k - 4 * (k : ℝ) ^ 2 * Q (k + 1) =
        (2 * (k : ℝ) ^ 2 - (k : ℝ) + 1) / (24 * (k : ℝ) * ((k : ℝ) + 1)) := by
      dsimp [Q]
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hquad : 0 < 2 * (k : ℝ) ^ 2 - (k : ℝ) + 1 := by nlinarith
    have hpos : 0 < (2 * (k : ℝ) ^ 2 - (k : ℝ) + 1) / (24 * (k : ℝ) * ((k : ℝ) + 1)) :=
      div_pos hquad (by positivity)
    linarith
  exact gammaRatioSq_lt_of_strictMono hQ_pos hQ_lim hstep hm

/-- Sharp quadratic-tail upper bound
`gammaRatioSq m < gammaRatioLaurentApprox m + 1 / (64 * m^2)` for all `1 ≤ m`. -/
theorem gammaRatioSq_lt_laurent_add {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq m < gammaRatioLaurentApprox m + 1 / (64 * (m : ℝ) ^ 2) := by
  let Q : ℕ → ℝ := fun k ↦ gammaRatioLaurentApprox k + 1 / (64 * (k : ℝ) ^ 2)
  have hQ_pos : ∀ k : ℕ, 1 ≤ k → 0 < Q k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact add_pos (gammaRatioLaurentApprox_pos hk) (by positivity)
  have hQ_lim : Tendsto (fun k : ℕ ↦ Q k / k) atTop (𝓝 1) := by
    have hcon : (fun k : ℕ ↦ Q k / k) =ᶠ[atTop]
        fun k : ℕ ↦ gammaRatioLaurentApprox k / k + 1 / (64 * (k : ℝ) ^ 3) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
      dsimp [Q]
      field_simp
    refine Tendsto.congr' hcon.symm ?_
    have h3 : Tendsto (fun k : ℕ ↦ 1 / (64 * (k : ℝ) ^ 3)) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ 64 * (k : ℝ) ^ 3) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hp
    simpa using laurent_div_nat_tendsto.add h3
  have hstep : ∀ k : ℕ, 1 ≤ k → 4 * (k : ℝ) ^ 2 * Q (k + 1) < (2 * (k : ℝ) + 1) ^ 2 * Q k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hid : (2 * (k : ℝ) + 1) ^ 2 * Q k - 4 * (k : ℝ) ^ 2 * Q (k + 1) =
        (6 * (k : ℝ) ^ 3 + 9 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1) /
          (64 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      dsimp [Q]
      rw [gammaRatioLaurentApprox_def, gammaRatioLaurentApprox_def, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hpos : 0 < (6 * (k : ℝ) ^ 3 + 9 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1) /
        (64 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by positivity
    linarith
  exact gammaRatioSq_lt_of_strictMono hQ_pos hQ_lim hstep hm

/-- Sublinear bound `gammaRatioSq m < m` for all `1 ≤ m`. -/
theorem gammaRatioSq_lt_self {m : ℕ} (hm : 1 ≤ m) : gammaRatioSq m < (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hup := gammaRatioSq_lt_upper_24 hm
  have hinv : 1 / (24 * (m : ℝ)) ≤ 1 / 24 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  linarith

/-- Strict superadditivity `gammaRatioSq x + gammaRatioSq y < gammaRatioSq (x + y)` for
`1 ≤ x` and `1 ≤ y`. -/
theorem gammaRatioSq_add_lt {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    gammaRatioSq x + gammaRatioSq y < gammaRatioSq (x + y) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hux := gammaRatioSq_lt_upper_24 hx
  have huy := gammaRatioSq_lt_upper_24 hy
  have hxy1 : 1 ≤ x + y := by omega
  have hlow := gammaRatioLaurentApprox_lt_gammaRatioSq hxy1
  rw [gammaRatioLaurentApprox_def, Nat.cast_add] at hlow
  have hix : 1 / (24 * (x : ℝ)) ≤ 1 / 24 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hiy : 1 / (24 * (y : ℝ)) ≤ 1 / 24 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hinv_pos : 0 < 1 / (32 * ((x : ℝ) + (y : ℝ))) := by positivity
  linarith

/-- Big-O asymptotic error of the three-term Laurent expansion:
`gammaRatioSq m - gammaRatioLaurentApprox m = O(m⁻²)` as `m → ∞`. -/
theorem gammaRatioSq_isBigO_laurent :
    (fun m : ℕ ↦ gammaRatioSq m - gammaRatioLaurentApprox m) =O[atTop]
      fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (1 / 64) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hlow := gammaRatioLaurentApprox_lt_gammaRatioSq hm
  have hup := gammaRatioSq_lt_laurent_add hm
  have hdiff_pos : 0 < gammaRatioSq m - gammaRatioLaurentApprox m := sub_pos.mpr hlow
  have hdiff_lt : gammaRatioSq m - gammaRatioLaurentApprox m < (1 / 64) * ((m : ℝ) ^ 2)⁻¹ := by
    have h1 : 1 / (64 * (m : ℝ) ^ 2) = (1 / 64) * ((m : ℝ) ^ 2)⁻¹ := by ring
    linarith
  rw [Real.norm_of_nonneg hdiff_pos.le, Real.norm_of_nonneg (by positivity)]
  exact hdiff_lt.le

/-- Positivity of the relative error `relErrorGammaRatio m` for all `1 ≤ m`. -/
theorem relErrorGammaRatio_pos {m : ℕ} (hm : 1 ≤ m) : 0 < relErrorGammaRatio m := by
  rw [relErrorGammaRatio_def]
  exact div_pos (sub_pos.mpr (gammaRatioLaurentApprox_lt_gammaRatioSq hm)) (gammaRatioSq_pos hm)

/-- Strict decrease of the relative error `relErrorGammaRatio (m + 1) < relErrorGammaRatio m`
for all `1 ≤ m`. -/
theorem relErrorGammaRatio_strictAnti {m : ℕ} (hm : 1 ≤ m) :
    relErrorGammaRatio (m + 1) < relErrorGammaRatio m := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hR : 0 < gammaRatioSq m := gammaRatioSq_pos hm
  have hR1 : 0 < gammaRatioSq (m + 1) := gammaRatioSq_pos hm1
  have hQ : 0 < gammaRatioLaurentApprox m := gammaRatioLaurentApprox_pos hm
  have hQ1 : 0 < gammaRatioLaurentApprox (m + 1) := gammaRatioLaurentApprox_pos hm1
  have hrew : ∀ k : ℕ, 1 ≤ k →
      relErrorGammaRatio k = 1 - (gammaRatioSq k / gammaRatioLaurentApprox k)⁻¹ := by
    intro k hk
    have hRk : gammaRatioSq k ≠ 0 := (gammaRatioSq_pos hk).ne'
    have hQk : gammaRatioLaurentApprox k ≠ 0 := (gammaRatioLaurentApprox_pos hk).ne'
    rw [relErrorGammaRatio_def]
    field_simp
  rw [hrew (m + 1) hm1, hrew m hm]
  have hanti : gammaRatioSq (m + 1) / gammaRatioLaurentApprox (m + 1) <
      gammaRatioSq m / gammaRatioLaurentApprox m :=
    ratio_strictAnti_step (fun _ hk ↦ gammaRatioLaurentApprox_pos hk)
      (fun _ hk ↦ laurent_step_ineq hk) hm
  have hpos_ratio : 0 < gammaRatioSq (m + 1) / gammaRatioLaurentApprox (m + 1) := div_pos hR1 hQ1
  have hinv : (gammaRatioSq m / gammaRatioLaurentApprox m)⁻¹ <
      (gammaRatioSq (m + 1) / gammaRatioLaurentApprox (m + 1))⁻¹ :=
    inv_strictAnti₀ hpos_ratio hanti
  linarith

/-- At `m = 1`, the relative error is strictly less than `0.006`. -/
theorem relErrorGammaRatio_one_lt : relErrorGammaRatio 1 < 0.006 := by
  rw [relErrorGammaRatio_def, gammaRatioSq_one, gammaRatioLaurentApprox_def, Nat.cast_one]
  norm_num only
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Uniform relative-error bound `relErrorGammaRatio m < 0.006` for all `1 ≤ m`. -/
theorem relErrorGammaRatio_lt {m : ℕ} (hm : 1 ≤ m) : relErrorGammaRatio m < 0.006 := by
  have hle : relErrorGammaRatio m ≤ relErrorGammaRatio 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : 1 ≤ 1 + d := by omega
      exact (relErrorGammaRatio_strictAnti h1).le.trans (ih (by omega))
  exact lt_of_le_of_lt hle relErrorGammaRatio_one_lt

/-! ### Section 3: Algebraic surrogate derivation -/

/-- Pairwise Laurent surrogate after dropping the `O((x y)⁻¹)` cross term `1 / (1024 * x * y)`. -/
noncomputable def laurentPairApprox (x y : ℝ) : ℝ :=
  (x - 1 / 4 + 1 / (32 * x)) * (y - 1 / 4 + 1 / (32 * y)) - 1 / (1024 * x * y)

/-- Unfolding lemma for `laurentPairApprox`. -/
theorem laurentPairApprox_def (x y : ℝ) :
    laurentPairApprox x y =
      (x - 1 / 4 + 1 / (32 * x)) * (y - 1 / 4 + 1 / (32 * y)) - 1 / (1024 * x * y) :=
  rfl

/-- Surrogate expected received power in terms of `N`, `G`, and `∑ g, 1 / (n g : ℝ)`. -/
noncomputable def surrogateExpectedPower (N G : ℕ) (n : Fin G → ℕ) : ℝ :=
  (N : ℝ) ^ 2 + ((G : ℝ) - 1) / 16 * (G - 8 * N) - (G : ℝ) / 16 +
    (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (n g : ℝ)

/-- Unfolding lemma for `surrogateExpectedPower`. -/
theorem surrogateExpectedPower_def (N G : ℕ) (n : Fin G → ℕ) :
    surrogateExpectedPower N G n =
      (N : ℝ) ^ 2 + ((G : ℝ) - 1) / 16 * (G - 8 * N) - (G : ℝ) / 16 +
        (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (n g : ℝ) :=
  rfl

/-- Exact algebraic reduction of the pairwise Laurent surrogate sum to
`surrogateExpectedPower N G n`. -/
theorem sum_laurentPairApprox_eq_surrogateExpectedPower {N G : ℕ} {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    ∑ g : Fin G, (n g : ℝ) ^ 2 +
      ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, laurentPairApprox (n g₁) (n g₂) =
      surrogateExpectedPower N G n := by
  let x : Fin G → ℝ := fun g ↦ (n g : ℝ)
  let f : Fin G → ℝ := fun g ↦ x g - 1 / 4 + 1 / (32 * x g)
  let r : Fin G → ℝ := fun g ↦ 1 / x g
  have hx_ne : ∀ g, x g ≠ 0 := fun g ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hn_pos g))
  have hsum_x : ∑ g : Fin G, x g = (N : ℝ) := by
    have hs : (∑ g : Fin G, (n g : ℝ)) = ((∑ g : Fin G, n g : ℕ) : ℝ) := by push_cast; rfl
    rw [show (∑ g : Fin G, x g) = ∑ g : Fin G, (n g : ℝ) from rfl, hs, hn_sum]
  have hsum_f : ∑ g : Fin G, f g = (N : ℝ) - (G : ℝ) / 4 + (∑ g : Fin G, r g) / 32 := by
    have hsplit : ∑ g : Fin G, f g =
        (∑ g : Fin G, x g) - (∑ _g : Fin G, (1 / 4 : ℝ)) +
          ∑ g : Fin G, (1 / 32 : ℝ) * r g := by
      simp only [f, r, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun g _ ↦ ?_)
      ring
    rw [hsplit, hsum_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hpair : ∀ g₁ g₂ : Fin G,
      laurentPairApprox (x g₁) (x g₂) = f g₁ * f g₂ - (1 / 1024 : ℝ) * (r g₁ * r g₂) := by
    intro g₁ g₂
    rw [laurentPairApprox_def]
    dsimp [f, r]
    ring
  have hdiag : ∀ g : Fin G,
      laurentPairApprox (x g) (x g) = x g ^ 2 + 1 / 8 - x g / 2 - (1 / 64 : ℝ) * r g := by
    intro g
    have hg0 : x g ≠ 0 := hx_ne g
    rw [laurentPairApprox_def]
    dsimp [r]
    field_simp
    ring
  have hsum_erase :
      ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, laurentPairApprox (x g₁) (x g₂) =
        (∑ g₁ : Fin G, ∑ g₂ : Fin G, laurentPairApprox (x g₁) (x g₂)) -
          ∑ g : Fin G, laurentPairApprox (x g) (x g) := by
    have h1 : ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, laurentPairApprox (x g₁) (x g₂) =
        ∑ g₁ : Fin G, ((∑ g₂ : Fin G, laurentPairApprox (x g₁) (x g₂)) -
          laurentPairApprox (x g₁) (x g₁)) :=
      Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ g₁)
    rw [h1, Finset.sum_sub_distrib]
  have hdouble :
      ∑ g₁ : Fin G, ∑ g₂ : Fin G, laurentPairApprox (x g₁) (x g₂) =
        (∑ g : Fin G, f g) ^ 2 - (1 / 1024 : ℝ) * (∑ g : Fin G, r g) ^ 2 := by
    simp_rw [hpair, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hdiag_sum :
      ∑ g : Fin G, laurentPairApprox (x g) (x g) =
        (∑ g : Fin G, x g ^ 2) + (G : ℝ) / 8 - (N : ℝ) / 2 - (1 / 64 : ℝ) * ∑ g : Fin G, r g := by
    simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
      hsum_x]
    ring
  rw [show (∑ g : Fin G, (n g : ℝ) ^ 2) = ∑ g : Fin G, x g ^ 2 from rfl,
    show (∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, laurentPairApprox (n g₁) (n g₂)) =
      ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, laurentPairApprox (x g₁) (x g₂) from rfl,
    hsum_erase, hdouble, hdiag_sum, hsum_f, surrogateExpectedPower_def]
  rw [show (∑ g : Fin G, 1 / (n g : ℝ)) = ∑ g : Fin G, r g from rfl]
  ring

/-- Positivity of the coefficient `(4 * N - G + 1) / 64` for `1 ≤ G ≤ N`. -/
theorem four_mul_sub_add_one_pos {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) :
    0 < (4 * (N : ℝ) - G + 1) / 64 := by
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hGNr : (G : ℝ) ≤ N := by exact_mod_cast hGN
  linarith

/-! ### Section 4: Reciprocal sum maximization -/

/-- The reciprocal group-size sum `∑ g, 1 / (n g : ℝ)`. -/
noncomputable def reciprocalSum {G : ℕ} (n : Fin G → ℕ) : ℝ :=
  ∑ g : Fin G, (1 : ℝ) / n g

/-- Unfolding lemma for `reciprocalSum`. -/
theorem reciprocalSum_def {G : ℕ} (n : Fin G → ℕ) :
    reciprocalSum n = ∑ g : Fin G, (1 : ℝ) / n g :=
  rfl

/-- Equivalence between maximizing `surrogateExpectedPower` and maximizing `reciprocalSum`. -/
theorem surrogateExpectedPower_le_iff {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) (n m : Fin G → ℕ) :
    surrogateExpectedPower N G n ≤ surrogateExpectedPower N G m ↔
      reciprocalSum n ≤ reciprocalSum m := by
  have hc : 0 < (4 * (N : ℝ) - G + 1) / 64 := four_mul_sub_add_one_pos hG hGN
  rw [surrogateExpectedPower_def, surrogateExpectedPower_def, reciprocalSum_def, reciprocalSum_def]
  constructor
  · intro h
    have hmul : (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (n g : ℝ) ≤
        (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (m g : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hc
  · intro h
    have hmul : (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (n g : ℝ) ≤
        (4 * (N : ℝ) - G + 1) / 64 * ∑ g : Fin G, 1 / (m g : ℝ) :=
      mul_le_mul_of_nonneg_left h hc.le
    linarith

/-- Optimal group-size profile `(1, …, 1, N - G + 1)` maximizing both the surrogate and exact
expected received power. -/
def optimalGroupSizes (N G : ℕ) (g : Fin G) : ℕ :=
  if g.val + 1 < G then 1 else N - G + 1

/-- Unfolding lemma for `optimalGroupSizes`. -/
theorem optimalGroupSizes_def (N G : ℕ) (g : Fin G) :
    optimalGroupSizes N G g = if g.val + 1 < G then 1 else N - G + 1 :=
  rfl

/-- Every entry of `optimalGroupSizes N G` is at least `1`. -/
theorem one_le_optimalGroupSizes {N G : ℕ} (g : Fin G) : 1 ≤ optimalGroupSizes N G g := by
  rw [optimalGroupSizes_def]
  split_ifs <;> omega

private lemma optimalGroupSizes_last {N G : ℕ} (hG : 1 ≤ G) :
    optimalGroupSizes N G ⟨G - 1, Nat.sub_lt hG Nat.zero_lt_one⟩ = N - G + 1 := by
  rw [optimalGroupSizes_def]
  have hnot : ¬ ((G - 1) + 1 < G) := by omega
  simp [hnot]

private lemma optimalGroupSizes_ne_last {N G : ℕ} (hG : 1 ≤ G) {g : Fin G}
    (hg : g ≠ ⟨G - 1, Nat.sub_lt hG Nat.zero_lt_one⟩) :
    optimalGroupSizes N G g = 1 := by
  rw [optimalGroupSizes_def]
  have hval_ne : g.val ≠ G - 1 := fun h ↦ hg (Fin.ext h)
  have hlt : g.val + 1 < G := by omega
  simp [hlt]

private lemma sum_optimalGroupSizes_map {α : Type*} [AddCommMonoid α] {N G : ℕ} (hG : 1 ≤ G)
    (f : ℕ → α) :
    ∑ g : Fin G, f (optimalGroupSizes N G g) = f (N - G + 1) + (G - 1) • f 1 := by
  let g_last : Fin G := ⟨G - 1, Nat.sub_lt hG Nat.zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ (fun g ↦ f (optimalGroupSizes N G g))
    (Finset.mem_univ g_last)]
  have hrest : ∑ g ∈ Finset.univ.erase g_last, f (optimalGroupSizes N G g) =
      ∑ _g ∈ Finset.univ.erase g_last, f 1 :=
    Finset.sum_congr rfl fun g hg ↦ by
      rw [optimalGroupSizes_ne_last hG (Finset.ne_of_mem_erase hg)]
  rw [optimalGroupSizes_last hG, hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ g_last), Finset.card_univ, Fintype.card_fin]

/-- The entries of `optimalGroupSizes N G` sum to `N` when `1 ≤ G ≤ N`. -/
theorem sum_optimalGroupSizes {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) :
    ∑ g : Fin G, optimalGroupSizes N G g = N := by
  rw [sum_optimalGroupSizes_map hG (fun k ↦ k), smul_eq_mul, mul_one]
  omega

/-- Closed-form value of `reciprocalSum (optimalGroupSizes N G)` for `1 ≤ G ≤ N`. -/
theorem reciprocalSum_optimalGroupSizes {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) :
    reciprocalSum (optimalGroupSizes N G) = ((G : ℝ) - 1) + 1 / ((N : ℝ) - G + 1) := by
  rw [reciprocalSum_def, sum_optimalGroupSizes_map hG (fun k ↦ (1 : ℝ) / k), nsmul_eq_mul]
  have hcast1 : ((G - 1 : ℕ) : ℝ) = (G : ℝ) - 1 := by rw [Nat.cast_sub hG, Nat.cast_one]
  have hcast2 : ((N - G + 1 : ℕ) : ℝ) = (N : ℝ) - G + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hGN, Nat.cast_one]
  rw [hcast1, hcast2]
  norm_num
  ring

private lemma reciprocal_two_vars_diff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 + 1 / ((a : ℝ) + b - 1) - (1 / (a : ℝ) + 1 / (b : ℝ)) =
      ((a : ℝ) + b) * ((a : ℝ) - 1) * ((b : ℝ) - 1) / ((a : ℝ) * b * ((a : ℝ) + b - 1)) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ha)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hb)
  have hab0 : (a : ℝ) + b - 1 ≠ 0 := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  field_simp
  ring

private lemma reciprocal_two_vars_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a : ℝ) + 1 / (b : ℝ) ≤ 1 + 1 / ((a : ℝ) + b - 1) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hdiff := reciprocal_two_vars_diff ha hb
  have hnonneg : 0 ≤ ((a : ℝ) + b) * ((a : ℝ) - 1) * ((b : ℝ) - 1) /
      ((a : ℝ) * b * ((a : ℝ) + b - 1)) := by
    refine div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha1))
      (sub_nonneg.mpr hb1)) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
  linarith

private lemma reciprocal_two_vars_eq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a : ℝ) + 1 / (b : ℝ) = 1 + 1 / ((a : ℝ) + b - 1) ↔ a = 1 ∨ b = 1 := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hden : (a : ℝ) * b * ((a : ℝ) + b - 1) ≠ 0 := by
    have hpos : 0 < (a : ℝ) * b * ((a : ℝ) + b - 1) :=
      mul_pos (mul_pos (by positivity) (by positivity)) (by linarith)
    exact hpos.ne'
  have hdiff := reciprocal_two_vars_diff ha hb
  constructor
  · intro heq
    have hzero : ((a : ℝ) + b) * ((a : ℝ) - 1) * ((b : ℝ) - 1) /
        ((a : ℝ) * b * ((a : ℝ) + b - 1)) = 0 := by linarith
    rw [div_eq_zero_iff] at hzero
    rcases hzero with hnum | hbot
    · have hab_pos : (a : ℝ) + b ≠ 0 := by linarith
      rcases mul_eq_zero.mp hnum with hmul | hb0
      · rcases mul_eq_zero.mp hmul with hab0 | ha0
        · exact absurd hab0 hab_pos
        · left
          have : (a : ℝ) = 1 := sub_eq_zero.mp ha0
          exact_mod_cast this
      · right
        have : (b : ℝ) = 1 := sub_eq_zero.mp hb0
        exact_mod_cast this
    · exact absurd hbot hden
  · rintro (rfl | rfl) <;> simp [add_comm]

private lemma nat_sum_ge_card {G : ℕ} {n : Fin G → ℕ} (hn_pos : ∀ g, 1 ≤ n g) :
    G ≤ ∑ g : Fin G, n g := by
  calc
    G = ∑ _g : Fin G, 1 := by simp
    _ ≤ ∑ g : Fin G, n g := Finset.sum_le_sum fun g _ ↦ hn_pos g

private lemma nat_sum_eq_card_iff_all_one {G : ℕ} {n : Fin G → ℕ} (hn_pos : ∀ g, 1 ≤ n g) :
    ∑ g : Fin G, n g = G ↔ ∀ g, n g = 1 := by
  constructor
  · intro heq g
    by_contra hne
    have hgt : 1 < n g := lt_of_le_of_ne (hn_pos g) (Ne.symm hne)
    have hlt : ∑ _i : Fin G, 1 < ∑ i : Fin G, n i :=
      Finset.sum_lt_sum (fun i _ ↦ hn_pos i) ⟨g, Finset.mem_univ g, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  · intro hall
    simp [hall]

private lemma reciprocalSum_le_and_eq_aux :
    ∀ G : ℕ, 1 ≤ G → ∀ N : ℕ, G ≤ N → ∀ n : Fin G → ℕ,
      (∀ g, 1 ≤ n g) → (∑ g, n g = N) →
      reciprocalSum n ≤ ((G : ℝ) - 1) + 1 / ((N : ℝ) - G + 1) ∧
        (reciprocalSum n = ((G : ℝ) - 1) + 1 / ((N : ℝ) - G + 1) ↔
          ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1) := by
  intro G hG
  induction G, hG using Nat.le_induction with
  | base =>
    intro N hN n _ hn_sum
    have hn0 : n 0 = N := by simpa using hn_sum
    have hrec : reciprocalSum n = 1 / (N : ℝ) := by
      rw [reciprocalSum_def, Fin.sum_univ_one, hn0]
    have hrhs : (((1 : ℕ) : ℝ) - 1) + 1 / ((N : ℝ) - ((1 : ℕ) : ℝ) + 1) = 1 / (N : ℝ) := by
      norm_num
    refine ⟨by rw [hrec, hrhs], ?_⟩
    rw [hrec, hrhs]
    refine ⟨fun _ ↦ ⟨0, by rw [hn0]; omega, fun g hg ↦ absurd (Fin.eq_zero g) hg⟩,
      fun _ ↦ rfl⟩
  | succ G hG ih =>
    intro N hGN n hn_pos hn_sum
    let n' : Fin G → ℕ := fun i ↦ n i.castSucc
    let M : ℕ := ∑ i : Fin G, n' i
    let m : ℕ := n (Fin.last G)
    have hsum_split : M + m = N := by
      rw [← hn_sum, Fin.sum_univ_castSucc]
    have hn'_pos : ∀ i : Fin G, 1 ≤ n' i := fun i ↦ hn_pos i.castSucc
    have hGM : G ≤ M := nat_sum_ge_card hn'_pos
    have hm_pos : 1 ≤ m := hn_pos (Fin.last G)
    have hrec_split : reciprocalSum n = reciprocalSum n' + 1 / (m : ℝ) := by
      rw [reciprocalSum_def, reciprocalSum_def, Fin.sum_univ_castSucc]
    obtain ⟨ih_le, ih_eq⟩ := ih M hGM n' hn'_pos rfl
    let a : ℕ := M - G + 1
    have ha : 1 ≤ a := by omega
    have h_ab : ((a : ℝ) + m - 1) = (N : ℝ) - ((G + 1 : ℕ) : ℝ) + 1 := by
      have ha_cast : (a : ℝ) = (M : ℝ) - G + 1 := by
        dsimp [a]
        rw [Nat.cast_add, Nat.cast_sub hGM, Nat.cast_one]
      have hNm : (M : ℝ) + m = N := by exact_mod_cast hsum_split
      push_cast
      linarith
    have htwo_le : 1 / (a : ℝ) + 1 / (m : ℝ) ≤ 1 + 1 / ((N : ℝ) - ((G + 1 : ℕ) : ℝ) + 1) := by
      rw [← h_ab]
      exact reciprocal_two_vars_le ha hm_pos
    have ha_real : ((M : ℝ) - G + 1) = (a : ℝ) := by
      dsimp [a]
      rw [Nat.cast_add, Nat.cast_sub hGM, Nat.cast_one]
    rw [ha_real] at ih_le
    have hG_cast : (((G + 1 : ℕ) : ℝ) - 1) = (G : ℝ) := by push_cast; ring
    have hmain_le : reciprocalSum n ≤ (((G + 1 : ℕ) : ℝ) - 1) +
        1 / ((N : ℝ) - ((G + 1 : ℕ) : ℝ) + 1) := by
      rw [hG_cast, hrec_split]
      linarith
    refine ⟨hmain_le, ?_⟩
    constructor
    · intro heq
      have heq1 : reciprocalSum n' = ((G : ℝ) - 1) + 1 / (a : ℝ) := by
        rw [hrec_split, hG_cast] at heq
        linarith
      have heq2 : 1 / (a : ℝ) + 1 / (m : ℝ) = 1 + 1 / ((a : ℝ) + m - 1) := by
        rw [h_ab]
        rw [hrec_split, heq1, hG_cast] at heq
        linarith
      rw [← ha_real] at heq1
      obtain ⟨i₀, hi₀, hi_rest⟩ := (ih_eq).mp heq1
      have h_or : a = 1 ∨ m = 1 := (reciprocal_two_vars_eq_iff ha hm_pos).mp heq2
      rcases h_or with ha1 | hm1
      · have hMG : M = G := by omega
        have hall1 : ∀ i : Fin G, n' i = 1 := (nat_sum_eq_card_iff_all_one hn'_pos).mp hMG
        have hm_val : m = N - (G + 1) + 1 := by omega
        refine ⟨Fin.last G, hm_val, fun g hg ↦ ?_⟩
        revert hg
        exact Fin.lastCases (fun h ↦ absurd rfl h) (fun i _ ↦ hall1 i) g
      · refine ⟨i₀.castSucc, ?_, fun g hg ↦ ?_⟩
        · change n' i₀ = N - (G + 1) + 1
          omega
        · revert hg
          refine Fin.lastCases (fun _ ↦ hm1) (fun i hi ↦ ?_) g
          have hine : i ≠ i₀ := fun h ↦ hi (congrArg Fin.castSucc h)
          exact hi_rest i hine
    · rintro ⟨g₀, hg₀, hrest⟩
      have h_single : ∑ g ∈ Finset.univ.erase g₀, (1 : ℝ) / n g =
          ∑ _g ∈ Finset.univ.erase g₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun g hg ↦ by
          rw [hrest g (Finset.ne_of_mem_erase hg)]
          norm_num
      rw [reciprocalSum_def,
        ← Finset.add_sum_erase Finset.univ (fun g : Fin G.succ ↦ (1 : ℝ) / n g)
          (Finset.mem_univ g₀),
        h_single, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hg₀]
      have h1_cast : (((G + 1 - 1 : ℕ) : ℝ)) = (((G + 1 : ℕ) : ℝ) - 1) := by
        push_cast; ring
      have h2_cast : ((N - (G + 1) + 1 : ℕ) : ℝ) = (N : ℝ) - ((G + 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hGN, Nat.cast_one]
      rw [h1_cast, h2_cast]
      ring

/-- Upper bound `reciprocalSum n ≤ reciprocalSum (optimalGroupSizes N G)` for any valid
positive group-size partition summing to `N`. -/
theorem reciprocalSum_le_optimal {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    reciprocalSum n ≤ reciprocalSum (optimalGroupSizes N G) := by
  rw [reciprocalSum_optimalGroupSizes hG hGN]
  exact (reciprocalSum_le_and_eq_aux G hG N hGN n hn_pos hn_sum).1

/-- Equality characterization for `reciprocalSum_le_optimal`: equality holds if and only if
one group has size `N - G + 1` and all other `G - 1` groups have size `1`. -/
theorem reciprocalSum_eq_optimal_iff {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    reciprocalSum n = reciprocalSum (optimalGroupSizes N G) ↔
      ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1 := by
  rw [reciprocalSum_optimalGroupSizes hG hGN]
  exact (reciprocalSum_le_and_eq_aux G hG N hGN n hn_pos hn_sum).2

private lemma extremal_iff_perm {N G : ℕ} (hG : 1 ≤ G) {n : Fin G → ℕ} :
    (∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1) ↔
      ∃ σ : Equiv.Perm (Fin G), n = optimalGroupSizes N G ∘ σ := by
  let g_last : Fin G := ⟨G - 1, Nat.sub_lt hG Nat.zero_lt_one⟩
  constructor
  · rintro ⟨g₀, hg₀, hrest⟩
    refine ⟨Equiv.swap g₀ g_last, ?_⟩
    funext g
    simp only [Function.comp_apply]
    by_cases h1 : g = g₀
    · subst h1
      rw [Equiv.swap_apply_left, optimalGroupSizes_last hG, hg₀]
    · by_cases h2 : g = g_last
      · subst h2
        rw [Equiv.swap_apply_right, optimalGroupSizes_ne_last hG (Ne.symm h1), hrest g_last h1]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, optimalGroupSizes_ne_last hG h2, hrest g h1]
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm g_last, ?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [Equiv.apply_symm_apply, optimalGroupSizes_last hG]
    · intro g hg
      have hne : σ g ≠ g_last := fun h ↦ hg (by rw [← h, Equiv.symm_apply_apply])
      exact optimalGroupSizes_ne_last hG hne

/-- Permutation-orbit form of the equality characterization for `reciprocalSum_le_optimal`. -/
theorem reciprocalSum_eq_optimal_iff_perm {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    reciprocalSum n = reciprocalSum (optimalGroupSizes N G) ↔
      ∃ σ : Equiv.Perm (Fin G), n = optimalGroupSizes N G ∘ σ :=
  (reciprocalSum_eq_optimal_iff hG hGN hn_pos hn_sum).trans (extremal_iff_perm hG)

/-- Upper bound `surrogateExpectedPower N G n ≤ surrogateExpectedPower N G (optimalGroupSizes N G)`
for any valid positive integer group-size partition summing to `N`. -/
theorem surrogateExpectedPower_le_optimal {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    surrogateExpectedPower N G n ≤ surrogateExpectedPower N G (optimalGroupSizes N G) :=
  (surrogateExpectedPower_le_iff hG hGN n (optimalGroupSizes N G)).mpr
    (reciprocalSum_le_optimal hG hGN hn_pos hn_sum)

/-- Equality characterization for `surrogateExpectedPower_le_optimal`. -/
theorem surrogateExpectedPower_eq_optimal_iff {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N)
    {n : Fin G → ℕ} (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    surrogateExpectedPower N G n = surrogateExpectedPower N G (optimalGroupSizes N G) ↔
      ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1 := by
  rw [le_antisymm_iff]
  have h1 := surrogateExpectedPower_le_iff hG hGN n (optimalGroupSizes N G)
  have h2 := surrogateExpectedPower_le_iff hG hGN (optimalGroupSizes N G) n
  rw [h1, h2, ← le_antisymm_iff]
  exact reciprocalSum_eq_optimal_iff hG hGN hn_pos hn_sum

/-! ### Section 5: Exact optimization of the unapproximated objective -/

/-- Exact expected received signal power (with unit transmit power `P_T = 1`) as a function of
the group sizes `n : Fin G → ℕ`. -/
noncomputable def exactComponentPower {G : ℕ} (n : Fin G → ℕ) : ℝ :=
  ∑ g : Fin G, (n g : ℝ) ^ 2 +
    ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, gammaRatioSq (n g₁) * gammaRatioSq (n g₂)

/-- Unfolding lemma for `exactComponentPower`. -/
theorem exactComponentPower_def {G : ℕ} (n : Fin G → ℕ) :
    exactComponentPower n =
      ∑ g : Fin G, (n g : ℝ) ^ 2 +
        ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, gammaRatioSq (n g₁) * gammaRatioSq (n g₂) :=
  rfl

private lemma exactComponentPower_eq_single_sums {G : ℕ} (n : Fin G → ℕ) :
    exactComponentPower n =
      ∑ g : Fin G, (n g : ℝ) ^ 2 + (∑ g : Fin G, gammaRatioSq (n g)) ^ 2 -
        ∑ g : Fin G, gammaRatioSq (n g) ^ 2 := by
  have hsub :
      ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, gammaRatioSq (n g₁) * gammaRatioSq (n g₂) =
        (∑ g : Fin G, gammaRatioSq (n g)) ^ 2 - ∑ g : Fin G, gammaRatioSq (n g) ^ 2 := by
    have h1 :
        ∑ g₁ : Fin G, ∑ g₂ ∈ Finset.univ.erase g₁, gammaRatioSq (n g₁) * gammaRatioSq (n g₂) =
          ∑ g₁ : Fin G, ((∑ g₂ : Fin G, gammaRatioSq (n g₁) * gammaRatioSq (n g₂)) -
            gammaRatioSq (n g₁) * gammaRatioSq (n g₁)) :=
      Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ g₁)
    rw [h1, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  rw [exactComponentPower_def, hsub]
  ring

private lemma exactComponentPower_comp_perm {G : ℕ} (n : Fin G → ℕ) (σ : Equiv.Perm (Fin G)) :
    exactComponentPower (n ∘ σ) = exactComponentPower n := by
  rw [exactComponentPower_eq_single_sums, exactComponentPower_eq_single_sums]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun g ↦ (n g : ℝ) ^ 2), Equiv.sum_comp σ (fun g ↦ gammaRatioSq (n g)),
    Equiv.sum_comp σ (fun g ↦ gammaRatioSq (n g) ^ 2)]

/-- Closed-form expression for `exactComponentPower (optimalGroupSizes N G)`. -/
theorem exactComponentPower_optimalGroupSizes {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) :
    exactComponentPower (optimalGroupSizes N G) =
      ((G : ℝ) - 1) + ((N : ℝ) - G + 1) ^ 2 +
        ((G : ℝ) - 1) * ((G : ℝ) - 2) * Real.Gamma (3 / 2) ^ 4 +
          2 * ((G : ℝ) - 1) *
            (Real.Gamma ((N : ℝ) - G + 3 / 2) * Real.Gamma (3 / 2) /
              Real.Gamma ((N : ℝ) - G + 1)) ^ 2 := by
  have hcast1 : ((G - 1 : ℕ) : ℝ) = (G : ℝ) - 1 := by rw [Nat.cast_sub hG, Nat.cast_one]
  have hcast2 : ((N - G + 1 : ℕ) : ℝ) = (N : ℝ) - G + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hGN, Nat.cast_one]
  have hsum_sq :
      ∑ g : Fin G, (optimalGroupSizes N G g : ℝ) ^ 2 =
        ((G : ℝ) - 1) + ((N : ℝ) - G + 1) ^ 2 := by
    rw [sum_optimalGroupSizes_map hG (fun k ↦ (k : ℝ) ^ 2), nsmul_eq_mul, hcast1, hcast2]
    norm_num
    ring
  have hsum_r :
      ∑ g : Fin G, gammaRatioSq (optimalGroupSizes N G g) =
        ((G : ℝ) - 1) * gammaRatioSq 1 + gammaRatioSq (N - G + 1) := by
    rw [sum_optimalGroupSizes_map hG gammaRatioSq, nsmul_eq_mul, hcast1]
    ring
  have hsum_r2 :
      ∑ g : Fin G, gammaRatioSq (optimalGroupSizes N G g) ^ 2 =
        ((G : ℝ) - 1) * gammaRatioSq 1 ^ 2 + gammaRatioSq (N - G + 1) ^ 2 := by
    rw [sum_optimalGroupSizes_map hG (fun k ↦ gammaRatioSq k ^ 2), nsmul_eq_mul, hcast1]
    ring
  have hr1 : gammaRatioSq 1 = Real.Gamma (3 / 2) ^ 2 := by
    rw [gammaRatioSq_def, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.Gamma_one,
      div_one]
  have hrN : gammaRatioSq (N - G + 1) =
      (Real.Gamma ((N : ℝ) - G + 3 / 2) / Real.Gamma ((N : ℝ) - G + 1)) ^ 2 := by
    rw [gammaRatioSq_def, hcast2, show (N : ℝ) - G + 1 + 1 / 2 = (N : ℝ) - G + 3 / 2 by ring]
  rw [exactComponentPower_eq_single_sums, hsum_sq, hsum_r, hsum_r2, hr1, hrN]
  ring

/-- Strict discrete convexity of `gammaRatioSq`: first differences strictly increase for
`1 ≤ m`. -/
theorem gammaRatioSq_strictConvex_nat {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq (m + 1) - gammaRatioSq m < gammaRatioSq (m + 2) - gammaRatioSq (m + 1) := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_pos : 0 < gammaRatioSq m := gammaRatioSq_pos hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h1 : gammaRatioSq (m + 1) = ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) * gammaRatioSq m :=
    gammaRatioSq_succ hm
  have h2 : gammaRatioSq (m + 2) =
      ((2 * (m : ℝ) + 3) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) *
        (((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) * gammaRatioSq m) := by
    rw [show m + 2 = (m + 1) + 1 by omega, gammaRatioSq_succ hm1, h1, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hid :
      (2 * (m : ℝ) + 3) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) *
          ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) -
        2 * ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) + 1 =
      (2 * (m : ℝ) + 1) ^ 2 / (16 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) *
        ((4 * (m : ℝ) + 5) * (2 * (m : ℝ) + 1) ^ 2 -
          4 * ((m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1)) := by
    field_simp
    ring
  have hcore : (4 * (m : ℝ) + 5) * (2 * (m : ℝ) + 1) ^ 2 -
      4 * ((m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) = 1 := by
    ring
  have hcoeff_pos : 0 < (2 * (m : ℝ) + 3) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) *
      ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) -
      2 * ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) + 1 := by
    rw [hid, hcore, mul_one]
    positivity
  have hdiff :
      (gammaRatioSq (m + 2) - gammaRatioSq (m + 1)) - (gammaRatioSq (m + 1) - gammaRatioSq m) =
        ((2 * (m : ℝ) + 3) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) *
            ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) -
          2 * ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2)) + 1) * gammaRatioSq m := by
    rw [h2, h1]
    ring
  have hdiff_pos :
      0 < (gammaRatioSq (m + 2) - gammaRatioSq (m + 1)) -
        (gammaRatioSq (m + 1) - gammaRatioSq m) := by
    rw [hdiff]
    exact mul_pos hcoeff_pos hR_pos
  linarith

private lemma gammaRatioSq_diff_lt_of_lt {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    gammaRatioSq x - gammaRatioSq (x - 1) < gammaRatioSq (y + 1) - gammaRatioSq y := by
  have hm : 1 ≤ x - 1 := by omega
  have h0 : gammaRatioSq x - gammaRatioSq (x - 1) < gammaRatioSq (x + 1) - gammaRatioSq x := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x), show x - 1 + 2 = x + 1 by omega] using
      gammaRatioSq_strictConvex_nat hm
  have hmono : ∀ d : ℕ,
      gammaRatioSq (x + 1) - gammaRatioSq x ≤ gammaRatioSq (x + d + 1) - gammaRatioSq (x + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hxd : 1 ≤ x + d := by omega
      have hnext := gammaRatioSq_strictConvex_nat hxd
      rw [show x + d + 2 = x + (d + 1) + 1 by omega, show x + d + 1 = x + (d + 1) by omega] at hnext
      exact ih.trans hnext.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  exact lt_of_lt_of_le h0 (hmono d)

private lemma poly_spread_ineq {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (24 * x ^ 2 - 6 * x + 1) * (24 * y ^ 2 - 6 * y + 1) * (4 * x * y + x - 3 * y - 1) <
      576 * x * y ^ 3 * (2 * x - 1) ^ 2 := by
  let u : ℝ := x - 2
  let v : ℝ := y - x
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hv : 0 ≤ v := sub_nonneg.mpr hxy
  have hid :
      576 * x * y ^ 3 * (2 * x - 1) ^ 2 -
        (24 * x ^ 2 - 6 * x + 1) * (24 * y ^ 2 - 6 * y + 1) * (4 * x * y + x - 3 * y - 1) =
      3469 + 4141 * v + 1518 * v ^ 2 + 168 * v ^ 3 + 7030 * u + 6032 * u * v +
        1332 * u * v ^ 2 + 48 * u * v ^ 3 + 5384 * u ^ 2 + 2940 * u ^ 2 * v +
        288 * u ^ 2 * v ^ 2 + 1848 * u ^ 3 + 480 * u ^ 3 * v + 240 * u ^ 4 := by
    dsimp [u, v]
    ring
  have hpos : 0 < 576 * x * y ^ 3 * (2 * x - 1) ^ 2 -
      (24 * x ^ 2 - 6 * x + 1) * (24 * y ^ 2 - 6 * y + 1) * (4 * x * y + x - 3 * y - 1) := by
    rw [hid]
    positivity
  linarith

private lemma gammaRatioSq_div_lt_upper_24 {m : ℕ} (hm : 1 ≤ m) :
    gammaRatioSq m / m < (24 * (m : ℝ) ^ 2 - 6 * m + 1) / (24 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hup := gammaRatioSq_lt_upper_24 hm
  rw [div_lt_iff₀ hm_pos]
  have hid : (24 * (m : ℝ) ^ 2 - 6 * m + 1) / (24 * (m : ℝ) ^ 2) * m =
      (m : ℝ) - 1 / 4 + 1 / (24 * (m : ℝ)) := by
    field_simp
    ring
  linarith

/-- Two-group spread inequality: replacing `(x, y)` (`2 ≤ x ≤ y`) by `(x - 1, y + 1)` strictly
increases `x^2 + y^2 + 2 * gammaRatioSq x * gammaRatioSq y`. -/
theorem pair_power_lt_spread {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + 2 * gammaRatioSq x * gammaRatioSq y <
      ((x : ℝ) - 1) ^ 2 + ((y : ℝ) + 1) ^ 2 +
        2 * gammaRatioSq (x - 1) * gammaRatioSq (y + 1) := by
  have hy1 : 1 ≤ y := by omega
  have hx1 : 1 ≤ x - 1 := by omega
  have hx_real : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hy_real : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hRx_pos : 0 < gammaRatioSq x := gammaRatioSq_pos (by omega)
  have hRy_pos : 0 < gammaRatioSq y := gammaRatioSq_pos hy1
  have hRx_rec : gammaRatioSq x =
      ((2 * ((x - 1 : ℕ) : ℝ) + 1) ^ 2 / (4 * ((x - 1 : ℕ) : ℝ) ^ 2)) *
        gammaRatioSq (x - 1) := by
    have heq : (x - 1) + 1 = x := Nat.sub_add_cancel (by omega)
    conv_lhs => rw [← heq]
    exact gammaRatioSq_succ hx1
  have hRx_inv : gammaRatioSq (x - 1) =
      (4 * ((x : ℝ) - 1) ^ 2 / (2 * (x : ℝ) - 1) ^ 2) * gammaRatioSq x := by
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at hRx_rec
    have h1 : (2 * ((x : ℝ) - 1) + 1) ^ 2 = (2 * (x : ℝ) - 1) ^ 2 := by ring
    have h4x_sq_ne : 4 * ((x : ℝ) - 1) ^ 2 ≠ 0 := by
      have hx_sub_pos : 0 < (x : ℝ) - 1 := by linarith
      positivity
    have h2x_sq_ne : (2 * (x : ℝ) - 1) ^ 2 ≠ 0 := by
      have h2x_pos : 0 < 2 * (x : ℝ) - 1 := by linarith
      positivity
    rw [h1] at hRx_rec
    rw [hRx_rec, eq_comm]
    calc
      4 * ((x : ℝ) - 1) ^ 2 / (2 * (x : ℝ) - 1) ^ 2 *
          ((2 * (x : ℝ) - 1) ^ 2 / (4 * ((x : ℝ) - 1) ^ 2) * gammaRatioSq (x - 1))
        = (4 * ((x : ℝ) - 1) ^ 2 / (4 * ((x : ℝ) - 1) ^ 2)) *
            ((2 * (x : ℝ) - 1) ^ 2 / (2 * (x : ℝ) - 1) ^ 2) * gammaRatioSq (x - 1) := by ring
      _ = gammaRatioSq (x - 1) := by rw [div_self h4x_sq_ne, div_self h2x_sq_ne, one_mul, one_mul]
  have hRy_rec : gammaRatioSq (y + 1) =
      ((2 * (y : ℝ) + 1) ^ 2 / (4 * (y : ℝ) ^ 2)) * gammaRatioSq y :=
    gammaRatioSq_succ hy1
  have hx_ne : (x : ℝ) ≠ 0 := by linarith
  have hy_ne : (y : ℝ) ≠ 0 := by linarith
  have h2x_ne : 2 * (x : ℝ) - 1 ≠ 0 := by linarith
  have hrat :
      (4 * ((x : ℝ) - 1) ^ 2 / (2 * (x : ℝ) - 1) ^ 2) *
          ((2 * (y : ℝ) + 1) ^ 2 / (4 * (y : ℝ) ^ 2)) - 1 =
        -((y : ℝ) - x + 1) * (4 * (x : ℝ) * y + x - 3 * y - 1) /
          ((2 * (x : ℝ) - 1) ^ 2 * (y : ℝ) ^ 2) := by
    have h4y_ne : (2 * (x : ℝ) - 1) ^ 2 * (4 * (y : ℝ) ^ 2) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_sub_one h4y_ne]
    have h4 : 4 * ((x : ℝ) - 1) ^ 2 * (2 * (y : ℝ) + 1) ^ 2 -
        (2 * (x : ℝ) - 1) ^ 2 * (4 * (y : ℝ) ^ 2) =
        (-((y : ℝ) - x + 1) * (4 * (x : ℝ) * y + x - 3 * y - 1)) * 4 := by ring
    have hden4 : (2 * (x : ℝ) - 1) ^ 2 * (4 * (y : ℝ) ^ 2) =
        ((2 * (x : ℝ) - 1) ^ 2 * (y : ℝ) ^ 2) * 4 := by ring
    rw [h4, hden4, mul_div_mul_right _ _ (by norm_num)]
  have hgamma_diff :
      gammaRatioSq (x - 1) * gammaRatioSq (y + 1) - gammaRatioSq x * gammaRatioSq y =
        -((y : ℝ) - x + 1) * (4 * (x : ℝ) * y + x - 3 * y - 1) *
          (gammaRatioSq x / x) * (gammaRatioSq y / y) *
          ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y)) := by
    have hlhs :
        gammaRatioSq (x - 1) * gammaRatioSq (y + 1) - gammaRatioSq x * gammaRatioSq y =
          ((4 * ((x : ℝ) - 1) ^ 2 / (2 * (x : ℝ) - 1) ^ 2) *
            ((2 * (y : ℝ) + 1) ^ 2 / (4 * (y : ℝ) ^ 2)) - 1) *
            (gammaRatioSq x * gammaRatioSq y) := by
      rw [hRx_inv, hRy_rec]
      ring
    rw [hlhs, hrat]
    field_simp
  have hUx := gammaRatioSq_div_lt_upper_24 (by omega : 1 ≤ x)
  have hUy := gammaRatioSq_div_lt_upper_24 hy1
  have hpoly_pos : 0 < 4 * (x : ℝ) * y + x - 3 * y - 1 := by nlinarith
  have hUx_pos : 0 < (24 * (x : ℝ) ^ 2 - 6 * x + 1) / (24 * (x : ℝ) ^ 2) := by
    have hnum : 0 < 24 * (x : ℝ) ^ 2 - 6 * x + 1 := by nlinarith
    positivity
  have hprod_bound :
      (gammaRatioSq x / x) * (gammaRatioSq y / y) <
        ((24 * (x : ℝ) ^ 2 - 6 * x + 1) / (24 * (x : ℝ) ^ 2)) *
          ((24 * (y : ℝ) ^ 2 - 6 * y + 1) / (24 * (y : ℝ) ^ 2)) :=
    mul_lt_mul hUx hUy.le (by positivity) hUx_pos.le
  have hfrac_lt :
      ((24 * (x : ℝ) ^ 2 - 6 * x + 1) / (24 * (x : ℝ) ^ 2)) *
          ((24 * (y : ℝ) ^ 2 - 6 * y + 1) / (24 * (y : ℝ) ^ 2)) *
          (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y)) < 1 := by
    have hden_pos : 0 < 576 * (x : ℝ) * y ^ 3 * (2 * x - 1) ^ 2 := by positivity
    have hrew :
        ((24 * (x : ℝ) ^ 2 - 6 * x + 1) / (24 * (x : ℝ) ^ 2)) *
            ((24 * (y : ℝ) ^ 2 - 6 * y + 1) / (24 * (y : ℝ) ^ 2)) *
            (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y)) =
          ((24 * (x : ℝ) ^ 2 - 6 * x + 1) * (24 * (y : ℝ) ^ 2 - 6 * y + 1) *
            (4 * (x : ℝ) * y + x - 3 * y - 1)) / (576 * (x : ℝ) * y ^ 3 * (2 * x - 1) ^ 2) := by
      field_simp
      ring
    rw [hrew, div_lt_one hden_pos]
    exact poly_spread_ineq hx_real hy_real
  have hfactor_pos : 0 < (4 * (x : ℝ) * y + x - 3 * y - 1) *
      ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y)) :=
    mul_pos hpoly_pos (by positivity)
  have hcoeff_lt :
      (gammaRatioSq x / x) * (gammaRatioSq y / y) *
          (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y)) < 1 := by
    have hmul :
        (gammaRatioSq x / x) * (gammaRatioSq y / y) *
            ((4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) <
          ((24 * (x : ℝ) ^ 2 - 6 * x + 1) / (24 * (x : ℝ) ^ 2)) *
            ((24 * (y : ℝ) ^ 2 - 6 * y + 1) / (24 * (y : ℝ) ^ 2)) *
            ((4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) :=
      mul_lt_mul_of_pos_right hprod_bound hfactor_pos
    linarith
  have hyx1 : 0 < (y : ℝ) - x + 1 := by linarith
  have hfull_diff :
      (((x : ℝ) - 1) ^ 2 + ((y : ℝ) + 1) ^ 2 + 2 * gammaRatioSq (x - 1) * gammaRatioSq (y + 1)) -
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + 2 * gammaRatioSq x * gammaRatioSq y) =
      2 * ((y : ℝ) - x + 1) *
        (1 - (gammaRatioSq x / x) * (gammaRatioSq y / y) *
          (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) := by
    have hsq : ((x : ℝ) - 1) ^ 2 + ((y : ℝ) + 1) ^ 2 - ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) =
        2 * ((y : ℝ) - x + 1) := by ring
    calc
      (((x : ℝ) - 1) ^ 2 + ((y : ℝ) + 1) ^ 2 + 2 * gammaRatioSq (x - 1) * gammaRatioSq (y + 1)) -
          ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + 2 * gammaRatioSq x * gammaRatioSq y)
        = (((x : ℝ) - 1) ^ 2 + ((y : ℝ) + 1) ^ 2 - ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) +
            2 * (gammaRatioSq (x - 1) * gammaRatioSq (y + 1) -
              gammaRatioSq x * gammaRatioSq y) := by
          ring
      _ = 2 * ((y : ℝ) - x + 1) +
            2 * (-((y : ℝ) - x + 1) * (4 * (x : ℝ) * y + x - 3 * y - 1) *
              (gammaRatioSq x / x) * (gammaRatioSq y / y) *
              ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) := by
          rw [hsq, hgamma_diff]
      _ = 2 * ((y : ℝ) - x + 1) *
            (1 - (gammaRatioSq x / x) * (gammaRatioSq y / y) *
              (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) := by
          ring
  have hpos :
      0 < 2 * ((y : ℝ) - x + 1) *
        (1 - (gammaRatioSq x / x) * (gammaRatioSq y / y) *
          (4 * (x : ℝ) * y + x - 3 * y - 1) * ((x : ℝ) / ((2 * (x : ℝ) - 1) ^ 2 * y))) :=
    mul_pos (by linarith) (sub_pos.mpr hcoeff_lt)
  linarith

private lemma exactComponentPower_spread_step {G : ℕ} (n : Fin G → ℕ) (hn_pos : ∀ g, 1 ≤ n g)
    {i j : Fin G} (hij : i ≠ j) (hi : 2 ≤ n i) (hle : n i ≤ n j) :
    let n' : Fin G → ℕ := fun g ↦ if g = i then n i - 1 else if g = j then n j + 1 else n g
    (∀ g, 1 ≤ n' g) ∧ ∑ g, n' g = ∑ g, n g ∧
      ∑ g, (n g) ^ 2 < ∑ g, (n' g) ^ 2 ∧
      exactComponentPower n < exactComponentPower n' := by
  intro n'
  have hn'_pos : ∀ g, 1 ≤ n' g := by
    intro g
    have hg := hn_pos g
    dsimp [n']
    split_ifs <;> omega
  let S : Finset (Fin G) := (Finset.univ.erase i).erase j
  have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit_nat : ∀ f : Fin G → ℕ,
      ∑ g : Fin G, f g = f i + f j + ∑ g ∈ S, f g := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f hi_mem,
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    ring
  have hsplit_real : ∀ f : Fin G → ℝ,
      ∑ g : Fin G, f g = f i + f j + ∑ g ∈ S, f g := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f hi_mem,
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    ring
  have hn'i : n' i = n i - 1 := by simp [n']
  have hn'j : n' j = n j + 1 := by simp [n', hij.symm]
  have hn'S : ∀ g ∈ S, n' g = n g := by
    intro g hg
    have hgj : g ≠ j := Finset.ne_of_mem_erase hg
    have hgi : g ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)
    simp [n', hgi, hgj]
  have hS_nat : ∑ g ∈ S, n' g = ∑ g ∈ S, n g :=
    Finset.sum_congr rfl fun g hg ↦ hn'S g hg
  have hsum_eq : ∑ g, n' g = ∑ g, n g := by
    rw [hsplit_nat n', hsplit_nat n, hn'i, hn'j, hS_nat]
    omega
  have hS_sq : ∑ g ∈ S, (n' g) ^ 2 = ∑ g ∈ S, (n g) ^ 2 :=
    Finset.sum_congr rfl fun g hg ↦ by simp only [hn'S g hg]
  have hsum_sq_lt : ∑ g, (n g) ^ 2 < ∑ g, (n' g) ^ 2 := by
    rw [hsplit_nat (fun g ↦ (n g) ^ 2), hsplit_nat (fun g ↦ (n' g) ^ 2), hn'i, hn'j, hS_sq]
    have hpair_sq : (n i) ^ 2 + (n j) ^ 2 < (n i - 1) ^ 2 + (n j + 1) ^ 2 := by
      let d : ℕ := n i - 1
      change (n i) ^ 2 + (n j) ^ 2 < d ^ 2 + (n j + 1) ^ 2
      have hd : n i = d + 1 := by omega
      rw [hd] at hle ⊢
      nlinarith
    omega
  have hpair_lt :
      (n i : ℝ) ^ 2 + (n j : ℝ) ^ 2 + 2 * gammaRatioSq (n i) * gammaRatioSq (n j) <
        ((n i : ℝ) - 1) ^ 2 + ((n j : ℝ) + 1) ^ 2 +
          2 * gammaRatioSq (n i - 1) * gammaRatioSq (n j + 1) :=
    pair_power_lt_spread hi hle
  have hconv : gammaRatioSq (n i) - gammaRatioSq (n i - 1) <
      gammaRatioSq (n j + 1) - gammaRatioSq (n j) :=
    gammaRatioSq_diff_lt_of_lt hi hle
  let A : ℝ := ∑ g ∈ S, gammaRatioSq (n g)
  have hS_nonneg : 0 ≤ A := Finset.sum_nonneg fun g _ ↦ gammaRatioSq_nonneg (n g)
  have hA_eq : ∑ g ∈ S, gammaRatioSq (n' g) = A :=
    Finset.sum_congr rfl fun g hg ↦ by simp only [hn'S g hg]
  have hA2_eq : ∑ g ∈ S, gammaRatioSq (n' g) ^ 2 = ∑ g ∈ S, gammaRatioSq (n g) ^ 2 :=
    Finset.sum_congr rfl fun g hg ↦ by simp only [hn'S g hg]
  have hn2_eq : ∑ g ∈ S, (n' g : ℝ) ^ 2 = ∑ g ∈ S, (n g : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun g hg ↦ by simp only [hn'S g hg]
  have hpow_diff :
      exactComponentPower n' - exactComponentPower n =
        2 * A * ((gammaRatioSq (n j + 1) - gammaRatioSq (n j)) -
          (gammaRatioSq (n i) - gammaRatioSq (n i - 1))) +
        ((((n i : ℝ) - 1) ^ 2 + ((n j : ℝ) + 1) ^ 2 +
            2 * gammaRatioSq (n i - 1) * gammaRatioSq (n j + 1)) -
          ((n i : ℝ) ^ 2 + (n j : ℝ) ^ 2 + 2 * gammaRatioSq (n i) * gammaRatioSq (n j))) := by
    rw [exactComponentPower_eq_single_sums n', exactComponentPower_eq_single_sums n,
      hsplit_real (fun g ↦ (n' g : ℝ) ^ 2), hsplit_real (fun g ↦ (n g : ℝ) ^ 2),
      hsplit_real (fun g ↦ gammaRatioSq (n' g)), hsplit_real (fun g ↦ gammaRatioSq (n g)),
      hsplit_real (fun g ↦ gammaRatioSq (n' g) ^ 2), hsplit_real (fun g ↦ gammaRatioSq (n g) ^ 2),
      hA_eq, hA2_eq, hn2_eq, hn'i, hn'j, Nat.cast_sub (by omega : 1 ≤ n i), Nat.cast_add,
      Nat.cast_one]
    ring
  have hpow_lt : exactComponentPower n < exactComponentPower n' := by
    have h1 : 0 ≤ 2 * A * ((gammaRatioSq (n j + 1) - gammaRatioSq (n j)) -
        (gammaRatioSq (n i) - gammaRatioSq (n i - 1))) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hconv.le)
    linarith
  exact ⟨hn'_pos, hsum_eq, hsum_sq_lt, hpow_lt⟩

private lemma exists_pair_ge_two_of_not_extremal {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N)
    {n : Fin G → ℕ} (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N)
    (hnot : ¬ ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1) :
    ∃ i j : Fin G, i ≠ j ∧ 2 ≤ n i ∧ n i ≤ n j := by
  by_contra hnone
  push Not at hnone
  by_cases hex : ∃ g₀ : Fin G, 2 ≤ n g₀
  · obtain ⟨g₀, hg₀⟩ := hex
    have hrest : ∀ g ≠ g₀, n g = 1 := by
      intro g hg
      by_contra hne1
      have hg2 : 2 ≤ n g := by have := hn_pos g; omega
      rcases le_total (n g₀) (n g) with hle | hle
      · exact absurd hle (not_le_of_gt (hnone g₀ g hg.symm hg₀))
      · exact absurd hle (not_le_of_gt (hnone g g₀ hg hg2))
    have hsum_rest : ∑ g ∈ Finset.univ.erase g₀, n g = G - 1 := by
      rw [Finset.sum_congr rfl fun g hg ↦ hrest g (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum_eq : N = n g₀ + (G - 1) := by
      rw [← hn_sum, ← Finset.add_sum_erase Finset.univ n (Finset.mem_univ g₀), hsum_rest]
    exact hnot ⟨g₀, by omega, hrest⟩
  · push Not at hex
    have hall1 : ∀ g : Fin G, n g = 1 := fun g ↦ by have := hn_pos g; have := hex g; omega
    have hNG : N = G := by
      rw [← hn_sum]
      simp [hall1]
    let g₀ : Fin G := ⟨0, hG⟩
    exact hnot ⟨g₀, by rw [hall1 g₀, hNG]; omega, fun g _ ↦ hall1 g⟩

private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [Nat.zero_le (f a * ∑ i ∈ s, f i)]

private lemma exactComponentPower_aux {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) :
    ∀ k : ℕ, ∀ n : Fin G → ℕ, (∀ g, 1 ≤ n g) → ∑ g, n g = N →
      N ^ 2 - ∑ g, (n g) ^ 2 = k →
      exactComponentPower n ≤ exactComponentPower (optimalGroupSizes N G) ∧
        (exactComponentPower n = exactComponentPower (optimalGroupSizes N G) ↔
          ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hn_pos hn_sum hk
    by_cases hext : ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1
    · obtain ⟨σ, hσ⟩ := (extremal_iff_perm hG).mp hext
      have heq : exactComponentPower n = exactComponentPower (optimalGroupSizes N G) := by
        rw [hσ, exactComponentPower_comp_perm]
      exact ⟨heq.le, ⟨fun _ ↦ hext, fun _ ↦ heq⟩⟩
    · obtain ⟨i, j, hij, hi, hle⟩ :=
        exists_pair_ge_two_of_not_extremal hG hGN hn_pos hn_sum hext
      let n' : Fin G → ℕ := fun g ↦ if g = i then n i - 1 else if g = j then n j + 1 else n g
      obtain ⟨hn'_pos, hn'_sum_eq, hsq_lt, hpow_lt⟩ :=
        exactComponentPower_spread_step n hn_pos hij hi hle
      have hn'_sum : ∑ g, n' g = N := hn'_sum_eq.trans hn_sum
      have hsq_lt' : ∑ g, (n g) ^ 2 < ∑ g, (n' g) ^ 2 := hsq_lt
      have hsq_le_N2 : ∑ g, (n' g) ^ 2 ≤ N ^ 2 := by
        calc
          ∑ g : Fin G, (n' g) ^ 2 ≤ (∑ g : Fin G, n' g) ^ 2 :=
            sum_sq_le_sq_sum_nat Finset.univ n'
          _ = N ^ 2 := by rw [hn'_sum]
      have hk' : N ^ 2 - ∑ g, (n' g) ^ 2 < k := by omega
      obtain ⟨ih_le, _⟩ := ih (N ^ 2 - ∑ g, (n' g) ^ 2) hk' n' hn'_pos hn'_sum rfl
      have hstrict : exactComponentPower n < exactComponentPower (optimalGroupSizes N G) :=
        lt_of_lt_of_le hpow_lt ih_le
      exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne, fun h ↦ absurd h hext⟩⟩

/-- Exact optimization upper bound: for every valid positive integer group-size partition summing
to `N`, `exactComponentPower n ≤ exactComponentPower (optimalGroupSizes N G)`. -/
theorem exactComponentPower_le_optimal {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    exactComponentPower n ≤ exactComponentPower (optimalGroupSizes N G) :=
  (exactComponentPower_aux hG hGN (N ^ 2 - ∑ g, (n g) ^ 2) n hn_pos hn_sum rfl).1

/-- Exact uniqueness theorem for `exactComponentPower_le_optimal`: equality holds if and only
if one group has size `N - G + 1` and all other `G - 1` groups have size `1`. -/
theorem exactComponentPower_eq_optimal_iff {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N) {n : Fin G → ℕ}
    (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    exactComponentPower n = exactComponentPower (optimalGroupSizes N G) ↔
      ∃ g₀ : Fin G, n g₀ = N - G + 1 ∧ ∀ g ≠ g₀, n g = 1 :=
  (exactComponentPower_aux hG hGN (N ^ 2 - ∑ g, (n g) ^ 2) n hn_pos hn_sum rfl).2

/-- Permutation-orbit form of the exact uniqueness theorem for `exactComponentPower_le_optimal`. -/
theorem exactComponentPower_eq_optimal_iff_perm {N G : ℕ} (hG : 1 ≤ G) (hGN : G ≤ N)
    {n : Fin G → ℕ} (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = N) :
    exactComponentPower n = exactComponentPower (optimalGroupSizes N G) ↔
      ∃ σ : Equiv.Perm (Fin G), n = optimalGroupSizes N G ∘ σ :=
  (exactComponentPower_eq_optimal_iff hG hGN hn_pos hn_sum).trans (extremal_iff_perm hG)

end Papers.arxiv_2305_19773
