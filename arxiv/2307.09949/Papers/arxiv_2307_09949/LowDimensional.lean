module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09949.Models

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# High-Probability Arc Bounds, Approximate Eigenvector Decomposition, and Deterministic Criteria

This module formalizes the high-probability tail bound for the bounded-arc event $S(M)$, the
near-unit modulus and small-angle linearization bounds for $\mu^{L_i}$, the approximate eigenvector
decomposition $x = x^\parallel + x^\perp$ for solutions of the condensed $k$-dimensional eigenvalue
equation $C A x = D(\mu) x$, the deterministic empirical moment inequality ruling out small-angle
eigenvalues, and the normalized trace polynomial bound for near-unit eigenvalues from
`arXiv:2307.09949` in Lean under standard Lean axioms.

## Main declarations

* **Bounded-arc event tail and probability bounds**:
  `shiftedGeometricMeasure_real_gt_le`, `measureReal_compl_boundedArcEvent_le`,
  `measureReal_boundedArcEvent_ge`, `tendsto_measureReal_compl_boundedArcEvent_zero`,
  `tendsto_measureReal_boundedArcEvent_one`.
* **Near-unit modulus power lower bound**:
  `tendsto_epsParam_zero`, `norm_pow_sq_ge_one_sub_epsParam_of_rpow_ge_two`,
  `exists_norm_pow_sq_ge_one_sub_epsParam`.
* **Small-angle linearization bounds**:
  `norm_exp_ofReal_mul_I_sub_one_le`, `norm_pow_sub_one_le_of_mem_smallAngleRegion`,
  `smallAngle_linear_approx_of_bounds`, `exists_smallAngle_linear_approx`.
* **Approximate eigenvector decomposition and $\delta_k \to 0$**:
  `tendsto_epsParam_div_deltaGap_zero`, `tendsto_deltaParam_zero`,
  `tendsto_deltaParam_zero_of_frequently_nonempty_classA`, `exists_norm_sq_vecPerp_le_deltaParam`.
* **Deterministic empirical moment criterion for small angles**:
  `exists_smallAngle_empirical_moment_bound`,
  `exists_smallAngle_empirical_moment_bound_of_mem_spectrum`.
* **Normalized trace polynomial proximity to $1$**:
  `exists_norm_one_sub_arcPoly_le_sqrt_deltaParam`,
  `exists_one_sub_re_arcPoly_le_sqrt_deltaParam`,
  `exists_norm_one_sub_arcPoly_le_sqrt_deltaParam_of_mem_spectrum`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Lemma 8: `shiftedGeometricMeasure_real_gt_le`,
  `measureReal_compl_boundedArcEvent_le`, `measureReal_boundedArcEvent_ge`,
  `tendsto_measureReal_compl_boundedArcEvent_zero`, `tendsto_measureReal_boundedArcEvent_one`.
* Lemma 9: `tendsto_epsParam_zero`,
  `norm_pow_sq_ge_one_sub_epsParam_of_rpow_ge_two`, `exists_norm_pow_sq_ge_one_sub_epsParam`.
* Lemma 10: `norm_exp_ofReal_mul_I_sub_one_le`,
  `norm_pow_sub_one_le_of_mem_smallAngleRegion`, `smallAngle_linear_approx_of_bounds`,
  `exists_smallAngle_linear_approx`.
* Lemma 11: `tendsto_epsParam_div_deltaGap_zero`,
  `tendsto_deltaParam_zero`, `tendsto_deltaParam_zero_of_frequently_nonempty_classA`,
  `exists_norm_sq_vecPerp_le_deltaParam`.
* Proposition 13: `exists_smallAngle_empirical_moment_bound`,
  `exists_smallAngle_empirical_moment_bound_of_mem_spectrum`.
* Lemma 20: `exists_norm_one_sub_arcPoly_le_sqrt_deltaParam`,
  `exists_one_sub_re_arcPoly_le_sqrt_deltaParam`,
  `exists_norm_one_sub_arcPoly_le_sqrt_deltaParam_of_mem_spectrum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Tail Probability of the Bounded-Arc Event $S(M)$ -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
    have hadd : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma one_sub_half_le_two_mul_exp_neg (A : ℝ) :
    1 - A / 2 ≤ 2 * Real.exp (-A) := by
  have hexp2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by positivity : (0 : ℝ) < 2)]; norm_num
  have hlin : 1 + (2 * Real.log 2 - A) ≤ 4 * Real.exp (-A) := by
    calc 1 + (2 * Real.log 2 - A)
        ≤ Real.exp (2 * Real.log 2 - A) := by linarith [Real.add_one_le_exp (2 * Real.log 2 - A)]
      _ = Real.exp (2 * Real.log 2) * Real.exp (-A) := by rw [sub_eq_add_neg, Real.exp_add]
      _ = 4 * Real.exp (-A) := by rw [hexp2]
  linarith [half_lt_log_two]

private lemma one_sub_le_exp_tangent_half (u : ℝ) :
    1 - u ≤ Real.exp (1 - 2 * u - Real.log 2) := by
  have h2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2)]; norm_num
  have hprod : 1 - u ≤ (1 / 2 : ℝ) * Real.exp (1 - 2 * u) := by
    rw [show 1 - u = (1 / 2 : ℝ) * ((1 - 2 * u) + 1) by ring]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 - 2 * u)) (by positivity)
  calc 1 - u ≤ (1 / 2 : ℝ) * Real.exp (1 - 2 * u) := hprod
    _ = Real.exp (-Real.log 2) * Real.exp (1 - 2 * u) := by rw [h2]
    _ = Real.exp (1 - 2 * u - Real.log 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma one_sub_inv_pow_floor_le_two_mul_exp_neg {L A : ℝ} (hL : 1 ≤ L) (hA : 1 < A) :
    (1 - 1 / L) ^ ⌊L * A⌋₊ ≤ 2 * Real.exp (-A) := by
  have hLA_gt_one : 1 < L * A := by nlinarith
  have hfloor_pos : 1 ≤ ⌊L * A⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hLA_gt_one.le)
  rcases eq_or_lt_of_le hL with rfl | hL_gt_one
  · simp only [div_one, sub_self, zero_pow (by omega : ⌊(1 : ℝ) * A⌋₊ ≠ 0)]
    positivity
  · rcases lt_or_ge L 2 with hL_lt_two | hL_ge_two
    · set u : ℝ := 1 / L
      have hu_pos : 0 < u := by positivity
      have hu_gt_half : (1 / 2 : ℝ) < u := by
        dsimp only [u]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hu_lt_one : u < 1 := (div_lt_one (by positivity)).mpr hL_gt_one
      have hLA_eq : L * A = A / u := by dsimp only [u]; field_simp
      set n : ℕ := ⌊L * A⌋₊
      rcases eq_or_lt_of_le hfloor_pos with hn1 | hn_gt_one
      · have hn_eq : n = 1 := hn1.symm
        have hAu_lt_two : A / u < 2 := by
          have hlt := Nat.lt_floor_add_one (L * A)
          change L * A < (n : ℝ) + 1 at hlt
          rw [hLA_eq, hn_eq] at hlt; norm_num at hlt; exact hlt
        have hA_half : A / 2 < u := by
          have h1 : A < 2 * u := (div_lt_iff₀ hu_pos).mp hAu_lt_two
          linarith
        calc (1 - 1 / L) ^ n = 1 - u := by rw [hn_eq, pow_one]
          _ ≤ 1 - A / 2 := by linarith
          _ ≤ 2 * Real.exp (-A) := one_sub_half_le_two_mul_exp_neg A
      · have hn_ge_two : 2 ≤ n := by omega
        have hr_ge_two : 2 ≤ A / u := by
          rw [← hLA_eq]; exact (Nat.le_floor_iff (by positivity)).mp hn_ge_two
        have hr_sub_one_le : A / u - 1 ≤ (n : ℝ) := by
          have hlt := Nat.lt_floor_add_one (L * A)
          change L * A < (n : ℝ) + 1 at hlt; linarith [hLA_eq]
        have htan : 1 - u ≤ Real.exp (1 - 2 * u - Real.log 2) := one_sub_le_exp_tangent_half u
        have hslp_neg : 1 - 2 * u - Real.log 2 < 0 := by linarith [half_lt_log_two]
        have hpow_exp : (1 - u) ^ n ≤ Real.exp ((n : ℝ) * (1 - 2 * u - Real.log 2)) := by
          calc (1 - u) ^ n
              ≤ (Real.exp (1 - 2 * u - Real.log 2)) ^ n :=
                pow_le_pow_left₀ (by linarith) htan n
            _ = Real.exp ((n : ℝ) * (1 - 2 * u - Real.log 2)) := by rw [← Real.exp_nat_mul]
        have hexp_mono : (n : ℝ) * (1 - 2 * u - Real.log 2) ≤
            (A / u - 1) * (1 - 2 * u - Real.log 2) :=
          mul_le_mul_of_nonpos_right hr_sub_one_le hslp_neg.le
        have hexp_target : (A / u - 1) * (1 - 2 * u - Real.log 2) ≤ Real.log 2 - A := by
          set r : ℝ := A / u
          have hrA : A = r * u := (div_mul_cancel₀ A hu_pos.ne').symm
          have hdiff : (Real.log 2 - r * u) - (r - 1) * (1 - 2 * u - Real.log 2) =
              (r - 2) * (u + Real.log 2 - 1) + (2 * Real.log 2 - 1) := by ring
          have hpos1 : 0 ≤ r - 2 := by linarith
          have hpos2 : 0 < u + Real.log 2 - 1 := by linarith [half_lt_log_two]
          have hpos3 : 0 < 2 * Real.log 2 - 1 := by linarith [half_lt_log_two]
          rw [hrA]; nlinarith
        calc (1 - 1 / L) ^ n
            ≤ Real.exp ((n : ℝ) * (1 - 2 * u - Real.log 2)) := hpow_exp
          _ ≤ Real.exp (Real.log 2 - A) := Real.exp_le_exp.mpr (hexp_mono.trans hexp_target)
          _ = 2 * Real.exp (-A) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 2)]
    · set p : ℝ := 1 - 1 / L
      have hp_ge_half : (1 / 2 : ℝ) ≤ p := by
        dsimp only [p]
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hL_ge_two]
      have hp_pos : 0 < p := by linarith
      have hp_le_one : p ≤ 1 := by dsimp only [p]; linarith [show (0 : ℝ) ≤ 1 / L by positivity]
      have hfloor_ge : L * A - 1 ≤ (⌊L * A⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (L * A)]
      have hrpow1 : p ^ (⌊L * A⌋₊ : ℕ) ≤ p ^ (L * A - 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one hfloor_ge
      have hrpow_split : p ^ (L * A - 1) = p⁻¹ * p ^ (L * A) := by
        rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_neg hp_pos.le, Real.rpow_one, mul_comm]
      have hpinv_le : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp_pos (by positivity)]; linarith
      have hp_exp : p ≤ Real.exp (-(1 / L)) := by
        dsimp only [p]; linarith [Real.add_one_le_exp (-(1 / L))]
      have hrpow_exp : p ^ (L * A) ≤ Real.exp (-A) := by
        calc p ^ (L * A)
            ≤ (Real.exp (-(1 / L))) ^ (L * A) :=
              Real.rpow_le_rpow hp_pos.le hp_exp (by positivity)
          _ = Real.exp (-(1 / L) * (L * A)) := by rw [← Real.exp_mul]
          _ = Real.exp (-A) := by congr 1; field_simp [show L ≠ 0 by positivity]
      calc p ^ ⌊L * A⌋₊
          ≤ p ^ (L * A - 1) := hrpow1
        _ = p⁻¹ * p ^ (L * A) := hrpow_split
        _ ≤ 2 * Real.exp (-A) :=
            mul_le_mul hpinv_le hrpow_exp (Real.rpow_nonneg hp_pos.le _) (by positivity)

/-- Single-coordinate upper-tail bound `(shiftedGeometricMeasure L).real {r | L * A < r} ≤ 2 e^{-A}`
for $L \ge 1$ and $A > 1$. -/
theorem shiftedGeometricMeasure_real_gt_le {L A : ℝ} (hL : 1 ≤ L) (hA : 1 < A) :
    (shiftedGeometricMeasure L).real {r : ℕ | L * A < (r : ℝ)} ≤ 2 * Real.exp (-A) := by
  have hLA_nn : 0 ≤ L * A := by positivity
  have hset : {r : ℕ | L * A < (r : ℝ)} = {r : ℕ | ⌊L * A⌋₊ + 1 ≤ r} := by
    ext r
    simp only [Set.mem_ofPred_eq, ← Nat.floor_lt hLA_nn]
    omega
  rw [hset, shiftedGeometricMeasure_real_Ici hL (⌊L * A⌋₊ + 1) (by omega), Nat.add_sub_cancel]
  exact one_sub_inv_pow_floor_le_two_mul_exp_neg hL hA

/-- Upper bound on the complement probability of the bounded-arc event $S(M)$: for $L \ge 1$,
$M \in \mathbb{R}$, and $k \ge 1$,
$\mathbb{P}(S(M)^c) \le 2 k^{1 - M}$. -/
theorem measureReal_compl_boundedArcEvent_le {k : ℕ} {M L : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k) :
    (arcLengthLaw k L).real (boundedArcEvent k M L)ᶜ ≤ 2 * (k : ℝ) ^ (1 - M) := by
  have hprob_le_one : (arcLengthLaw k L).real (boundedArcEvent k M L)ᶜ ≤ 1 := by
    calc (arcLengthLaw k L).real (boundedArcEvent k M L)ᶜ
        ≤ (arcLengthLaw k L).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rcases eq_or_lt_of_le hk with hk1 | hk_gt_one
  · subst hk1; simp only [Nat.cast_one, Real.one_rpow, mul_one]; linarith
  · have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hsmall : (k : ℝ) ^ (M - 1) ≤ 2
    · have hrpow_pos : 0 < (k : ℝ) ^ (M - 1) := Real.rpow_pos_of_pos hk_pos (M - 1)
      have hinv : (1 / 2 : ℝ) ≤ (k : ℝ) ^ (1 - M) := by
        rw [show (1 - M : ℝ) = -(M - 1) by ring, Real.rpow_neg hk_pos.le, one_div]
        exact inv_anti₀ hrpow_pos hsmall
      linarith
    · push Not at hsmall
      set A : ℝ := M * Real.log (k : ℝ)
      have hlog_k_ge_log_two : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hk2)
      have hM1_log : Real.log 2 < (M - 1) * Real.log (k : ℝ) := by
        have hexp : 2 < Real.exp ((M - 1) * Real.log (k : ℝ)) := by
          rwa [Real.rpow_def_of_pos hk_pos, mul_comm] at hsmall
        exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
      have hA_gt_one : 1 < A := by
        have hA_split : A = (M - 1) * Real.log (k : ℝ) + Real.log (k : ℝ) := by
          dsimp only [A]; ring
        linarith [half_lt_log_two]
      have hcompl_eq : (boundedArcEvent k M L)ᶜ =
          ⋃ i : Fin k, {ω : Fin k → ℕ | L * A < (ω i : ℝ)} := by
        ext ω
        simp only [Set.mem_compl_iff, mem_boundedArcEvent_iff, not_forall, not_le, Set.mem_iUnion,
          Set.mem_ofPred_eq, A]
        constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by linarith⟩
      have hcoord (i : Fin k) :
          (arcLengthLaw k L).real {ω : Fin k → ℕ | L * A < (ω i : ℝ)} ≤ 2 * Real.exp (-A) := by
        have hpre : {ω : Fin k → ℕ | L * A < (ω i : ℝ)} =
            (fun ω : Fin k → ℕ ↦ ω i) ⁻¹' {r : ℕ | L * A < (r : ℝ)} := rfl
        have hmap_eq := (hasLaw_coord_arcLengthLaw k L i).map_eq
        have hmeas : MeasurableSet {r : ℕ | L * A < (r : ℝ)} := MeasurableSet.of_discrete
        rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) hmeas, hmap_eq]
        exact shiftedGeometricMeasure_real_gt_le hL hA_gt_one
      have hexp_eq : Real.exp (-A) = (k : ℝ) ^ (-M) := by
        rw [Real.rpow_def_of_pos hk_pos]; congr 1; dsimp only [A]; ring
      calc (arcLengthLaw k L).real (boundedArcEvent k M L)ᶜ
          = (arcLengthLaw k L).real (⋃ i : Fin k, {ω : Fin k → ℕ | L * A < (ω i : ℝ)}) := by
            rw [hcompl_eq]
        _ ≤ ∑ i : Fin k, (arcLengthLaw k L).real {ω : Fin k → ℕ | L * A < (ω i : ℝ)} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin k, 2 * Real.exp (-A) := sum_le_sum fun i _ ↦ hcoord i
        _ = (k : ℝ) * (2 * (k : ℝ) ^ (-M)) := by simp [hexp_eq]
        _ = 2 * (k : ℝ) ^ (1 - M) := by
            have hk_pow : (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-M) = (k : ℝ) ^ (1 - M) := by
              rw [← Real.rpow_add hk_pos, sub_eq_add_neg]
            rw [Real.rpow_one] at hk_pow; linarith

/-- High-probability lower bound on the bounded-arc event $S(M)$: for $L \ge 1$,
$M \in \mathbb{R}$, and $k \ge 1$,
$1 - 2 k^{1 - M} \le \mathbb{P}(S(M))$. -/
theorem measureReal_boundedArcEvent_ge {k : ℕ} {M L : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k) :
    1 - 2 * (k : ℝ) ^ (1 - M) ≤ (arcLengthLaw k L).real (boundedArcEvent k M L) := by
  have hcompl := probReal_compl_eq_one_sub (μ := arcLengthLaw k L)
    (measurableSet_boundedArcEvent k M L)
  linarith [measureReal_compl_boundedArcEvent_le (M := M) hL hk]

/-- When $M > 1$ and $L_k \ge 1$ eventually, the complement probability $\mathbb{P}(S(M)^c)$ tends
to $0$ as $k \to \infty$. -/
theorem tendsto_measureReal_compl_boundedArcEvent_zero {M : ℝ} (hM : 1 < M) {L : ℕ → ℝ}
    (hL : ∀ᶠ k in atTop, 1 ≤ L k) :
    Tendsto (fun k : ℕ ↦ (arcLengthLaw k (L k)).real (boundedArcEvent k M (L k))ᶜ) atTop (𝓝 0) := by
  have h_ub : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) ^ (1 - M)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(M - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < M - 1)).comp tendsto_natCast_atTop_atTop
    rw [show (1 - M : ℝ) = -(M - 1) by ring]
    simpa only [mul_zero] using h0.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub ?_ ?_
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hL, eventually_ge_atTop 1] with k hkL hk1
    exact measureReal_compl_boundedArcEvent_le hkL hk1

/-- For $M > 1$ and $L_k \ge 1$ eventually, the bounded-arc event $S(M)$ holds asymptotically
almost surely: $\lim_{k \to \infty} \mathbb{P}(S(M)) = 1$. -/
theorem tendsto_measureReal_boundedArcEvent_one {M : ℝ} (hM : 1 < M) {L : ℕ → ℝ}
    (hL : ∀ᶠ k in atTop, 1 ≤ L k) :
    Tendsto (fun k : ℕ ↦ (arcLengthLaw k (L k)).real (boundedArcEvent k M (L k))) atTop (𝓝 1) := by
  have h0 := tendsto_measureReal_compl_boundedArcEvent_zero hM hL
  have h1 : Tendsto (fun k : ℕ ↦ 1 - (arcLengthLaw k (L k)).real (boundedArcEvent k M (L k))ᶜ)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine h1.congr fun k ↦ ?_
  have hcompl := probReal_compl_eq_one_sub (μ := arcLengthLaw k (L k))
    (measurableSet_boundedArcEvent k M (L k))
  linarith

/-! ### 2. Near-Unit Modulus Power Lower Bound in $R_\gamma$ -/

/-- When $\gamma > 1$, the approximation parameter $\epsilon_k = 4 M (\log k)^{-(\gamma - 1)}$
tends to $0$ as $k \to \infty$. -/
theorem tendsto_epsParam_zero (M : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (epsParam M γ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ (-(γ - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [show epsParam M γ = fun k : ℕ ↦ 4 * M * Real.log (k : ℝ) ^ (-(γ - 1)) from
    funext (epsParam_def M γ)]
  simpa only [mul_zero] using h1.const_mul (4 * M)

/-- Positivity of $\epsilon_k = 4 M (\log k)^{-(\gamma - 1)}$ when $M > 0$ and $k \ge 2$. -/
theorem epsParam_pos {M γ : ℝ} {k : ℕ} (hM : 0 < M) (hk : 2 ≤ k) : 0 < epsParam M γ k := by
  rw [epsParam_def]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos hk1) (-(γ - 1)))

/-- Quantitative deterministic lower bound $\|\mu^{L_i}\|^2 \ge 1 - \epsilon_k$ whenever $L \ge 1$,
$M \ge 0$, $k \ge 2$, $(\log k)^\gamma \ge 2$, $L_{\mathrm{vec}} \in S(M)$, and
$\mu \in R_\gamma$. -/
theorem norm_pow_sq_ge_one_sub_epsParam_of_rpow_ge_two {k : ℕ} {M L γ : ℝ}
    (hL : 1 ≤ L) (hM : 0 ≤ M) (hk : 2 ≤ k) (hlog_pow : 2 ≤ Real.log (k : ℝ) ^ γ)
    {L_vec : Fin k → ℕ} (hL_vec : L_vec ∈ boundedArcEvent k M L)
    {μ : ℂ} (hμ : μ ∈ forbiddenRegion L k γ) (i : Fin k) :
    1 - epsParam M γ k ≤ ‖μ ^ (L_vec i)‖ ^ 2 := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  set x : ℝ := 1 / (L * Real.log (k : ℝ) ^ γ)
  have hdenom_ge_two : 2 ≤ L * Real.log (k : ℝ) ^ γ := by nlinarith
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_le_half : x ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hdenom_ge_two
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_le_one : 1 - x ≤ 1 := by linarith
  have hμ_ge : 1 - x ≤ ‖μ‖ := (mem_forbiddenRegion_iff.mp hμ).2.2
  have hLi_le : (L_vec i : ℝ) ≤ M * L * Real.log (k : ℝ) := mem_boundedArcEvent_iff.mp hL_vec i
  have hexp_bound : Real.exp (-(2 * x)) ≤ 1 - x := by
    have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have hexp2x : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) :=
      hquad.trans (mul_le_mul_of_nonneg_left hexp2x h1mx_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(2 * x))).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  set t : ℝ := 2 * M * L * Real.log (k : ℝ)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have h2Li_le_t : ((2 * L_vec i : ℕ) : ℝ) ≤ t := by push_cast; dsimp only [t]; linarith
  have hxt_eq : 2 * x * t = epsParam M γ k := by
    have hL_ne : L ≠ 0 := by positivity
    have hpow_ne : Real.log (k : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlog_pos γ).ne'
    have hsub : Real.log (k : ℝ) / Real.log (k : ℝ) ^ γ = Real.log (k : ℝ) ^ (-(γ - 1)) := by
      rw [show -(γ - 1) = 1 - γ by ring, Real.rpow_sub hlog_pos, Real.rpow_one]
    rw [epsParam_def, ← hsub]
    dsimp only [x, t]
    field_simp [hL_ne, hpow_ne]
    ring
  calc 1 - epsParam M γ k
      ≤ Real.exp (-epsParam M γ k) := by linarith [Real.add_one_le_exp (-epsParam M γ k)]
    _ = (Real.exp (-(2 * x))) ^ t := by rw [← Real.exp_mul, ← hxt_eq]; congr 1; ring
    _ ≤ (1 - x) ^ t := Real.rpow_le_rpow (Real.exp_pos _).le hexp_bound ht_nn
    _ ≤ (1 - x) ^ ((2 * L_vec i : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h1mx_pos h1mx_le_one h2Li_le_t
    _ = (1 - x) ^ (2 * L_vec i) := Real.rpow_natCast (1 - x) (2 * L_vec i)
    _ ≤ ‖μ‖ ^ (2 * L_vec i) := pow_le_pow_left₀ h1mx_pos.le hμ_ge (2 * L_vec i)
    _ = ‖μ ^ (L_vec i)‖ ^ 2 := by rw [norm_pow, mul_comm, pow_mul]

/-- Uniform near-unit modulus power lower bound: for any $M > 1$ and $\gamma \in \mathbb{R}$, there
exists $k_0 \in \mathbb{N}$ (independent of $L \ge 1$) such that for all $k \ge k_0$, all $L \ge 1$,
all $L_{\mathrm{vec}} \in S(M)$, all $\mu \in R_\gamma$, and all $i$,
$1 - \epsilon_k \le \|\mu^{L_i}\|^2$. -/
theorem exists_norm_pow_sq_ge_one_sub_epsParam {M : ℝ} (hM : 1 < M) (γ : ℝ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ forbiddenRegion L k γ →
      ∀ i : Fin k, 1 - epsParam M γ k ≤ ‖μ ^ (L_vec i)‖ ^ 2 := by
  rcases le_or_gt γ 1 with hγ_le | hγ_gt
  · refine ⟨3, fun k hk L _hL L_vec _hL_vec μ _hμ i ↦ ?_⟩
    have hk_gt_e : Real.exp 1 < (k : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hk)
    have hlog_gt_one : 1 < Real.log (k : ℝ) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hk_gt_e
    have hrpow_ge_one : 1 ≤ Real.log (k : ℝ) ^ (-(γ - 1)) :=
      Real.one_le_rpow hlog_gt_one.le (by linarith)
    have heps_ge_four : 4 ≤ epsParam M γ k := by rw [epsParam_def]; nlinarith
    linarith [sq_nonneg ‖μ ^ (L_vec i)‖]
  · have htend : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < γ)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 2)
    refine ⟨max k₁ 2, fun k hk L hL L_vec hL_vec μ hμ i ↦ ?_⟩
    exact norm_pow_sq_ge_one_sub_epsParam_of_rpow_ge_two hL (by linarith) (le_of_max_le_right hk)
      (hk₁ k (le_of_max_le_left hk)) hL_vec hμ i

/-! ### 3. Linearization in the Small-Angle Spectral Region $B_\gamma$ -/

/-- Chordal-arc bound $\|\exp(\theta i) - 1\| \le |\theta|$ for all $\theta \in \mathbb{R}$. -/
theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hc2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
      rw [hc2, Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := θ / 2)
  have hsq_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnorm_sq]
    have hnonneg := abs_nonneg (Real.sin (θ / 2))
    have h4 : 4 * Real.sin (θ / 2) ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [mul_pow, sq_abs]; norm_num
    rw [h4]; nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_pow_sub_one_le_norm_and_arg (μ : ℂ) (j : ℕ) (hμ_le : ‖μ‖ ≤ 1) :
    ‖μ ^ j - 1‖ ≤ (1 - ‖μ‖ ^ j) + (j : ℝ) * |Complex.arg μ| := by
  set r : ℝ := ‖μ‖ ^ j
  set θ : ℝ := (j : ℝ) * Complex.arg μ
  have hr_nn : 0 ≤ r := pow_nonneg (norm_nonneg μ) j
  have hr_le : r ≤ 1 := pow_le_one₀ (norm_nonneg μ) hμ_le
  have hpolar : μ ^ j = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I μ]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; dsimp only [θ]; push_cast; ring
  have hsplit : μ ^ j - 1 =
      ((r - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
    rw [hpolar]; push_cast; ring
  calc ‖μ ^ j - 1‖
      ≤ ‖((r - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
          ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = |r - 1| + ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ (1 - r) + |θ| := by
        have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
        linarith [norm_exp_ofReal_mul_I_sub_one_le θ]
    _ = (1 - ‖μ‖ ^ j) + (j : ℝ) * |Complex.arg μ| := by
        dsimp only [r, θ]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]

/-- Under $S(M)$, $M > 1$, $M_\varphi \ge 3 \pi M$, $\mu \in B_\gamma$, and
$\|\mu^{L_i}\| \ge 5/6$, every power $0 \le j \le L_i$ satisfies $\|\mu^j - 1\| \le 1/2$. -/
theorem norm_pow_sub_one_le_of_mem_smallAngleRegion {k : ℕ} {M M_φ L γ : ℝ}
    (hL : 1 ≤ L) (hM : 1 < M) (hM_φ : 3 * Real.pi * M ≤ M_φ) (hk : 2 ≤ k)
    {L_vec : Fin k → ℕ} (hL_vec : L_vec ∈ boundedArcEvent k M L)
    {μ : ℂ} (hμ : μ ∈ smallAngleRegion M_φ L k γ) {i : Fin k}
    (hmod : (5 / 6 : ℝ) ≤ ‖μ ^ (L_vec i)‖) {j : ℕ} (hj : j ≤ L_vec i) :
    ‖μ ^ j - 1‖ ≤ 1 / 2 := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hMφ_pos : 0 < M_φ := by linarith [ mul_pos Real.pi_pos (by linarith : (0 : ℝ) < M) ]
  have hμ_forb : μ ∈ forbiddenRegion L k γ := smallAngleRegion_subset_forbiddenRegion _ _ _ _ hμ
  have hμ_le_one : ‖μ‖ ≤ 1 := (mem_forbiddenRegion_iff.mp hμ_forb).2.1
  have harg_le : |Complex.arg μ| ≤ Real.pi / (M_φ * L * Real.log (k : ℝ)) :=
    (mem_smallAngleRegion_iff.mp hμ).2
  have hpow_ge : ‖μ‖ ^ (L_vec i) ≤ ‖μ‖ ^ j :=
    pow_le_pow_of_le_one (norm_nonneg μ) hμ_le_one hj
  have hmod_term : 1 - ‖μ‖ ^ j ≤ 1 / 6 := by
    rw [norm_pow] at hmod
    linarith
  have hj_le_ML : (j : ℝ) ≤ M * L * Real.log (k : ℝ) :=
    (Nat.cast_le.mpr hj).trans (mem_boundedArcEvent_iff.mp hL_vec i)
  have harg_term : (j : ℝ) * |Complex.arg μ| ≤ 1 / 3 := by
    have hLlog_pos : 0 < L * Real.log (k : ℝ) := mul_pos (by positivity) hlog_pos
    calc (j : ℝ) * |Complex.arg μ|
        ≤ (M * L * Real.log (k : ℝ)) * (Real.pi / (M_φ * L * Real.log (k : ℝ))) :=
          mul_le_mul hj_le_ML harg_le (abs_nonneg _) (by positivity)
      _ = (Real.pi * M) / M_φ := by
          field_simp [hMφ_pos.ne', (by positivity : L ≠ 0), hlog_pos.ne']
      _ ≤ 1 / 3 := by
          rw [div_le_iff₀ hMφ_pos]
          linarith
  linarith [norm_pow_sub_one_le_norm_and_arg μ j hμ_le_one]

/-- Deterministic deduction of the coordinatewise, sum, and sum-of-squares linear approximations
from $\|\mu^j - 1\| \le 1/2$ for all $j < L_i$. -/
theorem smallAngle_linear_approx_of_bounds {k : ℕ} {L_vec : Fin k → ℕ} {μ : ℂ}
    (hpow : ∀ (i : Fin k) (j : ℕ), j < L_vec i → ‖μ ^ j - 1‖ ≤ 1 / 2) :
    (∀ i : Fin k,
      ‖(1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ)‖ ≤
        (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖) ∧
    ((1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ)) ≤
      ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖) ∧
    (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2 ≤
      3 * ‖1 - μ‖ ^ 2 * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := by
  have hcoord (i : Fin k) :
      ‖(1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ)‖ ≤
        (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ := by
    have hgeom : (1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ) =
        (∑ j ∈ Finset.range (L_vec i), (μ ^ j - 1)) * (1 - μ) := by
      have hg := geom_sum_mul_neg μ (L_vec i)
      have hc : ∑ _j ∈ Finset.range (L_vec i), (1 : ℂ) = (L_vec i : ℂ) := by simp
      rw [sum_sub_distrib, hc, sub_mul, hg]
    rw [hgeom, norm_mul]
    calc ‖∑ j ∈ Finset.range (L_vec i), (μ ^ j - 1)‖ * ‖1 - μ‖
        ≤ (∑ j ∈ Finset.range (L_vec i), ‖μ ^ j - 1‖) * ‖1 - μ‖ :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ (∑ _j ∈ Finset.range (L_vec i), (1 / 2 : ℝ)) * ‖1 - μ‖ :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum fun j hj ↦ hpow i j (Finset.mem_range.mp hj)) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ := by
          simp [mul_comm, mul_left_comm]
  refine ⟨hcoord, ?_, ?_⟩
  · set ν : Fin k → ℂ := fun i ↦ (1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ)
    have hsum_split : ∑ i : Fin k, (1 - μ ^ (L_vec i)) =
        (∑ i : Fin k, (L_vec i : ℂ)) * (1 - μ) + ∑ i : Fin k, ν i := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by dsimp only [ν]; ring
    have hmain_norm : ‖(∑ i : Fin k, (L_vec i : ℂ)) * (1 - μ)‖ =
        (∑ i : Fin k, (L_vec i : ℝ)) * ‖1 - μ‖ := by
      have hcast : (∑ i : Fin k, (L_vec i : ℂ)) = ((∑ i : Fin k, (L_vec i : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (sum_nonneg fun i _ ↦ Nat.cast_nonneg (L_vec i))]
    have herr_norm : ‖∑ i : Fin k, ν i‖ ≤
        (1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ)) := by
      calc ‖∑ i : Fin k, ν i‖
          ≤ ∑ i : Fin k, ‖ν i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ :=
            sum_le_sum fun i _ ↦ hcoord i
        _ = (1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
    have hrev : ‖(∑ i : Fin k, (L_vec i : ℂ)) * (1 - μ)‖ ≤
        ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ + ‖∑ i : Fin k, ν i‖ := by
      have hid : (∑ i : Fin k, (L_vec i : ℂ)) * (1 - μ) =
          (∑ i : Fin k, (1 - μ ^ (L_vec i))) - ∑ i : Fin k, ν i := by
        rw [hsum_split]; ring
      conv_lhs => rw [hid]
      exact norm_sub_le _ _
    linarith
  · have hterm_sq (i : Fin k) :
        ‖1 - μ ^ (L_vec i)‖ ^ 2 ≤ 3 * ‖1 - μ‖ ^ 2 * ((L_vec i : ℝ) ^ 2) := by
      set νi : ℂ := (1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ)
      have hid : 1 - μ ^ (L_vec i) = (L_vec i : ℂ) * (1 - μ) + νi := by dsimp only [νi]; ring
      have h1 : ‖1 - μ ^ (L_vec i)‖ ≤ (3 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ := by
        calc ‖1 - μ ^ (L_vec i)‖
            ≤ ‖(L_vec i : ℂ) * (1 - μ)‖ + ‖νi‖ := by rw [hid]; exact norm_add_le _ _
          _ = (L_vec i : ℝ) * ‖1 - μ‖ + ‖νi‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ (L_vec i : ℝ) * ‖1 - μ‖ + (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ := by
              linarith [hcoord i]
          _ = (3 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖ := by ring
      have hsq : ‖1 - μ ^ (L_vec i)‖ ^ 2 ≤ ((3 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hnn : 0 ≤ ‖1 - μ‖ ^ 2 * ((L_vec i : ℝ) ^ 2) := by positivity
      exact hsq.trans (by nlinarith)
    calc ∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2
        ≤ ∑ i : Fin k, 3 * ‖1 - μ‖ ^ 2 * ((L_vec i : ℝ) ^ 2) := sum_le_sum fun i _ ↦ hterm_sq i
      _ = 3 * ‖1 - μ‖ ^ 2 * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2) := by rw [← mul_sum]

/-- Small-angle linear approximation bounds: for any $M > 1$, $M_\varphi \ge 3 \pi M$, and
$\gamma > 1$, there exists $k_0 \in \mathbb{N}$ (independent of $L \ge 1$) such that for all
$k \ge k_0$, all $L \ge 1$, all $L_{\mathrm{vec}} \in S(M)$, and all $\mu \in B_\gamma$, the
coordinatewise linearization error is at most $\frac{1}{2} L_i \|1 - \mu\|$, leading to the lower
bound on $\|\sum_i (1 - \mu^{L_i})\|$ and upper bound on $\sum_i \|1 - \mu^{L_i}\|^2$. -/
theorem exists_smallAngle_linear_approx {M M_φ γ : ℝ} (hM : 1 < M)
    (hM_φ : 3 * Real.pi * M ≤ M_φ) (hγ : 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ smallAngleRegion M_φ L k γ →
      (∀ i : Fin k,
        ‖(1 - μ ^ (L_vec i)) - (L_vec i : ℂ) * (1 - μ)‖ ≤
          (1 / 2 : ℝ) * (L_vec i : ℝ) * ‖1 - μ‖) ∧
      ((1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ)) ≤
        ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖) ∧
      (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2 ≤
        3 * ‖1 - μ‖ ^ 2 * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := by
  obtain ⟨k₁, hk₁⟩ := exists_norm_pow_sq_ge_one_sub_epsParam hM γ
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
    ((tendsto_epsParam_zero M hγ).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 4)))
  refine ⟨max (max k₁ k₂) 2, fun k hk L hL L_vec hL_vec μ hμ ↦ ?_⟩
  have hk_ge_two : 2 ≤ k := le_of_max_le_right hk
  have hk_ge_k1 : k₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have hk_ge_k2 : k₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk)
  have hμ_forb : μ ∈ forbiddenRegion L k γ := smallAngleRegion_subset_forbiddenRegion _ _ _ _ hμ
  refine smallAngle_linear_approx_of_bounds fun i j hj ↦ ?_
  have hsq : (5 / 6 : ℝ) ^ 2 ≤ ‖μ ^ (L_vec i)‖ ^ 2 := by
    linarith [hk₁ hk_ge_k1 hL hL_vec hμ_forb i, hk₂ k hk_ge_k2]
  have hmod : (5 / 6 : ℝ) ≤ ‖μ ^ (L_vec i)‖ := by nlinarith [norm_nonneg (μ ^ (L_vec i))]
  exact norm_pow_sub_one_le_of_mem_smallAngleRegion hL hM hM_φ hk_ge_two hL_vec hμ hmod hj.le

/-! ### 4. Approximate Eigenvector Decomposition and Convergence $\delta_k \to 0$ -/

/-- When $c > 0$ and $\gamma > \alpha + 1$, the ratio $\epsilon_k / \Delta_k$ tends to $0$ as
$k \to \infty$. -/
theorem tendsto_epsParam_div_deltaGap_zero {c α M γ : ℝ} (hc : 0 < c) (hγ : α + 1 < γ) :
    Tendsto (fun k : ℕ ↦ epsParam M γ k / deltaGap c α k) atTop (𝓝 0) := by
  have hpow :
      Tendsto (fun k : ℕ ↦ (4 * M / c) * Real.log (k : ℝ) ^ (-(γ - 1 - α))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ (-(γ - 1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1 - α)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using h0.const_mul (4 * M / c)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  rw [epsParam_def, deltaGap_def, show -(γ - 1 - α) = -(γ - 1) - (-α) by ring,
    Real.rpow_sub hlog_pos]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hlog_pos (-α)).ne']

/-- Asymptotic vanishing $\lim_{k \to \infty} \delta_k = 0$ when $c > 0$, $\alpha \ge 0$,
$\gamma > \alpha + 1$, and either $\alpha > 0$ or $c \le 1$. -/
theorem tendsto_deltaParam_zero {c α M γ : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hγ : α + 1 < γ)
    (hca : 0 < α ∨ c ≤ 1) :
    Tendsto (deltaParam c α M γ) atTop (𝓝 0) := by
  set r : ℕ → ℝ := fun k ↦ epsParam M γ k / deltaGap c α k
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_epsParam_div_deltaGap_zero hc hγ
  have hcongr : (fun k : ℕ ↦ r k / (2 - deltaGap c α k - r k)) =ᶠ[atTop] deltaParam c α M γ := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hΔ_ne : deltaGap c α k ≠ 0 := (deltaGap_pos hc hk).ne'
    dsimp only [r]; rw [deltaParam_def]; field_simp [hΔ_ne]
  refine Tendsto.congr' hcongr ?_
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hc_le_one : c ≤ 1 := hca.resolve_left (lt_irrefl 0)
    have hΔ_const : (fun k : ℕ ↦ deltaGap c 0 k) =ᶠ[atTop] fun _ ↦ c := by
      filter_upwards [eventually_ge_atTop 2] with k _hk; simp [deltaGap_def]
    have hdenom : Tendsto (fun k : ℕ ↦ 2 - deltaGap c 0 k - r k) atTop (𝓝 (2 - c)) := by
      have hsub1 : Tendsto (fun k : ℕ ↦ 2 - deltaGap c 0 k) atTop (𝓝 (2 - c)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.congr' hΔ_const.symm)
      simpa only [sub_zero] using hsub1.sub hr0
    simpa only [Pi.div_def, zero_div] using hr0.div hdenom (by linarith : 2 - c ≠ 0)
  · have hΔ0 : Tendsto (deltaGap c α) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα_pos).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      rw [show deltaGap c α = fun k : ℕ ↦ c * Real.log (k : ℝ) ^ (-α) from
        funext (deltaGap_def c α)]
      simpa only [mul_zero] using h0.const_mul c
    have hdenom : Tendsto (fun k : ℕ ↦ 2 - deltaGap c α k - r k) atTop (𝓝 2) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hΔ0).sub hr0
    simpa only [Pi.div_def, zero_div] using hr0.div hdenom (by norm_num : (2 : ℝ) ≠ 0)

/-- Asymptotic vanishing $\lim_{k \to \infty} \delta_k = 0$ whenever $c > 0$, $\alpha \ge 0$,
$\gamma > \alpha + 1$, and `classA c α k` is nonempty for infinitely many $k$. -/
theorem tendsto_deltaParam_zero_of_frequently_nonempty_classA {c α M γ : ℝ} (hc : 0 < c)
    (hα : 0 ≤ α) (hγ : α + 1 < γ) (hne : ∃ᶠ k in atTop, (classA c α k).Nonempty) :
    Tendsto (deltaParam c α M γ) atTop (𝓝 0) := by
  refine tendsto_deltaParam_zero hc hα hγ ?_
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · obtain ⟨k, hk_ne, hk2⟩ := (hne.and_eventually (eventually_ge_atTop 2)).exists
    exact Or.inr (by simpa [deltaGap_def] using (nonempty_classA_iff (by omega)).mp hk_ne)
  · exact Or.inl hα_pos

private lemma sum_norm_sq_cyclicShift_mul_mulVec_le_of_mem_classA {c α : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k) (x : Fin k → ℂ) :
    ∑ i : Fin k, ‖(((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x) i‖ ^ 2 ≤
      ∑ i : Fin k, ‖vecParallel x i‖ ^ 2 +
        (1 - deltaGap c α k) ^ 2 * ∑ i : Fin k, ‖vecPerp x i‖ ^ 2 := by
  have hmulVec : ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x =
      (cyclicShiftMatrix k).map Complex.ofReal *ᵥ ((A.map Complex.ofReal) *ᵥ x) := by
    ext i; rw [cyclicShiftMatrix_complex_mulVec]; simp [Matrix.mulVec, dotProduct]
  have hshift_norm :
      ∑ i : Fin k, ‖(((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x) i‖ ^ 2 =
        ∑ i : Fin k, ‖((A.map Complex.ofReal) *ᵥ x) i‖ ^ 2 := by
    rw [hmulVec]; exact sum_norm_sq_cyclicShiftMatrix_mulVec k ((A.map Complex.ofReal) *ᵥ x)
  have hAx_decomp : (A.map Complex.ofReal) *ᵥ x =
      vecParallel x + (A.map Complex.ofReal) *ᵥ vecPerp x := by
    conv_lhs => rw [← vecParallel_add_vecPerp x]
    rw [Matrix.mulVec_add, mulVec_vecParallel hA.1 x]
  have hperp_sum_zero : ∑ i : Fin k, ((A.map Complex.ofReal) *ᵥ vecPerp x) i = 0 := by
    rw [sum_mulVec_complex_of_mem_doublyStochastic (mem_classA_iff.mp hA).1, sum_vecPerp hk x]
  have hpyth : ∑ i : Fin k, ‖((A.map Complex.ofReal) *ᵥ x) i‖ ^ 2 =
      ∑ i : Fin k, ‖vecParallel x i‖ ^ 2 +
        ∑ i : Fin k, ‖((A.map Complex.ofReal) *ᵥ vecPerp x) i‖ ^ 2 := by
    rw [hAx_decomp]
    simpa [Pi.add_apply, vecParallel_apply] using
      sum_norm_sq_const_add_of_sum_eq_zero ((∑ j : Fin k, x j) / (k : ℂ)) hperp_sum_zero
  rw [hshift_norm, hpyth]
  exact add_le_add_right (norm_sq_mulVec_perp_le_of_mem_classA hA (sum_vecPerp hk x)) _

/-- Approximate eigenvector decomposition: for $c > 0$, $\alpha \ge 0$, $M > 1$, and
$\gamma > \alpha + 1$, there exists $k_0 \in \mathbb{N}$ (independent of $L \ge 1$ and $A$) such
that for all $k \ge k_0$, $L \ge 1$, $A \in \mathcal{A}_{c,\alpha}$, $L_{\mathrm{vec}} \in S(M)$,
$\mu \in R_\gamma$, and any solution $x \in \mathbb{C}^k$ of $C A x = D(\mu) x$, one has
$\delta_k \ge 0$, $\|x^\perp\|_2^2 \le \delta_k \|x^\parallel\|_2^2$, and any nonzero solution has
nonzero coordinate sum. -/
theorem exists_norm_sq_vecPerp_le_deltaParam {c α M γ : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hM : 1 < M) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ forbiddenRegion L k γ →
      ∀ ⦃x : Fin k → ℂ⦄,
        ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x →
      0 ≤ deltaParam c α M γ k ∧
        (∑ i : Fin k, ‖vecPerp x i‖ ^ 2 ≤
          deltaParam c α M γ k * ∑ i : Fin k, ‖vecParallel x i‖ ^ 2) ∧
        (x ≠ 0 → ∑ i : Fin k, x i ≠ 0) := by
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hγ_pos).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
    ((tendsto_epsParam_div_deltaGap_zero (M := M) hc hγ).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)))
  refine ⟨max (max k₁ k₂) 2, fun k hk L hL A hA L_vec hL_vec μ hμ x hx_eq ↦ ?_⟩
  have hk2_le : 2 ≤ k := le_of_max_le_right hk
  have hk_ge_1 : 1 ≤ k := by omega
  have hlog_pow : 2 ≤ Real.log (k : ℝ) ^ γ := hk₁ k (le_of_max_le_left (le_of_max_le_left hk))
  have hratio : epsParam M γ k / deltaGap c α k ≤ 1 / 2 :=
    hk₂ k (le_of_max_le_right (le_of_max_le_left hk))
  set Δ : ℝ := deltaGap c α k
  set ε : ℝ := epsParam M γ k
  have hΔ_pos : 0 < Δ := deltaGap_pos hc hk2_le
  have hΔ_le_one : Δ ≤ 1 := deltaGap_le_one_of_mem_classA hA
  have hε_pos : 0 < ε := epsParam_pos (by linarith) hk2_le
  have hε_le_half_Δ : ε ≤ Δ / 2 := by linarith [(div_le_iff₀ hΔ_pos).mp hratio]
  have hdenom_pos : 0 < 2 * Δ - Δ ^ 2 - ε := by
    have hΔ_sq : Δ ≤ 2 * Δ - Δ ^ 2 := by nlinarith
    linarith
  have hδ_nonneg : 0 ≤ deltaParam c α M γ k := by
    rw [deltaParam_def]; exact div_nonneg hε_pos.le hdenom_pos.le
  set P : ℝ := ∑ i : Fin k, ‖vecParallel x i‖ ^ 2
  set Q : ℝ := ∑ i : Fin k, ‖vecPerp x i‖ ^ 2
  have hRHS_ge : (1 - ε) * (P + Q) ≤ ∑ i : Fin k, ‖(arcDiagMatrix L_vec μ *ᵥ x) i‖ ^ 2 := by
    have hdiag_norm : ∑ i : Fin k, ‖(arcDiagMatrix L_vec μ *ᵥ x) i‖ ^ 2 =
        ∑ i : Fin k, ‖μ ^ (L_vec i)‖ ^ 2 * ‖x i‖ ^ 2 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [arcDiagMatrix_mulVec, norm_mul, mul_pow]
    rw [hdiag_norm, ← sum_norm_sq_eq_vecParallel_add_vecPerp hk_ge_1 x, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hmod := norm_pow_sq_ge_one_sub_epsParam_of_rpow_ge_two hL (by linarith) hk2_le hlog_pow
      hL_vec hμ i
    exact mul_le_mul_of_nonneg_right hmod (sq_nonneg _)
  have hLHS_le : ∑ i : Fin k, ‖(((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x) i‖ ^ 2 ≤
      P + (1 - Δ) ^ 2 * Q :=
    sum_norm_sq_cyclicShift_mul_mulVec_le_of_mem_classA hk_ge_1 hA x
  have hcomb : (1 - ε) * (P + Q) ≤ P + (1 - Δ) ^ 2 * Q := by
    rw [hx_eq] at hLHS_le; exact hRHS_ge.trans hLHS_le
  have hlin : Q * (2 * Δ - Δ ^ 2 - ε) ≤ ε * P := by linarith
  have hQ_le : Q ≤ deltaParam c α M γ k * P := by
    rw [deltaParam_def, div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]; exact hlin
  refine ⟨hδ_nonneg, hQ_le, fun hx_ne hsum_zero ↦ ?_⟩
  have hP_zero : P = 0 := sum_eq_zero fun i _ ↦ by simp [vecParallel_apply, hsum_zero]
  have hQ_nonpos : Q ≤ 0 := by rw [hP_zero, mul_zero] at hQ_le; exact hQ_le
  have hnorm_zero : ∑ i : Fin k, ‖x i‖ ^ 2 ≤ 0 := by
    rw [sum_norm_sq_eq_vecParallel_add_vecPerp hk_ge_1 x]; change P + Q ≤ 0; linarith
  have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin k)), ‖x i‖ ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i‖).mp
      (le_antisymm hnorm_zero (sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖))
  exact hx_ne (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero i (mem_univ i))))

/-! ### 5. Deterministic Empirical Moment Criterion for Small Angles -/

private lemma sum_arcDiagMatrix_mulVec_eq_sum {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hAds : A ∈ doublyStochastic ℝ (Fin k)) {L_vec : Fin k → ℕ} {μ : ℂ} {x : Fin k → ℂ}
    (hx_eq : ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x) :
    ∑ i : Fin k, μ ^ (L_vec i) * x i = ∑ i : Fin k, x i := by
  have hCA_ds : cyclicShiftMatrix k * A ∈ doublyStochastic ℝ (Fin k) :=
    Submonoid.mul_mem _ (cyclicShiftMatrix_mem_doublyStochastic k) hAds
  calc ∑ i : Fin k, μ ^ (L_vec i) * x i
      = ∑ i : Fin k, (arcDiagMatrix L_vec μ *ᵥ x) i := by simp only [arcDiagMatrix_mulVec]
    _ = ∑ i : Fin k, (((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x) i := by rw [← hx_eq]
    _ = ∑ i : Fin k, x i := sum_mulVec_complex_of_mem_doublyStochastic hCA_ds x

/-- Deterministic empirical first-and-second moment criterion ruling out small-angle solutions of
$C A x = D(\mu) x$: for $c > 0$, $\alpha \ge 0$, $M > 1$, $M_\varphi \ge 3 \pi M$, and
$\gamma > \alpha + 1$, there exists $k_0 \in \mathbb{N}$ (independent of $L \ge 1$ and $A$) such
that for all $k \ge k_0$, $L \ge 1$, $A \in \mathcal{A}_{c,\alpha}$, $L_{\mathrm{vec}} \in S(M)$,
and $\mu \in B_\gamma$, if $C A x = D(\mu) x$ admits a nonzero solution $x \in \mathbb{C}^k$, then
$(\frac{1}{k}\sum_i L_i)^2 \le 12 \delta_k (\frac{1}{k}\sum_i L_i^2)$. -/
theorem exists_smallAngle_empirical_moment_bound {c α M M_φ γ : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hM : 1 < M) (hM_φ : 3 * Real.pi * M ≤ M_φ) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ smallAngleRegion M_φ L k γ →
      (∃ x : Fin k → ℂ, x ≠ 0 ∧
        ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x) →
      ((1 / (k : ℝ)) * ∑ i : Fin k, (L_vec i : ℝ)) ^ 2 ≤
        12 * deltaParam c α M γ k * ((1 / (k : ℝ)) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := by
  have hγ_gt_one : 1 < γ := by linarith
  obtain ⟨k₁, hk₁⟩ := exists_smallAngle_linear_approx hM hM_φ hγ_gt_one
  obtain ⟨k₂, hk₂⟩ := exists_norm_sq_vecPerp_le_deltaParam hc hα hM hγ
  refine ⟨max (max k₁ k₂) 2, fun k hk L hL A hA L_vec hL_vec μ hμ ⟨x, hx_ne, hx_eq⟩ ↦ ?_⟩
  have hk_ge_two : 2 ≤ k := le_of_max_le_right hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ_forb : μ ∈ forbiddenRegion L k γ := smallAngleRegion_subset_forbiddenRegion _ _ _ _ hμ
  have hμ_ne_one : μ ≠ 1 := (mem_forbiddenRegion_iff.mp hμ_forb).1
  have h1mμ_pos : 0 < ‖1 - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne_one.symm)
  obtain ⟨_, hsum_lb, hsum_sq_ub⟩ := hk₁ (le_of_max_le_left (le_of_max_le_left hk)) hL hL_vec hμ
  obtain ⟨hδ_nn, hperp_le, hsum_ne⟩ :=
    hk₂ (le_of_max_le_right (le_of_max_le_left hk)) hL hA hL_vec hμ_forb hx_eq
  set c₀ : ℂ := (∑ j : Fin k, x j) / (k : ℂ)
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (hsum_ne hx_ne) hkC_ne
  have hc₀_sq_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀_ne)
  have hsum_orth : c₀ * ∑ i : Fin k, (1 - μ ^ (L_vec i)) =
      -∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i := by
    have hdiag_sum := sum_arcDiagMatrix_mulVec_eq_sum (mem_classA_iff.mp hA).1 hx_eq
    have hzero : ∑ i : Fin k, (1 - μ ^ (L_vec i)) * x i = 0 := by
      have h1 : ∑ i : Fin k, (1 - μ ^ (L_vec i)) * x i =
          ∑ i : Fin k, x i - ∑ i : Fin k, μ ^ (L_vec i) * x i := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
      rw [h1, hdiag_sum, sub_self]
    have hdecomp : ∑ i : Fin k, (1 - μ ^ (L_vec i)) * x i =
        c₀ * ∑ i : Fin k, (1 - μ ^ (L_vec i)) +
          ∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
      have hxi : x i = c₀ + vecPerp x i := by simp [vecPerp_apply, c₀]
      (conv_lhs => rw [hxi]); ring
    linear_combination hdecomp.symm + hzero
  have hpar_norm : ∑ i : Fin k, ‖vecParallel x i‖ ^ 2 = (k : ℝ) * ‖c₀‖ ^ 2 := by
    simp [vecParallel_apply, c₀]
  have hcs : ‖∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i‖ ^ 2 ≤
      (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2) * (deltaParam c α M γ k * ((k : ℝ) * ‖c₀‖ ^ 2)) := by
    have h1 : ‖∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i‖ ≤
        ∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ * ‖vecPerp x i‖ :=
      (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
    calc ‖∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i‖ ^ 2
        ≤ (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ * ‖vecPerp x i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2) * (∑ i : Fin k, ‖vecPerp x i‖ ^ 2) :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2) *
            (deltaParam c α M γ k * ((k : ℝ) * ‖c₀‖ ^ 2)) := by
          rw [← hpar_norm]
          exact mul_le_mul_of_nonneg_left hperp_le (sum_nonneg fun i _ ↦ sq_nonneg _)
  have hnorm_eq : ‖c₀‖ ^ 2 * ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ ^ 2 =
      ‖∑ i : Fin k, (1 - μ ^ (L_vec i)) * vecPerp x i‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hsum_orth, norm_neg]
  have hcancel_c₀ : ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ ^ 2 ≤
      deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2 := by
    have hmul : ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ ^ 2 * ‖c₀‖ ^ 2 ≤
        (deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2) * ‖c₀‖ ^ 2 := by
      linarith [hnorm_eq, hcs]
    exact le_of_mul_le_mul_right hmul hc₀_sq_pos
  have hlb_sq : (1 / 4 : ℝ) * ‖1 - μ‖ ^ 2 * (∑ i : Fin k, (L_vec i : ℝ)) ^ 2 ≤
      ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ)) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ Nat.cast_nonneg (L_vec i))
    calc (1 / 4 : ℝ) * ‖1 - μ‖ ^ 2 * (∑ i : Fin k, (L_vec i : ℝ)) ^ 2
        = ((1 / 2 : ℝ) * ‖1 - μ‖ * (∑ i : Fin k, (L_vec i : ℝ))) ^ 2 := by ring
      _ ≤ ‖∑ i : Fin k, (1 - μ ^ (L_vec i))‖ ^ 2 := pow_le_pow_left₀ hnn hsum_lb 2
  have hub_sq : deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ‖1 - μ ^ (L_vec i)‖ ^ 2 ≤
      3 * deltaParam c α M γ k * (k : ℝ) * ‖1 - μ‖ ^ 2 *
        ∑ i : Fin k, ((L_vec i : ℝ) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hsum_sq_ub (mul_nonneg hδ_nn hk_pos.le)]
  have hcancel_μ : (∑ i : Fin k, (L_vec i : ℝ)) ^ 2 ≤
      12 * deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2) := by
    have hmul : (∑ i : Fin k, (L_vec i : ℝ)) ^ 2 * ((1 / 4 : ℝ) * ‖1 - μ‖ ^ 2) ≤
        (12 * deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) *
          ((1 / 4 : ℝ) * ‖1 - μ‖ ^ 2) := by linarith [hlb_sq, hcancel_c₀, hub_sq]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hmul_k := mul_le_mul_of_nonneg_left hcancel_μ (show 0 ≤ (1 / (k : ℝ)) ^ 2 by positivity)
  calc ((1 / (k : ℝ)) * ∑ i : Fin k, (L_vec i : ℝ)) ^ 2
      = (1 / (k : ℝ)) ^ 2 * (∑ i : Fin k, (L_vec i : ℝ)) ^ 2 := by ring
    _ ≤ (1 / (k : ℝ)) ^ 2 *
          (12 * deltaParam c α M γ k * (k : ℝ) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := hmul_k
    _ = 12 * deltaParam c α M γ k * ((1 / (k : ℝ)) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := by
        field_simp [hk_pos.ne']

/-- Spectrum-level empirical moment bound: under $L_i \ge 1$, $L_{\mathrm{vec}} \in S(M)$, and
$A \in \mathcal{A}_{c,\alpha}$, any eigenvalue $\mu \in B_\gamma$ of `reconnectedArcsMatrix A L_vec`
forces $(\frac{1}{k}\sum_i L_i)^2 \le 12 \delta_k (\frac{1}{k}\sum_i L_i^2)$ for $k \ge k_0$. -/
theorem exists_smallAngle_empirical_moment_bound_of_mem_spectrum {c α M M_φ γ : ℝ} (hc : 0 < c)
    (hα : 0 ≤ α) (hM : 1 < M) (hM_φ : 3 * Real.pi * M ≤ M_φ) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, (∀ i : Fin k, 1 ≤ L_vec i) → L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ smallAngleRegion M_φ L k γ →
      μ ∈ spectrum ℂ ((reconnectedArcsMatrix A L_vec).map Complex.ofReal) →
      ((1 / (k : ℝ)) * ∑ i : Fin k, (L_vec i : ℝ)) ^ 2 ≤
        12 * deltaParam c α M γ k * ((1 / (k : ℝ)) * ∑ i : Fin k, ((L_vec i : ℝ) ^ 2)) := by
  obtain ⟨k₀, hk₀⟩ := exists_smallAngle_empirical_moment_bound hc hα hM hM_φ hγ
  refine ⟨k₀, fun k hk L hL A hA L_vec hL_pos hL_vec μ hμ hspec ↦ ?_⟩
  exact hk₀ hk hL hA hL_vec hμ ((mem_spectrum_reconnectedArcsMatrix_iff hL_pos A μ).mp hspec)

/-! ### 6. Normalized Trace Polynomial Proximity to $1$ -/

/-- Normalized trace polynomial proximity bound: for $c > 0$, $\alpha \ge 0$, $M > 1$, and
$\gamma > \alpha + 1$, there exists $k_0 \in \mathbb{N}$ (independent of $L \ge 1$ and $A$) such
that for all $k \ge k_0$, $L \ge 1$, $A \in \mathcal{A}_{c,\alpha}$, $L_{\mathrm{vec}} \in S(M)$,
and $\mu \in R_\gamma$, if $C A x = D(\mu) x$ admits a nonzero solution $x \in \mathbb{C}^k$, then
$\|1 - P(\mu)\| \le \sqrt{\delta_k}$. -/
theorem exists_norm_one_sub_arcPoly_le_sqrt_deltaParam {c α M γ : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hM : 1 < M) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ forbiddenRegion L k γ →
      (∃ x : Fin k → ℂ, x ≠ 0 ∧
        ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x) →
      ‖1 - arcPoly L_vec μ‖ ≤ Real.sqrt (deltaParam c α M γ k) := by
  obtain ⟨k₁, hk₁⟩ := exists_norm_sq_vecPerp_le_deltaParam hc hα hM hγ
  refine ⟨max k₁ 2, fun k hk L hL A hA L_vec hL_vec μ hμ ⟨x, hx_ne, hx_eq⟩ ↦ ?_⟩
  have hk_ge_two : 2 ≤ k := le_of_max_le_right hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_hδ_nn, hperp_le, hsum_ne⟩ := hk₁ (le_of_max_le_left hk) hL hA hL_vec hμ hx_eq
  set c₀ : ℂ := (∑ j : Fin k, x j) / (k : ℂ)
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (hsum_ne hx_ne) hkC_ne
  have hc₀_sq_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀_ne)
  have hpoly_rel : (k : ℂ) * c₀ * (1 - arcPoly L_vec μ) =
      ∑ i : Fin k, μ ^ (L_vec i) * vecPerp x i := by
    have hdiag_sum := sum_arcDiagMatrix_mulVec_eq_sum (mem_classA_iff.mp hA).1 hx_eq
    have hsum_x : ∑ i : Fin k, x i = (k : ℂ) * c₀ := by dsimp only [c₀]; field_simp [hkC_ne]
    have hsum_poly : ∑ i : Fin k, μ ^ (L_vec i) = (k : ℂ) * arcPoly L_vec μ := by
      rw [arcPoly_def]; field_simp [hkC_ne]
    have hdecomp : ∑ i : Fin k, μ ^ (L_vec i) * x i =
        c₀ * ∑ i : Fin k, μ ^ (L_vec i) + ∑ i : Fin k, μ ^ (L_vec i) * vecPerp x i := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
      have hxi : x i = c₀ + vecPerp x i := by simp [vecPerp_apply, c₀]
      (conv_lhs => rw [hxi]); ring
    rw [hsum_x, hdecomp, hsum_poly] at hdiag_sum
    linear_combination -hdiag_sum
  have hpar_norm : ∑ i : Fin k, ‖vecParallel x i‖ ^ 2 = (k : ℝ) * ‖c₀‖ ^ 2 := by
    simp [vecParallel_apply, c₀]
  have hμ_le_one : ‖μ‖ ≤ 1 := (mem_forbiddenRegion_iff.mp hμ).2.1
  have hsum_pow_le_k : ∑ i : Fin k, ‖μ ^ (L_vec i)‖ ^ 2 ≤ (k : ℝ) := by
    calc ∑ i : Fin k, ‖μ ^ (L_vec i)‖ ^ 2
        ≤ ∑ _i : Fin k, (1 : ℝ) := sum_le_sum fun i _ ↦ by
            rw [norm_pow]
            exact pow_le_one₀ (pow_nonneg (norm_nonneg μ) _) (pow_le_one₀ (norm_nonneg μ) hμ_le_one)
      _ = (k : ℝ) := by simp
  have hcs : ‖∑ i : Fin k, μ ^ (L_vec i) * vecPerp x i‖ ^ 2 ≤
      (k : ℝ) * (deltaParam c α M γ k * ((k : ℝ) * ‖c₀‖ ^ 2)) := by
    have h1 : ‖∑ i : Fin k, μ ^ (L_vec i) * vecPerp x i‖ ≤
        ∑ i : Fin k, ‖μ ^ (L_vec i)‖ * ‖vecPerp x i‖ :=
      (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
    calc ‖∑ i : Fin k, μ ^ (L_vec i) * vecPerp x i‖ ^ 2
        ≤ (∑ i : Fin k, ‖μ ^ (L_vec i)‖ * ‖vecPerp x i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ i : Fin k, ‖μ ^ (L_vec i)‖ ^ 2) * (∑ i : Fin k, ‖vecPerp x i‖ ^ 2) :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (k : ℝ) * (deltaParam c α M γ k * ((k : ℝ) * ‖c₀‖ ^ 2)) := by
          rw [← hpar_norm]
          exact mul_le_mul hsum_pow_le_k hperp_le
            (sum_nonneg fun i _ ↦ sq_nonneg _) (by positivity)
  have hnorm_lhs : ‖(k : ℂ) * c₀ * (1 - arcPoly L_vec μ)‖ ^ 2 =
      (k : ℝ) ^ 2 * ‖c₀‖ ^ 2 * ‖1 - arcPoly L_vec μ‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]; ring
  have hsq_le : ‖1 - arcPoly L_vec μ‖ ^ 2 ≤ deltaParam c α M γ k := by
    have hmul : ‖1 - arcPoly L_vec μ‖ ^ 2 * ((k : ℝ) ^ 2 * ‖c₀‖ ^ 2) ≤
        deltaParam c α M γ k * ((k : ℝ) ^ 2 * ‖c₀‖ ^ 2) := by
      linarith [congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hpoly_rel, hnorm_lhs, hcs]
    exact le_of_mul_le_mul_right hmul (by positivity)
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Real-part consequence $1 - \mathrm{Re}(P(\mu)) \le \sqrt{\delta_k}$ for any nonzero solution of
$C A x = D(\mu) x$ with $\mu \in R_\gamma$ under $S(M)$. -/
theorem exists_one_sub_re_arcPoly_le_sqrt_deltaParam {c α M γ : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hM : 1 < M) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ forbiddenRegion L k γ →
      (∃ x : Fin k → ℂ, x ≠ 0 ∧
        ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x) →
      1 - (arcPoly L_vec μ).re ≤ Real.sqrt (deltaParam c α M γ k) := by
  obtain ⟨k₀, hk₀⟩ := exists_norm_one_sub_arcPoly_le_sqrt_deltaParam hc hα hM hγ
  refine ⟨k₀, fun k hk L hL A hA L_vec hL_vec μ hμ hsol ↦ ?_⟩
  have hre : 1 - (arcPoly L_vec μ).re ≤ ‖1 - arcPoly L_vec μ‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - arcPoly L_vec μ)
  exact hre.trans (hk₀ hk hL hA hL_vec hμ hsol)

/-- Spectrum-level normalized trace polynomial bound: under $L_i \ge 1$,
$L_{\mathrm{vec}} \in S(M)$, and $A \in \mathcal{A}_{c,\alpha}$, any eigenvalue $\mu \in R_\gamma$
of `reconnectedArcsMatrix A L_vec` satisfies $\|1 - P(\mu)\| \le \sqrt{\delta_k}$ for $k \ge k_0$.
-/
theorem exists_norm_one_sub_arcPoly_le_sqrt_deltaParam_of_mem_spectrum {c α M γ : ℝ} (hc : 0 < c)
    (hα : 0 ≤ α) (hM : 1 < M) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      ∀ ⦃L_vec : Fin k → ℕ⦄, (∀ i : Fin k, 1 ≤ L_vec i) → L_vec ∈ boundedArcEvent k M L →
      ∀ ⦃μ : ℂ⦄, μ ∈ forbiddenRegion L k γ →
      μ ∈ spectrum ℂ ((reconnectedArcsMatrix A L_vec).map Complex.ofReal) →
      ‖1 - arcPoly L_vec μ‖ ≤ Real.sqrt (deltaParam c α M γ k) := by
  obtain ⟨k₀, hk₀⟩ := exists_norm_one_sub_arcPoly_le_sqrt_deltaParam hc hα hM hγ
  refine ⟨k₀, fun k hk L hL A hA L_vec hL_pos hL_vec μ hμ hspec ↦ ?_⟩
  exact hk₀ hk hL hA hL_vec hμ ((mem_spectrum_reconnectedArcsMatrix_iff hL_pos A μ).mp hspec)

end Papers.arxiv_2307_09949
