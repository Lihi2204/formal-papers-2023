module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v1),
   https://arxiv.org/abs/2301.04935v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.DavisStronglyConvexBounds
public import Papers.arxiv_2301_04935.Model
public import Papers.arxiv_2301_04935.Stochastic

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strongly Convex Model-Based Suboptimality Rate for `ProxSPS`

Expected composite suboptimality rate for stochastic proximal Polyak step-size iterates in the
convex sample-loss and strongly convex regularizer regime:

* Under convex continuous sample losses with samplewise lower bounds `HasLowerBound fLoss C` and
  Clarke subgradients bounded in `L²(P)` on `U`, a `lam`-strongly convex regularizer `φ` with
  `0 < lam` and `{y | φ y ≠ ⊤} ⊆ U`, independent `P`-distributed samples `S k`, a composite
  minimizer `xStar` of `TauCeti.compositeObj f φ` on `{y | φ y ≠ ⊤}`, and decaying step sizes
  `α k = 2 / (lam * (k + 1))`, the weighted average iterate
  `xBar = (2 / ((K + 1) * (K + 2) - 2)) • ∑ k ∈ Finset.Icc 1 K, (k + 1) • xSeq k` satisfies
  `E[TauCeti.compositeObj f φ xBar - TauCeti.compositeObj f φ xStar] ≤
    (lam / (K + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 + 8 * E[G_S ^ 2] / (lam * (K + 1))`
  for every `1 ≤ K` and `x₀ ∈ U`.
* Proved directly from the one-step proximal recursion and strong convexity of
  `TauCeti.compositeObj f φ` via weighted `θ = 1` inductive `O(1 / k)` distance decay, a shifted
  summation-by-parts decomposition at `θ = 3 / 4`, and midpoint series bounds.

## Main declarations

* `Papers.arxiv_2301_04935.stronglyConvex_proxSPS_rate`
* `Papers.arxiv_2301_04935.stronglyConvex_proxSPS_rate_zeroWeak`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v1`: Section 4.3.1, `Corollary ((Strongly) convex case)` (establishing the
model-based strongly convex composite suboptimality rate directly from the `ProxSPS` recursion on
`TauCeti.compositeObj`).

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

section StronglyConvexRate

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma endpoint_ineq_K2 :
    (49 / 8 : ℝ) * (2 + 3 / 2) / 10 +
      (1 / 16 : ℝ) * (2 + 9 / 20) ^ 2 * 9 / 10 +
      (1 / 8 : ℝ) * 3 / (2 * 4 * 5) +
      (1 / 2 : ℝ) * (9 / 5) / 10 ≤ 8 / 3 := by
  norm_num

private lemma endpoint_ineq_K3 :
    (49 / 8 : ℝ) * (3 + 11 / 6) / 18 +
      (1 / 16 : ℝ) * (2 + (9 / 20 + 13 / 50)) ^ 2 * 16 / 36 +
      (1 / 8 : ℝ) * 4 / (3 * 5 * 6) +
      (1 / 2 : ℝ) * (9 / 5 + 5 / 3) / 18 ≤ 8 / 4 := by
  norm_num

private lemma stronglyConvex_dimensionless_bound {K : ℕ} (hK2 : 2 ≤ K) (u0 uK : ℝ) :
    let H_K : ℝ := ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹
    let A_sum : ℝ := ∑ k ∈ Finset.Ico 1 K,
      Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)))
    let B_sum : ℝ := (9 / 5 : ℝ) + ∑ k ∈ Finset.Ico 2 K, Real.sqrt (8 / ((k : ℝ) + 1))
    (1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2 -
        (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2 +
        (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
        (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
          (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum) ≤
      (1 / ((K : ℝ) + 1) ^ 2) * u0 ^ 2 + 8 / ((K : ℝ) + 1) := by
  intro H_K A_sum B_sum
  have hK_pos : (0 : ℝ) < K := by positivity
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hquad_K : (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * (((K : ℝ) + 1) * uK) -
      (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2 ≤
      (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3)) := by
    have hKK3 : 0 < (K : ℝ) * ((K : ℝ) + 3) := by positivity
    have hKp12 : 0 < ((K : ℝ) + 1) * ((K : ℝ) + 2) := by positivity
    have hsq : 0 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) *
        (uK - 1 / (2 * ((K : ℝ) + 2))) ^ 2 := by positivity
    have hid : (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3)) -
        ((1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * (((K : ℝ) + 1) * uK) -
          (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2) =
        ((K : ℝ) + 1) * ((K : ℝ) + 2) * (uK - 1 / (2 * ((K : ℝ) + 2))) ^ 2 /
          (2 * (K : ℝ) * ((K : ℝ) + 3)) := by
      field_simp
      ring
    linarith [div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ) * ((K : ℝ) + 3)), hid]
  have hS0_eq : (1 / ((K : ℝ) + 1) ^ 2 - 1 / ((K : ℝ) * ((K : ℝ) + 3))) =
      ((K : ℝ) - 1) / ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 1) ^ 2) := by
    have h1 : (K : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (K : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  have hquad_0 : (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * ((2 + A_sum) * u0) -
      (1 / ((K : ℝ) + 1) ^ 2 - 1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2 ≤
      (1 / 16 : ℝ) * (2 + A_sum) ^ 2 * ((K : ℝ) + 1) ^ 2 /
        ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) := by
    let s₀ : ℝ := ((K : ℝ) - 1) / ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) + 1) ^ 2)
    have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
    have hsq : 0 ≤ s₀ * (u0 - (2 + A_sum) / (4 * (K : ℝ) * ((K : ℝ) + 3) * s₀)) ^ 2 := by
      positivity
    have hid : (1 / 16 : ℝ) * (2 + A_sum) ^ 2 * ((K : ℝ) + 1) ^ 2 /
          ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) -
        ((1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * ((2 + A_sum) * u0) - s₀ * u0 ^ 2) =
        s₀ * (u0 - (2 + A_sum) / (4 * (K : ℝ) * ((K : ℝ) + 3) * s₀)) ^ 2 := by
      dsimp only [s₀]
      have h1 : (K : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (K : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2, hK_pos.ne', hKm1_pos.ne']
      ring
    rw [hS0_eq]
    linarith
  have hdim_free :
      (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
        (1 / 16 : ℝ) * (2 + A_sum) ^ 2 * ((K : ℝ) + 1) ^ 2 /
          ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) +
        (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3)) +
        (1 / 2 : ℝ) * B_sum / ((K : ℝ) * ((K : ℝ) + 3)) ≤ 8 / ((K : ℝ) + 1) := by
    by_cases hK2_eq : K = 2
    · subst hK2_eq
      have hH2 : H_K = 3 / 2 := by
        dsimp only [H_K]
        norm_num [Finset.sum_range_succ]
      have hA2 : A_sum ≤ 9 / 20 := by
        dsimp only [A_sum]
        rw [show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton]
        have h1 : 24 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2) *
            (((1 : ℕ) : ℝ) + 3) * (((1 : ℕ) : ℝ) + 4)) = 1 / 5 := by norm_num
        rw [h1]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have hB2 : B_sum = 9 / 5 := by
        dsimp only [B_sum]
        simp
      have hA2_sq : (2 + A_sum) ^ 2 ≤ (2 + 9 / 20 : ℝ) ^ 2 := by
        have hAnn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        nlinarith
      rw [hH2, hB2]
      norm_num at hA2_sq ⊢
      linarith [hA2_sq, endpoint_ineq_K2]
    · by_cases hK3_eq : K = 3
      · subst hK3_eq
        have hH3 : H_K = 11 / 6 := by
          dsimp only [H_K]
          norm_num [Finset.sum_range_succ]
        have hA3 : A_sum ≤ 9 / 20 + 13 / 50 := by
          dsimp only [A_sum]
          rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
          have hs1 : Real.sqrt (1 / 5 : ℝ) ≤ 9 / 20 :=
            Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have hs2 : Real.sqrt (1 / 15 : ℝ) ≤ 13 / 50 :=
            Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have h1 : 24 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2) *
              (((1 : ℕ) : ℝ) + 3) * (((1 : ℕ) : ℝ) + 4)) = 1 / 5 := by norm_num
          have h2 : 24 / ((((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) + 2) *
              (((2 : ℕ) : ℝ) + 3) * (((2 : ℕ) : ℝ) + 4)) = 1 / 15 := by norm_num
          rw [h1, h2]
          linarith
        have hB3 : B_sum ≤ 9 / 5 + 5 / 3 := by
          dsimp only [B_sum]
          rw [show Finset.Ico 2 3 = {2} by rfl, Finset.sum_singleton]
          have hb2 : Real.sqrt (8 / (((2 : ℕ) : ℝ) + 1)) ≤ 5 / 3 :=
            Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          linarith
        have hAnn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hA3_sq : (2 + A_sum) ^ 2 ≤ (2 + (9 / 20 + 13 / 50) : ℝ) ^ 2 := by nlinarith
        rw [hH3]
        norm_num at hB3 hA3_sq ⊢
        linarith [hB3, hA3_sq, endpoint_ineq_K3]
      · have hK4 : 4 ≤ K := by omega
        have hH_le : H_K ≤ 67 / 100 + (1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1) :=
          sum_inv_succ_midpoint_le (by omega)
        have hA_le : A_sum ≤ 87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)) :=
          sum_sqrt_twentyfour_div_quad_le (by omega)
        have hB_le : B_sum ≤ 4 * Real.sqrt (2 * (K : ℝ) + 1) - 714 / 100 := by
          have ht := sum_sqrt_eight_div_succ_le (K := K) (by omega)
          dsimp only [B_sum]
          linarith
        have hAnn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hA_ub_nn : 0 ≤ 87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)) := by
          have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK4
          have hlt : 49 / (2 * (5 * (K : ℝ) + 9)) ≤ 87 / 50 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          linarith
        have hA_sq : (2 + A_sum) ^ 2 ≤
            (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 := by
          nlinarith
        have hKK3 : 0 < (K : ℝ) * ((K : ℝ) + 3) := by positivity
        have hm1 : (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) ≤
            (49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1))) /
              ((K : ℝ) * ((K : ℝ) + 3)) := by gcongr
        have hm2 : (1 / 16 : ℝ) * (2 + A_sum) ^ 2 * ((K : ℝ) + 1) ^ 2 /
              ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) ≤
            (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
                ((K : ℝ) + 1) ^ 2 / ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq (by norm_num))
              (sq_nonneg _)) (by positivity)
        have hm3 : (1 / 2 : ℝ) * B_sum / ((K : ℝ) * ((K : ℝ) + 3)) ≤
            (1 / 2 : ℝ) * (4 * Real.sqrt (2 * (K : ℝ) + 1) - 714 / 100) /
              ((K : ℝ) * ((K : ℝ) + 3)) := by gcongr
        have hsum_ub :
            (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
              (1 / 16 : ℝ) * (2 + A_sum) ^ 2 * ((K : ℝ) + 1) ^ 2 /
                ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) +
              (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3)) +
              (1 / 2 : ℝ) * B_sum / ((K : ℝ) * ((K : ℝ) + 3)) ≤
            (49 / 8 : ℝ) * ((K : ℝ) + (67 / 100 + (1 / 2 : ℝ) * Real.sqrt (2 * (K : ℝ) + 1))) /
                ((K : ℝ) * ((K : ℝ) + 3)) +
              (1 / 16 : ℝ) * (2 + (87 / 50 - 49 / (2 * (5 * (K : ℝ) + 9)))) ^ 2 *
                  ((K : ℝ) + 1) ^ 2 / ((K : ℝ) * ((K : ℝ) + 3) * ((K : ℝ) - 1)) +
              (1 / 8 : ℝ) * ((K : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 2) * ((K : ℝ) + 3)) +
              (1 / 2 : ℝ) * (4 * Real.sqrt (2 * (K : ℝ) + 1) - 714 / 100) /
                ((K : ℝ) * ((K : ℝ) + 3)) := by
          linarith [hm1, hm2, hm3]
        exact hsum_ub.trans (endpoint_ineq_ge_four hK4)
  have hrew :
      (1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2 -
          (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2 +
          (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
          (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
            (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum) -
          (1 / ((K : ℝ) + 1) ^ 2) * u0 ^ 2 =
        ((1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * (((K : ℝ) + 1) * uK) -
          (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2) +
        ((1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) * ((2 + A_sum) * u0) -
          (1 / ((K : ℝ) + 1) ^ 2 - 1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2) +
        (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
        (1 / 2 : ℝ) * B_sum / ((K : ℝ) * ((K : ℝ) + 3)) := by
    have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hK3 : (K : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  linarith [hrew, hquad_K, hquad_0, hdim_free]

private lemma stronglyConvex_hrhs_eq (K_r H_K A_sum B_sum u0 uK : ℝ)
    (hK0 : K_r ≠ 0) (hKK3 : K_r + 3 ≠ 0) :
    (1 / (2 * K_r * (K_r + 3))) *
        (2 * u0 ^ 2 - (K_r + 1) * (K_r + 2) * uK ^ 2 + (49 / 4 : ℝ) * (K_r + H_K) +
          ((K_r + 1) * uK + (2 + A_sum) * u0 + B_sum)) =
      (1 / (K_r * (K_r + 3))) * u0 ^ 2 -
        ((K_r + 1) * (K_r + 2) / (2 * K_r * (K_r + 3))) * uK ^ 2 +
        (49 / 8 : ℝ) * (K_r + H_K) / (K_r * (K_r + 3)) +
        (1 / (2 * K_r * (K_r + 3))) * ((K_r + 1) * uK + (2 + A_sum) * u0 + B_sum) := by
  field_simp
  ring

private lemma stronglyConvex_weighted_recursion {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) (hlam : 0 < lam)
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hdom_sub : {y : E | φ y ≠ ⊤} ⊆ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ}
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hgSel : ∀ s, ∀ x ∈ U, gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    {f : E → ℝ} (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgSel_meas : Measurable (Function.uncurry gSel))
    (hC_meas : Measurable C)
    {S : ℕ → Ω → 𝒮} (hS_meas : ∀ k, Measurable (S k))
    (hS_law : ∀ k, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    {α : ℕ → ℝ} (hα_eq : ∀ k : ℕ, α k = 2 / (lam * ((k : ℝ) + 1)))
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k
    (∀ k : ℕ, Integrable (fun ω ↦ ‖xSeq k ω - xStar‖ ^ 2) μ) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ f (xSeq k ω) - f xStar) μ) ∧
      (∀ j : ℕ, Integrable
        (fun ω ↦ TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
          TauCeti.compositeObj f φ xStar) μ) ∧
      (∀ (th : ℝ), 0 ≤ th → ∀ j : ℕ,
        ((j : ℝ) + 2) * ((j : ℝ) + 3) * (∫ ω, ‖xSeq (j + 1) ω - xStar‖ ^ 2 ∂μ) -
            ((j : ℝ) + 1) * ((j : ℝ) + 2) * (∫ ω, ‖xSeq j ω - xStar‖ ^ 2 ∂μ) +
            (4 / lam) * ((j : ℝ) + 2) *
              (∫ ω, (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
                TauCeti.compositeObj f φ xStar) ∂μ) ≤
          (4 * (1 + th) ^ 2 * G_const ^ 2 / lam ^ 2) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) +
            (4 * (1 - th) / lam) * ((j : ℝ) + 2) *
              ((∫ ω, (f (xSeq (j + 1) ω) - f xStar) ∂μ) -
                (∫ ω, (f (xSeq j ω) - f xStar) ∂μ))) := by
  intro G_const xSeq
  have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
  have hG2_int_nn : 0 ≤ ∫ s, G s ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_const_sq : G_const ^ 2 = ∫ s, G s ^ 2 ∂P := Real.sq_sqrt hG2_int_nn
  have hG_int : Integrable G P := by
    have hGm : AEStronglyMeasurable G P := by
      have heq : G = fun s ↦ Real.sqrt (G s ^ 2) :=
        funext fun s ↦ (Real.sqrt_sq (hG_bd.1 s)).symm
      rw [heq]
      exact (Real.continuous_sqrt.measurable.comp_aemeasurable
        hG2_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact integrable_of_integrable_sq P hGm hG2_int
  have hG_mean : ∫ s, G s ∂P ≤ G_const := by
    have hGm : AEStronglyMeasurable G P := hG_int.aestronglyMeasurable
    exact integral_le_sqrt_integral_sq P hGm hG2_int
  have hxStar_U : xStar ∈ U := hdom_sub hxStar_dom
  have hf_cont : Continuous f :=
    continuous_expectedLoss_convex_of_boundedSubgrad hU_open hU_conv hxStar_U hfLoss_cont
      hfLoss_conv hG_bd hG2_int hfLoss_int hf_eq
  have hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖ := by
    intro x hx y hy
    have hwc : ∀ s w, w ∈ U →
        VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ fLoss z s) w := fun s w _ ↦
      ((NonsmoothOptimization.isWeaklyConvex_iff (ρ := 0)).2
        (by simpa using hfLoss_conv s)).isLocallyLipschitzAt (hfLoss_cont s) w
    have hlip := abs_integral_fLoss_sub_le P hU_conv hG_bd hwc
      hx hy (hfLoss_int x) (hfLoss_int y) hG_int
    rw [← hf_eq x, ← hf_eq y] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right hG_mean (norm_nonneg _))
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by rw [hα_eq k]; positivity
  have hxSeq_mem_U : ∀ k ω, xSeq k ω ∈ U := fun k ω ↦ by
    cases k with
    | zero => simpa [xSeq, proxSPSIter_zero] using hx₀
    | succ k =>
      apply hdom_sub
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos k) (xSeq k ω) (S k ω)
  have hxSeq_meas : ∀ k, Measurable (xSeq k) := fun k ↦
    measurable_proxSPSIter hφ hα_pos hfLoss_meas hgSel_meas hC_meas x₀ hS_meas k
  have hxSeq_indep : ∀ k, ProbabilityTheory.IndepFun (xSeq k) (S k) μ := fun k ↦
    indepFun_proxSPSIter_sample hφ hα_pos hfLoss_meas hgSel_meas hC_meas x₀ hS_meas hS_indep k
  have hxSeq_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖xSeq k ω - xStar‖ ^ 2) μ := by
    intro k
    induction k with
    | zero =>
      simp [xSeq, proxSPSIter_zero]
    | succ k ih =>
      have hG2_ω := integrable_and_integral_const_of_hasLaw (hS_meas k) (hS_law k) hG2_int
      have hfStar_ω := integrable_and_integral_const_of_hasLaw (hS_meas k) (hS_law k)
        (hfLoss_int xStar)
      have hf_x_int : Integrable (fun ω ↦ f (xSeq k ω)) μ := by
        have hbd : ∀ ω : Ω, ‖f (xSeq k ω)‖ ≤ (|f xStar| + G_const) +
            G_const * ‖xSeq k ω - xStar‖ ^ 2 := fun ω ↦ by
          have hlip := hf_lip (xSeq k ω) (hxSeq_mem_U k ω) xStar hxStar_U
          have hnorm : ‖xSeq k ω - xStar‖ ≤ 1 + ‖xSeq k ω - xStar‖ ^ 2 := by
            nlinarith [norm_nonneg (xSeq k ω - xStar), sq_nonneg (‖xSeq k ω - xStar‖ - 1)]
          rw [Real.norm_eq_abs]
          calc |f (xSeq k ω)| = |f xStar + (f (xSeq k ω) - f xStar)| := by ring_nf
            _ ≤ |f xStar| + |f (xSeq k ω) - f xStar| := abs_add_le _ _
            _ ≤ |f xStar| + G_const * ‖xSeq k ω - xStar‖ := by gcongr
            _ ≤ |f xStar| + G_const * (1 + ‖xSeq k ω - xStar‖ ^ 2) := by gcongr
            _ = _ := by ring
        refine ((integrable_const (|f xStar| + G_const)).add (ih.const_mul G_const)).mono'
          (hf_cont.measurable.comp (hxSeq_meas k)).aestronglyMeasurable
          (ae_of_all μ hbd)
      have hfLoss_x_ω := integrable_and_integral_fLoss_of_indepFun hU_open hU_conv hfLoss_cont
        hfLoss_conv hG_bd hG2_int hfLoss_int hf_eq hfLoss_meas hxStar_U (hxSeq_meas k)
        (hS_law k) (hxSeq_indep k) (hxSeq_mem_U k) ih
      have hmeas_succ : Measurable (fun ω ↦ ‖xSeq (k + 1) ω - xStar‖ ^ 2) :=
        ((hxSeq_meas (k + 1)).sub measurable_const).norm.pow_const 2
      have hpt : ∀ ω : Ω, ‖xSeq (k + 1) ω - xStar‖ ^ 2 ≤
          ‖xSeq k ω - xStar‖ ^ 2 + 2 * α k ^ 2 * (G (S k ω) ^ 2 + G_const ^ 2) +
            2 * α k * (fLoss xStar (S k ω) - f xStar + f (xSeq k ω) -
              fLoss (xSeq k ω) (S k ω)) := fun ω ↦ by
        have hxNextU : proxSPSNext fLoss gSel C φ (α k) (xSeq k ω) (S k ω) ∈ U := by
          have hmem := hxSeq_mem_U (k + 1) ω
          dsimp only [xSeq] at hmem
          rwa [proxSPSIter_succ] at hmem
        dsimp only [xSeq]
        rw [proxSPSIter_succ]
        exact proxSPSNext_convex_dist_integrability_bound hφ hC_lb hfLoss_cont hfLoss_conv hG_bd
          hf_lip hxStar_dom hxStar_min (hα_pos k) (hxSeq_mem_U k ω) (S k ω)
          (hgSel (S k ω) _ (hxSeq_mem_U k ω)) hxNextU
      have hrhs_int : Integrable (fun ω ↦
          ‖xSeq k ω - xStar‖ ^ 2 + 2 * α k ^ 2 * (G (S k ω) ^ 2 + G_const ^ 2) +
            2 * α k * (fLoss xStar (S k ω) - f xStar + f (xSeq k ω) -
              fLoss (xSeq k ω) (S k ω))) μ :=
        (ih.add ((hG2_ω.1.add (integrable_const (G_const ^ 2))).const_mul (2 * α k ^ 2))).add
          ((((hfStar_ω.1.sub (integrable_const (f xStar))).add hf_x_int).sub
            hfLoss_x_ω.1).const_mul (2 * α k))
      refine hrhs_int.mono' hmeas_succ.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω
  have hf_diff_int : ∀ k : ℕ, Integrable (fun ω ↦ f (xSeq k ω) - f xStar) μ := fun k ↦ by
    have hbd : ∀ ω : Ω, ‖f (xSeq k ω) - f xStar‖ ≤ G_const + G_const * ‖xSeq k ω - xStar‖ ^ 2 :=
        fun ω ↦ by
      have hlip := hf_lip (xSeq k ω) (hxSeq_mem_U k ω) xStar hxStar_U
      have hnorm : ‖xSeq k ω - xStar‖ ≤ 1 + ‖xSeq k ω - xStar‖ ^ 2 := by
        nlinarith [norm_nonneg (xSeq k ω - xStar), sq_nonneg (‖xSeq k ω - xStar‖ - 1)]
      rw [Real.norm_eq_abs]
      calc |f (xSeq k ω) - f xStar| ≤ G_const * ‖xSeq k ω - xStar‖ := hlip
        _ ≤ G_const * (1 + ‖xSeq k ω - xStar‖ ^ 2) := by gcongr
        _ = G_const + G_const * ‖xSeq k ω - xStar‖ ^ 2 := by ring
    refine ((integrable_const G_const).add ((hxSeq_sq_int k).const_mul G_const)).mono'
      ((hf_cont.measurable.comp (hxSeq_meas k)).sub measurable_const).aestronglyMeasurable
      (ae_of_all μ hbd)
  have hf_x_int_all : ∀ k : ℕ, Integrable (fun ω ↦ f (xSeq k ω)) μ := fun k ↦ by
    have heq : (fun ω ↦ f (xSeq k ω)) = fun ω ↦ (f (xSeq k ω) - f xStar) + f xStar :=
      funext fun ω ↦ by ring
    rw [heq]
    exact (hf_diff_int k).add (integrable_const _)
  have hfLoss_x_all : ∀ k : ℕ,
      Integrable (fun ω ↦ fLoss (xSeq k ω) (S k ω)) μ ∧
        ∫ ω, fLoss (xSeq k ω) (S k ω) ∂μ = ∫ ω, f (xSeq k ω) ∂μ := fun k ↦
    integrable_and_integral_fLoss_of_indepFun hU_open hU_conv hfLoss_cont
      hfLoss_conv hG_bd hG2_int hfLoss_int hf_eq hfLoss_meas hxStar_U (hxSeq_meas k)
      (hS_law k) (hxSeq_indep k) (hxSeq_mem_U k) (hxSeq_sq_int k)
  have hG2_ω_all : ∀ k : ℕ,
      Integrable (fun ω ↦ G (S k ω) ^ 2) μ ∧
        ∫ ω, G (S k ω) ^ 2 ∂μ = ∫ s, G s ^ 2 ∂P := fun k ↦
    integrable_and_integral_const_of_hasLaw (hS_meas k) (hS_law k) hG2_int
  have hfStar_ω_all : ∀ k : ℕ,
      Integrable (fun ω ↦ fLoss xStar (S k ω)) μ ∧
        ∫ ω, fLoss xStar (S k ω) ∂μ = ∫ s, fLoss xStar s ∂P := fun k ↦
    integrable_and_integral_const_of_hasLaw (hS_meas k) (hS_law k) (hfLoss_int xStar)
  have hcomp_meas : Measurable (TauCeti.compositeObj f φ) :=
    measurable_compositeReal_of_continuous hf_cont hφ
  have hcomp_int : ∀ j : ℕ, Integrable
      (fun ω ↦ TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
        TauCeti.compositeObj f φ xStar) μ := fun j ↦ by
    have hrhs_int : Integrable (fun ω ↦
        (2 * α j)⁻¹ * (‖xSeq j ω - xStar‖ ^ 2 + 2 * α j ^ 2 * (G (S j ω) ^ 2 + G_const ^ 2) +
          2 * α j * (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
            fLoss (xSeq j ω) (S j ω)))) μ :=
      ((hxSeq_sq_int j).add (((hG2_ω_all j).1.add (integrable_const (G_const ^ 2))).const_mul
        (2 * α j ^ 2))).add (((((hfStar_ω_all j).1.sub (integrable_const (f xStar))).add
          (hf_x_int_all j)).sub (hfLoss_x_all j).1).const_mul (2 * α j)) |>.const_mul
        (2 * α j)⁻¹
    have hmeas : Measurable
        (fun ω ↦ TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
          TauCeti.compositeObj f φ xStar) :=
      (hcomp_meas.comp (hxSeq_meas (j + 1))).sub measurable_const
    refine hrhs_int.mono' hmeas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    have hxNext_top : φ (xSeq (j + 1) ω) ≠ ⊤ := by
      dsimp only [xSeq]
      rw [proxSPSIter_succ]
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos j) (xSeq j ω) (S j ω)
    have hnn : 0 ≤ TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
        TauCeti.compositeObj f φ xStar :=
      sub_nonneg.2 (hxStar_min hxNext_top)
    rw [Real.norm_of_nonneg hnn]
    have hxNextU : proxSPSNext fLoss gSel C φ (α j) (xSeq j ω) (S j ω) ∈ U := by
      have hmem := hxSeq_mem_U (j + 1) ω
      dsimp only [xSeq] at hmem
      rwa [proxSPSIter_succ] at hmem
    have hpt := proxSPSNext_convex_obj_integrability_bound hφ hC_lb hfLoss_cont hfLoss_conv hG_bd
      hf_lip hxStar_dom (hα_pos j) (hxSeq_mem_U j ω) (S j ω)
      (hgSel (S j ω) _ (hxSeq_mem_U j ω)) hxNextU
    change 2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
        TauCeti.compositeObj f φ xStar) ≤ _ at hpt
    have h2α_pos : 0 < 2 * α j := by linarith [hα_pos j]
    exact (le_inv_mul_iff₀ h2α_pos).2 hpt
  refine ⟨hxSeq_sq_int, hf_diff_int, hcomp_int, fun th hth0 j ↦ ?_⟩
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ
  let ψ_gap : ℕ → ℝ := fun j ↦
    ∫ ω, (TauCeti.compositeObj f φ (xSeq (j + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ
  let f_gap : ℕ → ℝ := fun k ↦ ∫ ω, (f (xSeq k ω) - f xStar) ∂μ
  have hrec_split : (1 + α j * lam) * Δ (j + 1) ≤
      Δ j - 2 * α j * ψ_gap j + (1 + th) ^ 2 * α j ^ 2 * G_const ^ 2 +
        2 * (1 - th) * α j * (f_gap (j + 1) - f_gap j) := by
    have hG_ω := integrable_and_integral_const_of_hasLaw (hS_meas j) (hS_law j) hG_int
    have hGsq_int : Integrable (fun ω ↦ (G (S j ω) + th * G_const) ^ 2) μ := by
      have heq : (fun ω ↦ (G (S j ω) + th * G_const) ^ 2) =
          fun ω ↦ G (S j ω) ^ 2 + (2 * th * G_const) * G (S j ω) + (th * G_const) ^ 2 :=
        funext fun ω ↦ by ring
      rw [heq]
      exact ((hG2_ω_all j).1.add (hG_ω.1.const_mul _)).add (integrable_const _)
    have hGsq_eq : ∫ ω, (G (S j ω) + th * G_const) ^ 2 ∂μ ≤ (1 + th) ^ 2 * G_const ^ 2 := by
      have heq : (fun ω ↦ (G (S j ω) + th * G_const) ^ 2) =
          fun ω ↦ G (S j ω) ^ 2 + (2 * th * G_const) * G (S j ω) + (th * G_const) ^ 2 :=
        funext fun ω ↦ by ring
      have hG12_int : Integrable
          (fun ω ↦ G (S j ω) ^ 2 + (2 * th * G_const) * G (S j ω)) μ :=
        (hG2_ω_all j).1.add (hG_ω.1.const_mul _)
      rw [heq, integral_add hG12_int (integrable_const _),
        integral_add (hG2_ω_all j).1 (hG_ω.1.const_mul _), integral_const_mul,
        (hG2_ω_all j).2, hG_ω.2, ← hG_const_sq]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
      have hcross : 2 * th * G_const * ∫ s, G s ∂P ≤ 2 * th * G_const * G_const :=
        mul_le_mul_of_nonneg_left hG_mean (by positivity)
      nlinarith
    have hnoise_eq : ∫ ω, (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
        fLoss (xSeq j ω) (S j ω)) ∂μ = 0 := by
      have h1 : Integrable (fun ω ↦ fLoss xStar (S j ω) - f xStar) μ :=
        (hfStar_ω_all j).1.sub (integrable_const (f xStar))
      have h2 : Integrable (fun ω ↦ f (xSeq j ω) - fLoss (xSeq j ω) (S j ω)) μ :=
        (hf_x_int_all j).sub (hfLoss_x_all j).1
      have heq : (fun ω ↦ fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
          fLoss (xSeq j ω) (S j ω)) =
          fun ω ↦ (fLoss xStar (S j ω) - f xStar) + (f (xSeq j ω) - fLoss (xSeq j ω) (S j ω)) :=
        funext fun ω ↦ by ring
      rw [heq, integral_add h1 h2, integral_sub (hfStar_ω_all j).1 (integrable_const (f xStar)),
        integral_sub (hf_x_int_all j) (hfLoss_x_all j).1, (hfStar_ω_all j).2,
        (hfLoss_x_all j).2, ← hf_eq xStar]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
      ring
    have hlhs_int : Integrable (fun ω ↦ (1 + α j * lam) * ‖xSeq (j + 1) ω - xStar‖ ^ 2) μ :=
      (hxSeq_sq_int (j + 1)).const_mul _
    have hrhs_int : Integrable (fun ω ↦
        ‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar) +
          α j ^ 2 * (G (S j ω) + th * G_const) ^ 2 +
          2 * α j * (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
            fLoss (xSeq j ω) (S j ω)) +
          2 * (1 - th) * α j * ((f (xSeq (j + 1) ω) - f xStar) -
            (f (xSeq j ω) - f xStar))) μ :=
      ((((hxSeq_sq_int j).sub ((hcomp_int j).const_mul (2 * α j))).add
        (hGsq_int.const_mul (α j ^ 2))).add
        (((((hfStar_ω_all j).1.sub (integrable_const (f xStar))).add (hf_x_int_all j)).sub
          (hfLoss_x_all j).1).const_mul (2 * α j))).add
        (((hf_diff_int (j + 1)).sub (hf_diff_int j)).const_mul (2 * (1 - th) * α j))
    have hpt : ∀ ω : Ω, (1 + α j * lam) * ‖xSeq (j + 1) ω - xStar‖ ^ 2 ≤
        ‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar) +
          α j ^ 2 * (G (S j ω) + th * G_const) ^ 2 +
          2 * α j * (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
            fLoss (xSeq j ω) (S j ω)) +
          2 * (1 - th) * α j * ((f (xSeq (j + 1) ω) - f xStar) -
            (f (xSeq j ω) - f xStar)) := fun ω ↦ by
      have hxNextU : proxSPSNext fLoss gSel C φ (α j) (xSeq j ω) (S j ω) ∈ U := by
        have hmem := hxSeq_mem_U (j + 1) ω
        dsimp only [xSeq] at hmem
        rwa [proxSPSIter_succ] at hmem
      dsimp only [xSeq]
      rw [proxSPSIter_succ]
      exact proxSPSNext_convex_pointwise_step hφ hC_lb hfLoss_cont hfLoss_conv hG_bd hf_lip
        hxStar_dom (hα_pos j) hth0 (hxSeq_mem_U j ω) (S j ω)
        (hgSel (S j ω) _ (hxSeq_mem_U j ω)) hxNextU
    have hm := integral_mono hlhs_int hrhs_int hpt
    have h1 := integral_const_mul (μ := μ) (1 + α j * lam) (fun ω ↦ ‖xSeq (j + 1) ω - xStar‖ ^ 2)
    have hA : Integrable (fun ω ↦
        ‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar)) μ :=
      (hxSeq_sq_int j).sub ((hcomp_int j).const_mul (2 * α j))
    have hB : Integrable (fun ω ↦
        ‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar) +
          α j ^ 2 * (G (S j ω) + th * G_const) ^ 2) μ :=
      hA.add (hGsq_int.const_mul (α j ^ 2))
    have hC1 : Integrable (fun ω ↦ fLoss xStar (S j ω) - f xStar + f (xSeq j ω)) μ :=
      ((hfStar_ω_all j).1.sub (integrable_const (f xStar))).add (hf_x_int_all j)
    have hC0 : Integrable (fun ω ↦
        fLoss xStar (S j ω) - f xStar + f (xSeq j ω) - fLoss (xSeq j ω) (S j ω)) μ :=
      hC1.sub (hfLoss_x_all j).1
    have hC : Integrable (fun ω ↦ 2 * α j *
        (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) - fLoss (xSeq j ω) (S j ω))) μ :=
      hC0.const_mul (2 * α j)
    have hBC : Integrable (fun ω ↦
        ‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar) +
          α j ^ 2 * (G (S j ω) + th * G_const) ^ 2 +
          2 * α j * (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
            fLoss (xSeq j ω) (S j ω))) μ :=
      hB.add hC
    have hD : Integrable (fun ω ↦ 2 * (1 - th) * α j *
        ((f (xSeq (j + 1) ω) - f xStar) - (f (xSeq j ω) - f xStar))) μ :=
      ((hf_diff_int (j + 1)).sub (hf_diff_int j)).const_mul (2 * (1 - th) * α j)
    have h2 : ∫ ω, (‖xSeq j ω - xStar‖ ^ 2 -
          2 * α j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
            TauCeti.compositeObj f φ xStar) +
          α j ^ 2 * (G (S j ω) + th * G_const) ^ 2 +
          2 * α j * (fLoss xStar (S j ω) - f xStar + f (xSeq j ω) -
            fLoss (xSeq j ω) (S j ω)) +
          2 * (1 - th) * α j * ((f (xSeq (j + 1) ω) - f xStar) -
            (f (xSeq j ω) - f xStar))) ∂μ =
        Δ j - 2 * α j * ψ_gap j +
          α j ^ 2 * ∫ ω, (G (S j ω) + th * G_const) ^ 2 ∂μ +
          2 * (1 - th) * α j * (f_gap (j + 1) - f_gap j) := by
      rw [integral_add hBC hD, integral_add hB hC, integral_add hA (hGsq_int.const_mul _),
        integral_sub (hxSeq_sq_int j) ((hcomp_int j).const_mul (2 * α j)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub (hf_diff_int (j + 1)) (hf_diff_int j), hnoise_eq, mul_zero, add_zero]
    rw [h1, h2] at hm
    have hG_mul : α j ^ 2 * ∫ ω, (G (S j ω) + th * G_const) ^ 2 ∂μ ≤
        (1 + th) ^ 2 * α j ^ 2 * G_const ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left hGsq_eq (sq_nonneg (α j))
      linarith
    have hrec1 : (1 + α j * lam) * Δ (j + 1) ≤
        Δ j - 2 * α j * ψ_gap j + (1 + th) ^ 2 * α j ^ 2 * G_const ^ 2 +
          2 * (1 - th) * α j * (f_gap (j + 1) - f_gap j) := by
      linarith
    exact hrec1
  have hw_nn : 0 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrec_split hw_nn
  have hαj := hα_eq j
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hlhs_eq : ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((1 + α j * lam) * Δ (j + 1)) =
      ((j : ℝ) + 2) * ((j : ℝ) + 3) * Δ (j + 1) := by
    rw [hαj]; field_simp; ring
  have hrhs_eq :
      ((j : ℝ) + 1) * ((j : ℝ) + 2) *
          (Δ j - 2 * α j * ψ_gap j + (1 + th) ^ 2 * α j ^ 2 * G_const ^ 2 +
            2 * (1 - th) * α j * (f_gap (j + 1) - f_gap j)) =
        ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j - (4 / lam) * ((j : ℝ) + 2) * ψ_gap j +
          (4 * (1 + th) ^ 2 * G_const ^ 2 / lam ^ 2) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) +
          (4 * (1 - th) / lam) * ((j : ℝ) + 2) * (f_gap (j + 1) - f_gap j) := by
    rw [hαj]; field_simp; ring
  rw [hlhs_eq, hrhs_eq] at hmul
  dsimp only [Δ, ψ_gap, f_gap] at hmul
  linarith

/-- Expected composite suboptimality bound for `proxSPSIter` with convex sample losses and a
`lam`-strongly convex regularizer (`0 < lam`): for step sizes `α k = 2 / (lam * (k + 1))`, any
initial point `x₀ ∈ U`, any horizon `1 ≤ K`, and any minimizer `xStar` of
`TauCeti.compositeObj f φ` on `{y | φ y ≠ ⊤}`, the weighted average iterate
`xBar ω = (2 / ((K + 1) * (K + 2) - 2)) • ∑ k ∈ Finset.Icc 1 K, (k + 1) • xSeq k ω` has integrable
suboptimality gap satisfying
`∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
  (lam / (K + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 + 8 * G_const ^ 2 / (lam * (K + 1))`,
where `G_const = Real.sqrt (∫ s, G s ^ 2 ∂P)`. -/
theorem stronglyConvex_proxSPS_rate {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) (hlam : 0 < lam)
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hdom_sub : {y : E | φ y ≠ ⊤} ⊆ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ}
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_conv : ∀ s, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hgSel : ∀ s, ∀ x ∈ U, gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    {f : E → ℝ} (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgSel_meas : Measurable (Function.uncurry gSel))
    (hC_meas : Measurable C)
    {S : ℕ → Ω → 𝒮} (hS_meas : ∀ k, Measurable (S k))
    (hS_law : ∀ k, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    {α : ℕ → ℝ} (hα_eq : ∀ k : ℕ, α k = 2 / (lam * ((k : ℝ) + 1)))
    (x₀ : E) (hx₀ : x₀ ∈ U) {K : ℕ} (hK : 1 ≤ K) :
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k
    let xBar : Ω → E := fun ω ↦
      (2 / (((K : ℝ) + 1) * ((K : ℝ) + 2) - 2)) •
        ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) • xSeq k ω
    Integrable (fun ω ↦ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) μ ∧
      ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
        (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 +
          8 * G_const ^ 2 / (lam * ((K : ℝ) + 1)) := by
  intro G_const xSeq xBar
  have hG_nn : 0 ≤ G_const := Real.sqrt_nonneg _
  have hG_int : Integrable G P := by
    have hGm : AEStronglyMeasurable G P := by
      have heq : G = fun s ↦ Real.sqrt (G s ^ 2) :=
        funext fun s ↦ (Real.sqrt_sq (hG_bd.1 s)).symm
      rw [heq]
      exact (Real.continuous_sqrt.measurable.comp_aemeasurable
        hG2_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact integrable_of_integrable_sq P hGm hG2_int
  have hG_mean : ∫ s, G s ∂P ≤ G_const :=
    integral_le_sqrt_integral_sq P hG_int.aestronglyMeasurable hG2_int
  have hxStar_U : xStar ∈ U := hdom_sub hxStar_dom
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact convexOn_integral_of_convexOn P convex_univ hfLoss_conv (fun z _ ↦ hfLoss_int z)
  have hf_cont : Continuous f :=
    continuous_expectedLoss_convex_of_boundedSubgrad hU_open hU_conv hxStar_U hfLoss_cont
      hfLoss_conv hG_bd hG2_int hfLoss_int hf_eq
  have hf_lip : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ G_const * ‖x - y‖ := by
    intro x hx y hy
    have hwc : ∀ s w, w ∈ U →
        VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ fLoss z s) w := fun s w _ ↦
      ((NonsmoothOptimization.isWeaklyConvex_iff (ρ := 0)).2
        (by simpa using hfLoss_conv s)).isLocallyLipschitzAt (hfLoss_cont s) w
    have hlip := abs_integral_fLoss_sub_le P hU_conv hG_bd hwc
      hx hy (hfLoss_int x) (hfLoss_int y) hG_int
    rw [← hf_eq x, ← hf_eq y] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right hG_mean (norm_nonneg _))
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by rw [hα_eq k]; positivity
  have hxSeq_mem_U : ∀ k ω, xSeq k ω ∈ U := fun k ω ↦ by
    cases k with
    | zero => simpa [xSeq, proxSPSIter_zero] using hx₀
    | succ k =>
      apply hdom_sub
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos k) (xSeq k ω) (S k ω)
  have hxSeq_meas : ∀ k, Measurable (xSeq k) := fun k ↦
    measurable_proxSPSIter hφ hα_pos hfLoss_meas hgSel_meas hC_meas x₀ hS_meas k
  have hcomp_meas : Measurable (TauCeti.compositeObj f φ) :=
    measurable_compositeReal_of_continuous hf_cont hφ
  obtain ⟨hxSeq_sq_int, hf_diff_int, hcomp_int, hrec_raw⟩ := stronglyConvex_weighted_recursion
    hφ hlam hU_open hU_conv hdom_sub hC_lb hfLoss_cont hfLoss_conv hgSel hG_bd hG2_int
    hfLoss_int hf_eq hfLoss_meas hgSel_meas hC_meas hS_meas hS_law hS_indep hxStar_dom
    hxStar_min hα_eq x₀ hx₀
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ
  let ψ_gap : ℕ → ℝ := fun j ↦
    ∫ ω, (TauCeti.compositeObj f φ (xSeq (j + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ
  let f_gap : ℕ → ℝ := fun k ↦ ∫ ω, (f (xSeq k ω) - f xStar) ∂μ
  have hrec_weighted : ∀ (th : ℝ), 0 ≤ th → ∀ j : ℕ,
      ((j : ℝ) + 2) * ((j : ℝ) + 3) * Δ (j + 1) -
          ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j +
          (4 / lam) * ((j : ℝ) + 2) * ψ_gap j ≤
        (4 * (1 + th) ^ 2 * G_const ^ 2 / lam ^ 2) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) +
          (4 * (1 - th) / lam) * ((j : ℝ) + 2) * (f_gap (j + 1) - f_gap j) :=
    fun th hth0 j ↦ hrec_raw th hth0 j
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast Nat.succ_le_iff.1 hK
  have hden_eq : ((K : ℝ) + 1) * ((K : ℝ) + 2) - 2 = (K : ℝ) * ((K : ℝ) + 3) := by ring
  have hden_pos : 0 < ((K : ℝ) + 1) * ((K : ℝ) + 2) - 2 := by rw [hden_eq]; positivity
  let w : ℕ → ℝ := fun j ↦ (2 / ((K : ℝ) * ((K : ℝ) + 3))) * ((j : ℝ) + 2)
  have hw_nn : ∀ j ∈ Finset.range K, 0 ≤ w j := fun j _ ↦ by dsimp only [w]; positivity
  have hw_sum : ∑ j ∈ Finset.range K, w j = 1 := by
    dsimp only [w]
    rw [← Finset.mul_sum]
    have hsum_eq : ∑ j ∈ Finset.range K, ((j : ℝ) + 2) =
        ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos j, Finset.mem_range.1 hj⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega),
          by have := Finset.mem_Icc.1 hk; omega⟩)
        (fun j _ ↦ by push_cast; ring)
    rw [hsum_eq, sum_Icc_succ_real]
    field_simp
  have hψ_conv : ConvexOn ℝ {y : E | φ y ≠ ⊤} (TauCeti.compositeObj f φ) :=
    convexOn_compositeReal hf_conv hφ
  have hxBar_eq : xBar = fun ω ↦ ∑ j ∈ Finset.range K, w j • xSeq (j + 1) ω := by
    ext ω
    dsimp only [xBar, w]
    rw [hden_eq, sum_Icc_succ_smul_eq_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  have hxBar_mem : ∀ ω : Ω, xBar ω ∈ {y : E | φ y ≠ ⊤} := fun ω ↦ by
    rw [hxBar_eq]
    exact hψ_conv.1.sum_mem hw_nn hw_sum fun j _ ↦ by
      dsimp only [xSeq]
      rw [proxSPSIter_succ]
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos j) (xSeq j ω) (S j ω)
  have hjensen : ∀ ω : Ω, TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar ≤
      ∑ j ∈ Finset.range K, w j * (TauCeti.compositeObj f φ (xSeq (j + 1) ω) -
        TauCeti.compositeObj f φ xStar) := fun ω ↦ by
    rw [hxBar_eq]
    have hj := hψ_conv.map_sum_le (t := Finset.range K) (w := w) (p := fun j ↦ xSeq (j + 1) ω)
      hw_nn hw_sum fun j _ ↦ by
      dsimp only [xSeq]
      rw [proxSPSIter_succ]
      exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos j) (xSeq j ω) (S j ω)
    simp only [smul_eq_mul] at hj
    have hsum_c : ∑ j ∈ Finset.range K, w j * TauCeti.compositeObj f φ xStar =
        TauCeti.compositeObj f φ xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    calc TauCeti.compositeObj f φ (∑ j ∈ Finset.range K, w j • xSeq (j + 1) ω) -
          TauCeti.compositeObj f φ xStar
        ≤ (∑ j ∈ Finset.range K, w j * TauCeti.compositeObj f φ (xSeq (j + 1) ω)) -
            ∑ j ∈ Finset.range K, w j * TauCeti.compositeObj f φ xStar :=
          sub_le_sub hj hsum_c.le
      _ = _ := by rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  have hxBar_meas : Measurable xBar := by
    rw [hxBar_eq]
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hxSeq_meas (j + 1)).const_smul (w j)
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range K, w j *
      (TauCeti.compositeObj f φ (xSeq (j + 1) ω) - TauCeti.compositeObj f φ xStar)) μ :=
    integrable_finsetSum _ fun j _ ↦ (hcomp_int j).const_mul (w j)
  have hxBar_int : Integrable
      (fun ω ↦ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) μ := by
    refine hsum_int.mono'
      ((hcomp_meas.comp hxBar_meas).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar :=
      sub_nonneg.2 (hxStar_min (hxBar_mem ω))
    rw [Real.norm_of_nonneg hnn]
    exact hjensen ω
  have hint_xBar :
      ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
        (2 / ((K : ℝ) * ((K : ℝ) + 3))) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j := by
    have hm := integral_mono hxBar_int hsum_int hjensen
    rw [integral_finsetSum _ fun j _ ↦ (hcomp_int j).const_mul (w j)] at hm
    simp_rw [integral_const_mul] at hm
    refine hm.trans_eq ?_
    dsimp only [w, ψ_gap]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
  refine ⟨hxBar_int, ?_⟩
  have hΔ0 : Δ 0 = ‖x₀ - xStar‖ ^ 2 := by simp [Δ, xSeq, proxSPSIter_zero]
  have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hG0 : G_const = 0
  · have hsum_w := Finset.sum_le_sum (s := Finset.range K) fun j _ ↦
      hrec_weighted 1 zero_le_one j
    simp only [hG0, sq, mul_zero, zero_div, zero_mul, sub_self, add_zero] at hsum_w
    have htel_Δ : ∑ j ∈ Finset.range K,
        (((j : ℝ) + 2) * ((j : ℝ) + 3) * Δ (j + 1) -
          ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j) =
        ((K : ℝ) + 1) * ((K : ℝ) + 2) * Δ K - 2 * Δ 0 := by
      have h := Finset.sum_range_sub
        (fun j ↦ ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j) K
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      convert h using 2 with j
      push_cast
      ring
    rw [Finset.sum_add_distrib, htel_Δ, Finset.sum_const_zero] at hsum_w
    have hmul_sum : ∑ x ∈ Finset.range K, 4 / lam * ((x : ℝ) + 2) * ψ_gap x =
        (4 / lam) * ∑ x ∈ Finset.range K, ((x : ℝ) + 2) * ψ_gap x := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul_sum] at hsum_w
    have hΔK_nn : 0 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) * Δ K :=
      mul_nonneg (by positivity) (hΔ_nn K)
    have hψ_sum : ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j ≤ (lam / 2) * Δ 0 := by
      have h1 : (4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j ≤ 2 * Δ 0 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ lam / 4 by positivity)
      have hlhs : (lam / 4) * ((4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j) =
          ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j := by
        field_simp [hlam.ne']
      linarith
    have hrate1 : ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
        (lam / ((K : ℝ) * ((K : ℝ) + 3))) * ‖x₀ - xStar‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hψ_sum (show 0 ≤ 2 / ((K : ℝ) * ((K : ℝ) + 3)) by
        positivity)
      have hrew : (2 / ((K : ℝ) * ((K : ℝ) + 3))) * ((lam / 2) * Δ 0) =
          (lam / ((K : ℝ) * ((K : ℝ) + 3))) * ‖x₀ - xStar‖ ^ 2 := by
        rw [hΔ0]; field_simp
      linarith
    have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKK3 : ((K : ℝ) + 1) ^ 2 ≤ (K : ℝ) * ((K : ℝ) + 3) := by nlinarith
    have hdiv_le : lam / ((K : ℝ) * ((K : ℝ) + 3)) ≤ lam / ((K : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left hlam.le (by positivity) hKK3
    have hdist_le : (lam / ((K : ℝ) * ((K : ℝ) + 3))) * ‖x₀ - xStar‖ ^ 2 ≤
        (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
    have hG0_rhs :
        (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 + 8 * G_const ^ 2 / (lam * ((K : ℝ) + 1)) =
          (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
      rw [hG0]; ring
    exact (hrate1.trans hdist_le).trans_eq hG0_rhs.symm
  · have hG_pos : 0 < G_const := lt_of_le_of_ne hG_nn (Ne.symm hG0)
    by_cases hK1 : K = 1
    · subst hK1
      have h0 := hrec_weighted 1 zero_le_one 0
      simp only [Nat.cast_zero, zero_add, one_mul, div_one, sub_self, mul_zero,
        zero_div] at h0
      have hΔ1_nn : 0 ≤ 2 * 3 * Δ 1 := mul_nonneg (by norm_num) (hΔ_nn 1)
      have hψ0 : (4 / lam) * 2 * ψ_gap 0 ≤ 2 * Δ 0 + 16 * G_const ^ 2 / lam ^ 2 * 2 := by
        linarith [show 4 * ((1 : ℝ) + 1) ^ 2 * G_const ^ 2 / lam ^ 2 * 2 =
            16 * G_const ^ 2 / lam ^ 2 * 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hψ0 (show 0 ≤ lam / 8 by positivity)
      have hlhs : (lam / 8) * ((4 / lam) * 2 * ψ_gap 0) = ψ_gap 0 := by
        field_simp [hlam.ne']; ring
      have hrhs : (lam / 8) * (2 * Δ 0 + 16 * G_const ^ 2 / lam ^ 2 * 2) =
          (lam / ((1 : ℕ) + 1 : ℝ) ^ 2) * ‖x₀ - xStar‖ ^ 2 +
            8 * G_const ^ 2 / (lam * ((1 : ℕ) + 1 : ℝ)) := by
        rw [hΔ0]; field_simp [hlam.ne']; ring
      have hint1 :
          ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
            ψ_gap 0 := by
        refine hint_xBar.trans_eq ?_
        norm_num [Finset.range_one]
        ring
      linarith
    · have hK2 : 2 ≤ K := by omega
      have hψ_sc : StrongConvexOn {y : E | φ y ≠ ⊤} lam (TauCeti.compositeObj f φ) :=
        strongConvexOn_compositeReal hf_conv hφ
      have hψ_quad : ∀ j : ℕ, (lam / 2) * Δ (j + 1) ≤ ψ_gap j := fun j ↦ by
        have hpt : ∀ ω : Ω, (lam / 2) * ‖xSeq (j + 1) ω - xStar‖ ^ 2 ≤
            TauCeti.compositeObj f φ (xSeq (j + 1) ω) - TauCeti.compositeObj f φ xStar := fun ω ↦ by
          have hxNext_top : φ (xSeq (j + 1) ω) ≠ ⊤ := by
            dsimp only [xSeq]; rw [proxSPSIter_succ]
            exact apply_proxSPSNext_ne_top fLoss gSel C hφ (hα_pos j) (xSeq j ω) (S j ω)
          exact half_mul_norm_sub_sq_le_of_isMinOn hψ_sc hxStar_dom hxStar_min hxNext_top
        have hm := integral_mono ((hxSeq_sq_int (j + 1)).const_mul (lam / 2)) (hcomp_int j) hpt
        rwa [integral_const_mul] at hm
      have hpoly_step : ∀ j : ℕ,
          ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * ((j : ℝ) + 5) * Δ (j + 1) ≤
            ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * Δ j +
              16 * (G_const ^ 2 / lam ^ 2) *
                (((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) / ((j : ℝ) + 1)) := fun j ↦ by
        have hw1 := hrec_weighted 1 zero_le_one j
        simp only [sub_self, mul_zero, zero_div, zero_mul, add_zero] at hw1
        have hq := hψ_quad j
        have hψ_mul : 2 * ((j : ℝ) + 2) * Δ (j + 1) ≤ (4 / lam) * ((j : ℝ) + 2) * ψ_gap j := by
          have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (4 / lam) * ((j : ℝ) + 2) by positivity)
          have hl : (4 / lam) * ((j : ℝ) + 2) * ((lam / 2) * Δ (j + 1)) =
              2 * ((j : ℝ) + 2) * Δ (j + 1) := by field_simp [hlam.ne']; ring
          linarith
        have hcomb : ((j : ℝ) + 2) * ((j : ℝ) + 5) * Δ (j + 1) ≤
            ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j +
              16 * (G_const ^ 2 / lam ^ 2) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
          have hstep_comb :
              ((j : ℝ) + 2) * ((j : ℝ) + 3) * Δ (j + 1) + 2 * ((j : ℝ) + 2) * Δ (j + 1) =
                ((j : ℝ) + 2) * ((j : ℝ) + 5) * Δ (j + 1) := by ring
          rw [show 4 * ((1 : ℝ) + 1) ^ 2 * G_const ^ 2 / lam ^ 2 =
              16 * (G_const ^ 2 / lam ^ 2) by ring] at hw1
          linarith [hw1, hψ_mul, hstep_comb]
        have hmul := mul_le_mul_of_nonneg_left hcomb
          (show 0 ≤ ((j : ℝ) + 3) * ((j : ℝ) + 4) by positivity)
        have hl : ((j : ℝ) + 3) * ((j : ℝ) + 4) * (((j : ℝ) + 2) * ((j : ℝ) + 5) * Δ (j + 1)) =
            ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * ((j : ℝ) + 5) * Δ (j + 1) := by ring
        have hr : ((j : ℝ) + 3) * ((j : ℝ) + 4) * (((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j +
              16 * (G_const ^ 2 / lam ^ 2) * (((j : ℝ) + 2) / ((j : ℝ) + 1))) =
            ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) * Δ j +
              16 * (G_const ^ 2 / lam ^ 2) *
                (((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) / ((j : ℝ) + 1)) := by ring
        rwa [hl, hr] at hmul
      have hΔ1_base : 120 * Δ 1 ≤ 24 * Δ 0 + 384 * (G_const ^ 2 / lam ^ 2) := by
        have h0 := hpoly_step 0
        norm_num at h0
        linarith
      obtain ⟨hΔ1_bd, hΔk_bd⟩ := strong_convex_poly_dist_decay Δ (G_const ^ 2 / lam ^ 2)
        (by positivity) hΔ1_base hpoly_step
      let d : ℕ → ℝ := fun k ↦ Real.sqrt (Δ k)
      have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun k ↦ Real.sqrt_nonneg _
      have hd_sq : ∀ k : ℕ, d k ^ 2 = Δ k := fun k ↦ Real.sq_sqrt (hΔ_nn k)
      have hd1_bd : d 1 ≤ Real.sqrt (24 / ((1 + 1 : ℝ) * (1 + 2) * (1 + 3) * (1 + 4))) * d 0 +
          (9 / 5 : ℝ) * (G_const / lam) := by
        have h1 : Δ 1 ≤ (24 / ((1 + 1 : ℝ) * (1 + 2) * (1 + 3) * (1 + 4))) * d 0 ^ 2 +
            (16 / 5 : ℝ) * (G_const / lam) ^ 2 := by
          rw [hd_sq 0]; convert hΔ1_bd using 2 <;> ring
        have hsq_le := Real.sqrt_le_sqrt h1
        have hadd := sqrt_add_le_sqrt_add_sqrt
          (show 0 ≤ (24 / ((1 + 1 : ℝ) * (1 + 2) * (1 + 3) * (1 + 4))) * d 0 ^ 2 by positivity)
          (show 0 ≤ (16 / 5 : ℝ) * (G_const / lam) ^ 2 by positivity)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hd_nn 0),
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at hadd
        have hc1 : Real.sqrt (16 / 5 : ℝ) ≤ 9 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have hc1_mul : Real.sqrt (16 / 5 : ℝ) * (G_const / lam) ≤ (9 / 5 : ℝ) * (G_const / lam) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
        exact hsq_le.trans (hadd.trans (by linarith))
      have hdk_bd : ∀ k : ℕ, 2 ≤ k →
          d k ≤ Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) *
              d 0 + Real.sqrt (8 / ((k : ℝ) + 1)) * (G_const / lam) := by
        intro k hk
        have hPk := hΔk_bd k hk
        have hPk_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
          positivity
        have hdiv := mul_le_mul_of_nonneg_left hPk (inv_nonneg.2 hPk_pos.le)
        have hrew : Δ k ≤ (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) *
              d 0 ^ 2 + (8 / ((k : ℝ) + 1)) * (G_const / lam) ^ 2 := by
          rw [hd_sq 0]
          have hl : (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))⁻¹ *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) * Δ k) =
              Δ k := by
            field_simp
          have hr : (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))⁻¹ *
              (24 * Δ 0 + 8 * (G_const ^ 2 / lam ^ 2) *
                (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) =
              (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) * Δ 0 +
                (8 / ((k : ℝ) + 1)) * (G_const / lam) ^ 2 := by
            field_simp
          linarith [hdiv, hl, hr]
        have hsq_le := Real.sqrt_le_sqrt hrew
        have hadd := sqrt_add_le_sqrt_add_sqrt
          (show 0 ≤ (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))) *
              d 0 ^ 2 by positivity)
          (show 0 ≤ (8 / ((k : ℝ) + 1)) * (G_const / lam) ^ 2 by positivity)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hd_nn 0),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hadd
        exact hsq_le.trans hadd
      have hf_diff_le : ∀ j : ℕ, f_gap K - f_gap j ≤ G_const * (d K + d j) := fun j ↦ by
        have hsub : f_gap K - f_gap j = ∫ ω, (f (xSeq K ω) - f (xSeq j ω)) ∂μ := by
          dsimp only [f_gap]
          rw [← integral_sub (hf_diff_int K) (hf_diff_int j)]
          refine integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
        have hf_int_diff : Integrable (fun ω ↦ f (xSeq K ω) - f (xSeq j ω)) μ := by
          have heq : (fun ω ↦ f (xSeq K ω) - f (xSeq j ω)) =
              fun ω ↦ (f (xSeq K ω) - f xStar) - (f (xSeq j ω) - f xStar) :=
            funext fun ω ↦ by ring
          rw [heq]
          exact (hf_diff_int K).sub (hf_diff_int j)
        have hnorm_le : ∀ k : ℕ, ∫ ω, ‖xSeq k ω - xStar‖ ∂μ ≤ d k := fun k ↦ by
          have hm : AEStronglyMeasurable (fun ω ↦ ‖xSeq k ω - xStar‖) μ :=
            ((hxSeq_meas k).sub measurable_const).norm.aestronglyMeasurable
          exact integral_le_sqrt_integral_sq μ hm (hxSeq_sq_int k)
        have hnK_int : Integrable (fun ω ↦ ‖xSeq K ω - xStar‖) μ :=
          integrable_of_integrable_sq μ
            ((hxSeq_meas K).sub measurable_const).norm.aestronglyMeasurable (hxSeq_sq_int K)
        have hnj_int : Integrable (fun ω ↦ ‖xSeq j ω - xStar‖) μ :=
          integrable_of_integrable_sq μ
            ((hxSeq_meas j).sub measurable_const).norm.aestronglyMeasurable (hxSeq_sq_int j)
        have hpt : ∀ ω : Ω, f (xSeq K ω) - f (xSeq j ω) ≤
            G_const * (‖xSeq K ω - xStar‖ + ‖xSeq j ω - xStar‖) := fun ω ↦ by
          have hlip := (abs_le.1 (hf_lip (xSeq K ω) (hxSeq_mem_U K ω)
            (xSeq j ω) (hxSeq_mem_U j ω))).2
          have htri : ‖xSeq K ω - xSeq j ω‖ ≤ ‖xSeq K ω - xStar‖ + ‖xSeq j ω - xStar‖ := by
            calc ‖xSeq K ω - xSeq j ω‖
                = ‖(xSeq K ω - xStar) - (xSeq j ω - xStar)‖ := by congr 1; abel
              _ ≤ ‖xSeq K ω - xStar‖ + ‖xSeq j ω - xStar‖ := norm_sub_le _ _
          exact hlip.trans (mul_le_mul_of_nonneg_left htri hG_nn)
        have hnorm_sum_int :
            Integrable (fun ω ↦ ‖xSeq K ω - xStar‖ + ‖xSeq j ω - xStar‖) μ :=
          hnK_int.add hnj_int
        have hm := integral_mono hf_int_diff (hnorm_sum_int.const_mul G_const) hpt
        rw [integral_const_mul, integral_add hnK_int hnj_int] at hm
        rw [hsub]
        exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add (hnorm_le K) (hnorm_le j)) hG_nn)
      have hsum_34 := Finset.sum_le_sum (s := Finset.range K) fun j _ ↦
        hrec_weighted (3 / 4) (by norm_num) j
      have htel_Δ : ∑ j ∈ Finset.range K,
          (((j : ℝ) + 2) * ((j : ℝ) + 3) * Δ (j + 1) -
            ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j) =
          ((K : ℝ) + 1) * ((K : ℝ) + 2) * Δ K - 2 * Δ 0 := by
        have h := Finset.sum_range_sub (fun j ↦ ((j : ℝ) + 1) * ((j : ℝ) + 2) * Δ j) K
        simp only [Nat.cast_zero, zero_add, one_mul] at h
        convert h using 2 with j
        push_cast; ring
      let H_K : ℝ := ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹
      have hdiv_sum : ∑ j ∈ Finset.range K, (((j : ℝ) + 2) / ((j : ℝ) + 1)) = (K : ℝ) + H_K := by
        have heq : ∀ j : ℕ, ((j : ℝ) + 2) / ((j : ℝ) + 1) = 1 + ((j : ℝ) + 1)⁻¹ := fun j ↦ by
          have hj : (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
        rfl
      have habel := abel_weighted_sum_identity f_gap hK
      have habel_le : ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * (f_gap (j + 1) - f_gap j) ≤
          G_const * (((K : ℝ) + 1) * d K + 2 * d 0 + ∑ j ∈ Finset.Ico 1 K, d j) := by
        rw [habel]
        have hpt_sum : ∑ j ∈ Finset.Ico 1 K, (f_gap K - f_gap j) ≤
            ∑ j ∈ Finset.Ico 1 K, G_const * (d K + d j) :=
          Finset.sum_le_sum fun j _ ↦ hf_diff_le j
        simp_rw [mul_add] at hpt_sum
        rw [Finset.sum_add_distrib] at hpt_sum
        simp only [← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hpt_sum
        have hcard : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
        rw [hcard] at hpt_sum
        have h0 := hf_diff_le 0
        have hid : 2 * (G_const * (d K + d 0)) +
            (((K : ℝ) - 1) * (G_const * d K) + G_const * ∑ j ∈ Finset.Ico 1 K, d j) =
            G_const * (((K : ℝ) + 1) * d K + 2 * d 0 + ∑ j ∈ Finset.Ico 1 K, d j) := by ring
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel_Δ] at hsum_34
      have hsum_34_div :
          ∑ i ∈ Finset.range K, 4 * (1 + (3 / 4 : ℝ)) ^ 2 * G_const ^ 2 / lam ^ 2 *
              (((i : ℝ) + 2) / ((i : ℝ) + 1)) =
            (49 / 4 : ℝ) * (G_const ^ 2 / lam ^ 2) * ((K : ℝ) + H_K) := by
        rw [← Finset.mul_sum, hdiv_sum]; ring
      have hsum_34_psi :
          ∑ j ∈ Finset.range K, 4 / lam * ((j : ℝ) + 2) * ψ_gap j =
            (4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum_34_f :
          ∑ j ∈ Finset.range K, 4 * (1 - (3 / 4 : ℝ)) / lam * ((j : ℝ) + 2) *
              (f_gap (j + 1) - f_gap j) =
            (4 * (1 - (3 / 4 : ℝ)) / lam) *
              ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * (f_gap (j + 1) - f_gap j) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hsum_34_div, hsum_34_psi, hsum_34_f] at hsum_34
      have habel_mul : (4 * (1 - (3 / 4 : ℝ)) / lam) *
          ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * (f_gap (j + 1) - f_gap j) ≤
          (G_const / lam) * (((K : ℝ) + 1) * d K + 2 * d 0 + ∑ j ∈ Finset.Ico 1 K, d j) := by
        have hle := mul_le_mul_of_nonneg_left habel_le
          (show 0 ≤ 4 * (1 - (3 / 4 : ℝ)) / lam by positivity)
        refine hle.trans_eq ?_
        ring
      have hsum_comb :
          ((K : ℝ) + 1) * ((K : ℝ) + 2) * d K ^ 2 - 2 * d 0 ^ 2 +
            (4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j ≤
          (49 / 4 : ℝ) * (G_const ^ 2 / lam ^ 2) * ((K : ℝ) + H_K) +
            (G_const / lam) *
              (((K : ℝ) + 1) * d K + 2 * d 0 + ∑ j ∈ Finset.Ico 1 K, d j) := by
        rw [hd_sq K, hd_sq 0]
        linarith [hsum_34, habel_mul]
      let A_sum : ℝ := ∑ k ∈ Finset.Ico 1 K,
        Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)))
      let B_sum : ℝ := (9 / 5 : ℝ) + ∑ k ∈ Finset.Ico 2 K, Real.sqrt (8 / ((k : ℝ) + 1))
      have hsum_d_le : ∑ k ∈ Finset.Ico 1 K, d k ≤ A_sum * d 0 + B_sum * (G_const / lam) := by
        have hcons := Finset.sum_Ico_consecutive d (show (1 : ℕ) ≤ 2 by omega) hK2
        have hconsA := Finset.sum_Ico_consecutive
          (fun k ↦ Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) *
            ((k : ℝ) + 4))))
          (show (1 : ℕ) ≤ 2 by omega) hK2
        rw [← hcons, show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton]
        have htail : ∑ k ∈ Finset.Ico 2 K, d k ≤
            (∑ k ∈ Finset.Ico 2 K,
              Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)))) *
                d 0 +
              (∑ k ∈ Finset.Ico 2 K, Real.sqrt (8 / ((k : ℝ) + 1))) * (G_const / lam) := by
          have h1 := Finset.sum_le_sum (s := Finset.Ico 2 K) fun k hk ↦
            hdk_bd k (Finset.mem_Ico.1 hk).1
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h1
          exact h1
        have hA_eq : A_sum =
            Real.sqrt (24 / ((1 + 1 : ℝ) * (1 + 2) * (1 + 3) * (1 + 4))) +
              ∑ k ∈ Finset.Ico 2 K,
                Real.sqrt (24 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) *
                  ((k : ℝ) + 4))) := by
          dsimp only [A_sum]
          rw [← hconsA, show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton]
          norm_num
        rw [hA_eq, add_mul]
        dsimp only [B_sum]
        rw [add_mul]
        linarith [hd1_bd, htail]
      let u0 : ℝ := lam * d 0 / G_const
      let uK : ℝ := lam * d K / G_const
      have hd0_eq : d 0 = (G_const / lam) * u0 := by
        dsimp only [u0]; field_simp [hG_pos.ne', hlam.ne']
      have hdK_eq : d K = (G_const / lam) * uK := by
        dsimp only [uK]; field_simp [hG_pos.ne', hlam.ne']
      have hψ_scaled :
          ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
            (G_const ^ 2 / lam) *
              ((1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2 -
                (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2 +
                (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
                (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
                  (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum)) := by
        have hsub_u : (G_const / lam) * (((K : ℝ) + 1) * d K + 2 * d 0 +
              ∑ j ∈ Finset.Ico 1 K, d j) ≤
            (G_const ^ 2 / lam ^ 2) * (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum) := by
          have h1 := mul_le_mul_of_nonneg_left
            (show ((K : ℝ) + 1) * d K + 2 * d 0 + ∑ j ∈ Finset.Ico 1 K, d j ≤
              ((K : ℝ) + 1) * d K + (2 + A_sum) * d 0 + B_sum * (G_const / lam) by linarith)
            (show 0 ≤ G_const / lam by positivity)
          refine h1.trans_eq ?_
          rw [hd0_eq, hdK_eq]
          ring
        have hsum_u : (4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j ≤
            (G_const ^ 2 / lam ^ 2) *
              (2 * u0 ^ 2 - ((K : ℝ) + 1) * ((K : ℝ) + 2) * uK ^ 2 +
                (49 / 4 : ℝ) * ((K : ℝ) + H_K) +
                (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum)) := by
          have h2 : 2 * d 0 ^ 2 - ((K : ℝ) + 1) * ((K : ℝ) + 2) * d K ^ 2 =
              (G_const ^ 2 / lam ^ 2) * (2 * u0 ^ 2 - ((K : ℝ) + 1) * ((K : ℝ) + 2) * uK ^ 2) := by
            rw [hd0_eq, hdK_eq]; ring
          linarith [hsum_comb, hsub_u, h2]
        have hcoef_pos : 0 ≤ lam / (2 * (K : ℝ) * ((K : ℝ) + 3)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_u hcoef_pos
        have hcoef1 : (lam / (2 * (K : ℝ) * ((K : ℝ) + 3))) * (4 / lam) =
            2 / ((K : ℝ) * ((K : ℝ) + 3)) := by
          field_simp [hlam.ne', hK_pos.ne']; ring
        have hlhs_m : (lam / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
            ((4 / lam) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j) =
            (2 / ((K : ℝ) * ((K : ℝ) + 3))) * ∑ j ∈ Finset.range K, ((j : ℝ) + 2) * ψ_gap j := by
          rw [← mul_assoc, hcoef1]
        have hcoef2 : (lam / (2 * (K : ℝ) * ((K : ℝ) + 3))) * (G_const ^ 2 / lam ^ 2) =
            (G_const ^ 2 / lam) * (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) := by
          field_simp [hlam.ne', hK_pos.ne']
        have hrhs_m :
            (lam / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
              ((G_const ^ 2 / lam ^ 2) *
                (2 * u0 ^ 2 - ((K : ℝ) + 1) * ((K : ℝ) + 2) * uK ^ 2 +
                  (49 / 4 : ℝ) * ((K : ℝ) + H_K) +
                  (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum))) =
            (G_const ^ 2 / lam) *
              ((1 / ((K : ℝ) * ((K : ℝ) + 3))) * u0 ^ 2 -
                (((K : ℝ) + 1) * ((K : ℝ) + 2) / (2 * (K : ℝ) * ((K : ℝ) + 3))) * uK ^ 2 +
                (49 / 8 : ℝ) * ((K : ℝ) + H_K) / ((K : ℝ) * ((K : ℝ) + 3)) +
                (1 / (2 * (K : ℝ) * ((K : ℝ) + 3))) *
                  (((K : ℝ) + 1) * uK + (2 + A_sum) * u0 + B_sum)) := by
          rw [← mul_assoc, hcoef2, mul_assoc,
            stronglyConvex_hrhs_eq (K : ℝ) H_K A_sum B_sum u0 uK hK_pos.ne' (by positivity)]
        rw [hlhs_m, hrhs_m] at hmul
        exact hint_xBar.trans hmul
      have htarget_eq : (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 +
            8 * G_const ^ 2 / (lam * ((K : ℝ) + 1)) =
          (G_const ^ 2 / lam) * ((1 / ((K : ℝ) + 1) ^ 2) * u0 ^ 2 + 8 / ((K : ℝ) + 1)) := by
        rw [← hΔ0, ← hd_sq 0, hd0_eq]
        field_simp [hlam.ne', hG_pos.ne']
      have hpoly_all := stronglyConvex_dimensionless_bound hK2 u0 uK
      have hfin := mul_le_mul_of_nonneg_left hpoly_all (show 0 ≤ G_const ^ 2 / lam by positivity)
      dsimp only [H_K, A_sum, B_sum] at hψ_scaled
      linarith [hψ_scaled, hfin, htarget_eq]

/-- Expected composite suboptimality bound for `proxSPSIter` formulated with `0`-weak convexity
`NonsmoothOptimization.IsWeaklyConvex 0 (fun z ↦ fLoss z s)` of each sample loss, a `lam`-strongly
convex regularizer (`0 < lam`), step sizes `α k = 2 / (lam * (k + 1))`, `x₀ ∈ U`, and `1 ≤ K`. -/
theorem stronglyConvex_proxSPS_rate_zeroWeak {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) (hlam : 0 < lam)
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hdom_sub : {y : E | φ y ≠ ⊤} ⊆ U)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ}
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hfLoss_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex 0 (fun z ↦ fLoss z s))
    (hgSel : ∀ s, ∀ x ∈ U, gSel x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {G : 𝒮 → ℝ} (hG_bd : IsBoundedSubgradOn fLoss U G)
    (hG2_int : Integrable (fun s ↦ G s ^ 2) P)
    {f : E → ℝ} (hfLoss_int : ∀ x, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x, f x = ∫ s, fLoss x s ∂P)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgSel_meas : Measurable (Function.uncurry gSel))
    (hC_meas : Measurable C)
    {S : ℕ → Ω → 𝒮} (hS_meas : ∀ k, Measurable (S k))
    (hS_law : ∀ k, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    {α : ℕ → ℝ} (hα_eq : ∀ k : ℕ, α k = 2 / (lam * ((k : ℝ) + 1)))
    (x₀ : E) (hx₀ : x₀ ∈ U) {K : ℕ} (hK : 1 ≤ K) :
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k
    let xBar : Ω → E := fun ω ↦
      (2 / (((K : ℝ) + 1) * ((K : ℝ) + 2) - 2)) •
        ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) • xSeq k ω
    Integrable (fun ω ↦ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) μ ∧
      ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
        (lam / ((K : ℝ) + 1) ^ 2) * ‖x₀ - xStar‖ ^ 2 +
          8 * G_const ^ 2 / (lam * ((K : ℝ) + 1)) :=
  stronglyConvex_proxSPS_rate hφ hlam hU_open hU_conv hdom_sub hC_lb hfLoss_cont
    (fun s ↦ by simpa using (NonsmoothOptimization.isWeaklyConvex_iff.1 (hfLoss_wc s)))
    hgSel hG_bd hG2_int hfLoss_int hf_eq hfLoss_meas hgSel_meas hC_meas hS_meas hS_law hS_indep
    hxStar_dom hxStar_min hα_eq x₀ hx₀ hK

end StronglyConvexRate

end

end Papers.arxiv_2301_04935

end
