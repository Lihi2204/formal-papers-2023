module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.SymmetricLineTwoCore
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SymmetricLineTwoLower
import Papers.arxiv_2305_04378.SymmetricLineTwoProb
import Papers.arxiv_2305_04378.SymmetricLineUpper

/-!
# Symmetric Line Growth with $r = s = 2$: Lower Bounds, Main Theorem, and Non-Purity

This module completes Section `\label{sec-line-2}` and Theorem `\label{thm-liner2}` for symmetric
line growth $\mathcal{Z} = [0, 1]^2$ (`lineGrowthZeroSet 2 2`) under standard Lean axioms:

1. **Quantitative probability bounds (`prob_origin_mem_crossGrowth_lineGrowthTwo_le`)**: union
   bounds over the reversed transmissive-path event (`EventStep2`) and all seven horizontal
   close-parallel-saturation events (`HorizCloseSatEvent`), combined with transpose invariance of
   `setBer(Set.univ, p)`.
2. **Hitting-time lower bound**: when
   $t(p) \le c_\rho \, p^{-1} \log(1 / p)$ with $c_\rho = (8 \rho (8 \rho + 2))^{-1}$,
   $\mathbb{P}_p(0 \in \xi_{t(p)}) \to 0$, yielding $T \gtrsim p^{-1} \log(1 / p)$
   (`stochGe_crossOriginHitTime_lineGrowthZeroSet_two`) and $T \gtrsim t$ whenever
   $t \ll p^{-1} \log(1 / p)$ (`lemma_line_lower_2`).
3. **Critical-length lower bound (`stochGe_criticalLength_lineGrowthZeroSet_two`)**: below scale
   $p^{-1}$, `latticeBox2D n` contains no close black pair with high probability
   (`prob_hasCloseBlackPair_latticeBox2D_le`), so the $0$-boundary configuration is inert with high
   probability (`withHighProb_inert_on_latticeBox2D_lineGrowthZeroSet_two`), giving
   $L_c \gtrsim p^{-1}$.
4. **Theorem `\label{thm-liner2}` and non-purity**: combining `SymmetricLineUpper` with the lower
   bounds gives $T \asymp p^{-1} \log(1 / p)$ (`thm_liner2_hitTime`), $L_c \asymp p^{-1}$
   (`thm_liner2_criticalLength`), critical power $\gamma_c = 1$
   (`isCriticalPower_lineGrowthZeroSet_two`), and non-purity
   (`not_isPureCriticalPower_lineGrowthZeroSet_two`).

## Main declarations

- `Papers.arxiv_2305_04378.prob_origin_mem_crossGrowth_lineGrowthTwo_le`,
- `Papers.arxiv_2305_04378.tendsto_prob_origin_mem_crossGrowth_lineGrowthTwo_zero`,
- `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.withHighProb_crossOriginHitTime_ge_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.lemma_line_lower_2`,
- `Papers.arxiv_2305_04378.prob_hasCloseBlackPair_latticeBox2D_le`,
- `Papers.arxiv_2305_04378.withHighProb_inert_on_latticeBox2D_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.stochGe_criticalLength_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.thm_liner2_hitTime`,
- `Papers.arxiv_2305_04378.thm_liner2_criticalLength`,
- `Papers.arxiv_2305_04378.thm_liner2`,
- `Papers.arxiv_2305_04378.isLowerPower_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.isCriticalPower_lineGrowthZeroSet_two`,
- `Papers.arxiv_2305_04378.not_isPureCriticalPower_lineGrowthZeroSet_two`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- Theorem `\label{thm-liner2}` (lines 486–493) and Section 3 non-purity remark (lines 738–740).
- Section `\label{sec-line-2}`, Lemma `\label{lemma-line-lower-2}`, and proof of Theorem
  `\label{thm-liner2}` (lines 1585–1823).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Quantitative probability bounds for the witness events -/

section QuantitativeProbBounds

private lemma suffixTargets_weight_le (ρ : ℕ) (z : ℤ × ℤ)
    (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) (p : unitInterval) :
    ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      ((8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ #c.2.2.1 := by
  rw [suffixTargets_def, List.map_map]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hbound : ∀ L : List (ℤ × ℤ),
      (L.map fun v ↦ (#(crossNhd (2 * ρ) v) : ℝ) * (p : ℝ)).prod ≤
        ((8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      have hcard : (#(crossNhd (2 * ρ) v) : ℝ) ≤ 8 * (ρ : ℝ) + 2 := by
        have h := card_crossNhd_le (2 * ρ) v
        exact_mod_cast (by omega : #(crossNhd (2 * ρ) v) ≤ 8 * ρ + 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcard hp) ih
        (List.prod_nonneg fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
        (by positivity)
  simpa [Function.comp_def, codeTurnVerts_length] using hbound (codeTurnVerts z c)

private lemma transPathTargets_weight_le (ρ : ℕ) (u : ℤ × ℤ)
    (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) (p : unitInterval) :
    ((transPathTargets ρ u c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ)) ^ #c.2.2.1 := by
  rw [transPathTargets_def, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hc : (#(crossNhd ρ (codeEnd u c)) : ℝ) * (p : ℝ) ≤ (4 * (ρ : ℝ) + 2) * (p : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_crossNhd_le ρ (codeEnd u c)) hp
  have hs := suffixTargets_weight_le ρ u c p
  have hsq : (#(crossNhd ρ (codeEnd u c)) : ℝ) * (p : ℝ) *
      ((#(crossNhd ρ (codeEnd u c)) : ℝ) * (p : ℝ)) ≤
      ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 := by
    rw [sq]; exact mul_le_mul hc hc (by positivity) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul hsq hs
    (List.prod_nonneg fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
    (by positivity)

private lemma sum_transPath_weight_le (ρ N : ℕ) (u : ℤ × ℤ) (p : unitInterval) :
    ∑ c ∈ allWalkCodes N, ((transPathTargets ρ u c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
        Real.exp ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ)))) := by
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set r₀ : ℝ := (8 * (ρ : ℝ) + 2) * (p : ℝ)
  set Q : ℝ := 2 * r₀
  set K₀ : ℝ := (4 * (ρ : ℝ) + 2) * (p : ℝ)
  have hQ : 0 ≤ Q := by positivity
  calc
    ∑ c ∈ allWalkCodes N, ((transPathTargets ρ u c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
      ≤ ∑ c ∈ allWalkCodes N, K₀ ^ 2 * r₀ ^ #c.2.2.1 :=
          Finset.sum_le_sum fun c _ ↦ transPathTargets_weight_le ρ u c p
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          4 * ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * (K₀ ^ 2 * r₀ ^ k) :=
          sum_allWalkCodes_le N (fun _ k ↦ K₀ ^ 2 * r₀ ^ k) (fun _ _ ↦ by positivity)
    _ ≤ ∑ _n ∈ Finset.range (N + 1), 4 * K₀ ^ 2 * Real.exp ((N : ℝ) * Q) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by
            have := Finset.mem_range.mp hn; exact_mod_cast (by omega : n ≤ N)
          have hterm : ∀ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * (K₀ ^ 2 * r₀ ^ k) =
                K₀ ^ 2 * ((Nat.choose n k : ℝ) * Q ^ k) := fun k _ ↦ by
            dsimp only [Q]; rw [mul_pow]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hexp1 := sum_choose_mul_pow_le_exp n hQ
          have hexp2 : Real.exp ((n : ℝ) * Q) ≤ Real.exp ((N : ℝ) * Q) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn_le hQ)
          have := mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (show 0 ≤ 4 * K₀ ^ 2 by positivity)
          linarith
    _ = 4 * ((N : ℝ) + 1) * K₀ ^ 2 * Real.exp ((N : ℝ) * Q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_transPath_weighted_le (ρ N : ℕ) (u : ℤ × ℤ) (p : unitInterval) :
    ∑ c ∈ allWalkCodes N,
        ((#c.2.2.1 : ℝ) + 2) * ((transPathTargets ρ u c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod ≤
      4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
        ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))) + 2) *
        Real.exp ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ)))) := by
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set r₀ : ℝ := (8 * (ρ : ℝ) + 2) * (p : ℝ)
  set Q : ℝ := 2 * r₀
  set K₀ : ℝ := (4 * (ρ : ℝ) + 2) * (p : ℝ)
  have hQ : 0 ≤ Q := by positivity
  calc
    ∑ c ∈ allWalkCodes N,
        ((#c.2.2.1 : ℝ) + 2) * ((transPathTargets ρ u c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
      ≤ ∑ c ∈ allWalkCodes N, ((#c.2.2.1 : ℝ) + 2) * (K₀ ^ 2 * r₀ ^ #c.2.2.1) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (transPathTargets_weight_le ρ u c p) (by positivity)
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          4 * ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * (((k : ℝ) + 2) * (K₀ ^ 2 * r₀ ^ k)) :=
          sum_allWalkCodes_le N (fun _ k ↦ ((k : ℝ) + 2) * (K₀ ^ 2 * r₀ ^ k))
            (fun _ _ ↦ by positivity)
    _ ≤ ∑ _n ∈ Finset.range (N + 1),
          4 * K₀ ^ 2 * ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by
            have := Finset.mem_range.mp hn; exact_mod_cast (by omega : n ≤ N)
          have hterm : ∀ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (2 : ℝ) ^ k * (((k : ℝ) + 2) * (K₀ ^ 2 * r₀ ^ k)) =
                K₀ ^ 2 * ((k : ℝ) * ((Nat.choose n k : ℝ) * Q ^ k) +
                  2 * ((Nat.choose n k : ℝ) * Q ^ k)) := fun k _ ↦ by
            dsimp only [Q]; rw [mul_pow]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have h1 := sum_mul_choose_mul_pow_le n hQ
          have h2 := sum_choose_mul_pow_le_exp n hQ
          have hsum_n : (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((Nat.choose n k : ℝ) * Q ^ k)) +
              2 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * Q ^ k ≤
              ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q) := by
            have hexp : Real.exp ((n : ℝ) * Q) ≤ Real.exp ((N : ℝ) * Q) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn_le hQ)
            have hlin : (n : ℝ) * Q + 2 ≤ (N : ℝ) * Q + 2 := by
              nlinarith [mul_le_mul_of_nonneg_right hn_le hQ]
            have hcomb : ((n : ℝ) * Q + 2) * Real.exp ((n : ℝ) * Q) ≤
                ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q) :=
              mul_le_mul hlin hexp (Real.exp_nonneg _) (by positivity)
            have h1' : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((Nat.choose n k : ℝ) * Q ^ k) ≤
                (n : ℝ) * Q * Real.exp ((n : ℝ) * Q) := by
              simpa [mul_assoc] using h1
            linarith
          have := mul_le_mul_of_nonneg_left hsum_n (show 0 ≤ 4 * K₀ ^ 2 by positivity)
          linarith
    _ = 4 * ((N : ℝ) + 1) * K₀ ^ 2 * ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma card_Icc_sym (M : ℕ) : #(Finset.Icc (-(M : ℤ)) (M : ℤ)) = 2 * M + 1 := by
  rw [Int.card_Icc]; omega

private lemma probReal_biUnion_le_const {α : Type*} (p : unitInterval) (s : Finset α)
    (E : α → Set (Set (ℤ × ℤ))) {C : ℝ}
    (hE : ∀ a ∈ s, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E a) ≤ C) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ a ∈ s, E a) ≤ (#s : ℝ) * C :=
  (probReal_biUnion_finset_le p s E).trans <|
    (Finset.sum_le_sum hE).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma probReal_biUnion_closePar_le {ρ M : ℕ} (p : unitInterval) {C : ℝ} (hC : 0 ≤ C)
    (E : ℤ → ℤ → Set (Set (ℤ × ℤ)))
    (hE : ∀ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ y₂ ∈ closePar ρ y₁,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E y₁ y₂) ≤ C) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁, E y₁ y₂) ≤
      (2 * (M : ℝ) + 1) * (10 * (ρ : ℝ) + 1) * C := by
  refine (probReal_biUnion_le_const p _ _ (C := (10 * (ρ : ℝ) + 1) * C) fun y₁ hy₁ ↦ ?_).trans_eq ?_
  · refine (probReal_biUnion_le_const p _ _ fun y₂ hy₂ ↦ hE y₁ hy₁ y₂ hy₂).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_closePar_le ρ y₁) hC
  · rw [card_Icc_sym]; push_cast; ring

private lemma probReal_biUnion_rowBox_le {M : ℕ} (y : ℤ) (p : unitInterval) {C : ℝ}
    (E : ℤ × ℤ → Set (Set (ℤ × ℤ)))
    (hE : ∀ u ∈ rowBox M y, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E u) ≤ C) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ u ∈ rowBox M y, E u) ≤
      (2 * (M : ℝ) + 1) * C := by
  refine (probReal_biUnion_le_const p _ _ hE).trans_eq ?_
  rw [card_rowBox]; push_cast; ring

private lemma probReal_biUnion_boxNhd_le {r : ℕ} (u : ℤ × ℤ) (p : unitInterval) {C : ℝ}
    (E : ℤ × ℤ → Set (Set (ℤ × ℤ)))
    (hE : ∀ z ∈ boxNhd r u, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E z) ≤ C) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ z ∈ boxNhd r u, E z) ≤
      (2 * (r : ℝ) + 1) ^ 2 * C := by
  refine (probReal_biUnion_le_const p _ _ hE).trans_eq ?_
  rw [card_boxNhd]; push_cast; ring

private lemma prob_eventStep2_le (ρ N : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventStep2 ρ N) ≤
      4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
        Real.exp ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ)))) := by
  rw [eventStep2_def]
  exact (probReal_biUnion_finset_le p _ _).trans
    ((Finset.sum_le_sum fun c _ ↦ prob_existsDistinctInTargets_le p _).trans
      (sum_transPath_weight_le ρ N (0, 0) p))

private lemma prob_eventBB_le (ρ M : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBB ρ M) ≤
      (2 * (M : ℝ) + 1) ^ 3 * (10 * (ρ : ℝ) + 1) * (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 4 := by
  rw [eventBB_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  refine (probReal_biUnion_closePar_le p
    (C := (2 * (M : ℝ) + 1) ^ 2 * (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 4) (by positivity) _
    fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p
    (C := (2 * (M : ℝ) + 1) * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 4)) _ fun u₁ _ ↦ ?_).trans_eq
    (by ring)
  refine probReal_biUnion_rowBox_le y₂ p _ fun u₂ _ ↦ ?_
  refine (prob_existsDistinctInTargets_le p _).trans_eq ?_
  simp [card_crossHorizNhd]; ring

private lemma prob_eventBBRBDisj_le (ρ M N : ℕ) (p : unitInterval) :
    let A₁ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      Real.exp ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))))
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBDisj ρ M N) ≤
      (2 * (M : ℝ) + 1) ^ 3 * (10 * (ρ : ℝ) + 1) * (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * A₁ := by
  intro A₁
  rw [eventBBRBDisj_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  refine (probReal_biUnion_closePar_le p
    (C := (2 * (M : ℝ) + 1) ^ 2 * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * A₁)) (by positivity) _
    fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p
    (C := (2 * (M : ℝ) + 1) * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * A₁)) _
    fun u₁ _ ↦ ?_).trans_eq (by ring)
  refine probReal_biUnion_rowBox_le y₂ p _ fun u₂ _ ↦ ?_
  refine (probReal_biUnion_finset_le p _ _).trans <|
    (Finset.sum_le_sum fun c _ ↦ prob_existsDistinctInTargets_le p _).trans ?_
  have hfac : ∀ c ∈ allWalkCodes N,
      (([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
          transPathTargets ρ u₂ c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod =
        ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3) *
          ((transPathTargets ρ u₂ c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod := fun c _ ↦ by
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Finset.card_singleton,
      card_crossHorizNhd]
    push_cast; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_transPath_weight_le ρ N u₂ p) (by positivity)

private lemma prob_eventBBRBHitStraight_le (ρ M : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBHitStraight ρ M) ≤
      (2 * (M : ℝ) + 1) ^ 2 * (10 * (ρ : ℝ) + 1) * (8 * (ρ : ℝ) + 1) ^ 2 *
        (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 := by
  rw [eventBBRBHitStraight_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  refine (probReal_biUnion_closePar_le p
    (C := (2 * (M : ℝ) + 1) * (8 * (ρ : ℝ) + 1) ^ 2 * (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3)
    (by positivity) _ fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p
    (C := (8 * (ρ : ℝ) + 1) ^ 2 * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3)) _
    fun u₁ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_boxNhd_le u₁ p (C := (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3) _
    fun z _ ↦ ?_).trans_eq (by push_cast; ring)
  refine (prob_existsDistinctInTargets_le p _).trans_eq ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Finset.card_singleton,
    card_crossHorizNhd]
  push_cast; ring

private lemma prob_eventBBRBHitTurn_le (ρ M N : ℕ) (p : unitInterval) :
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let S_w : ℝ := 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q)
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBHitTurn ρ M N) ≤
      (2 * (M : ℝ) + 1) ^ 3 * (10 * (ρ : ℝ) + 1) * (8 * (ρ : ℝ) + 1) ^ 2 *
        (4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * S_w := by
  intro Q S_w
  rw [eventBBRBHitTurn_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  refine (probReal_biUnion_closePar_le p
    (C := (2 * (M : ℝ) + 1) ^ 2 * (8 * (ρ : ℝ) + 1) ^ 2 *
      ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * S_w)) (by positivity) _
    fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p
    (C := (8 * (ρ : ℝ) + 1) ^ 2 *
      ((2 * (M : ℝ) + 1) * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * S_w))) _
    fun u₁ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_boxNhd_le u₁ p
    (C := (2 * (M : ℝ) + 1) * ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3 * S_w)) _
    fun z _ ↦ ?_).trans_eq (by push_cast; ring)
  refine probReal_biUnion_rowBox_le y₂ p _ fun u₂ _ ↦ ?_
  refine (probReal_biUnion_finset_le p _ _).trans <|
    (Finset.sum_le_sum fun c _ ↦ prob_existsDistinctInTargets_le p _).trans ?_
  have hfac : ∀ c ∈ suffixCodes N z u₂,
      (([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
          suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod =
        ((4 * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) ^ 3) *
          ((suffixTargets ρ z c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod := fun c _ ↦ by
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Finset.card_singleton,
      card_crossHorizNhd]
    push_cast; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (by simpa [S_w, Q, mul_assoc] using sum_suffixTargets_weight_le ρ N z u₂ p) (by positivity)

private lemma prob_eventRBRBDisj_le (ρ M N : ℕ) (p : unitInterval) :
    let A₁ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      Real.exp ((N : ℝ) * (2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))))
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventRBRBDisj ρ M N) ≤
      (2 * (M : ℝ) + 1) ^ 3 * (10 * (ρ : ℝ) + 1) * ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2 *
        A₁ ^ 2 := by
  intro A₁
  rw [eventRBRBDisj_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set K : ℝ := ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2
  refine (probReal_biUnion_closePar_le p (C := (2 * (M : ℝ) + 1) ^ 2 * (K * A₁ ^ 2))
    (by positivity) _ fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p (C := (2 * (M : ℝ) + 1) * (K * A₁ ^ 2)) _
    fun u₁ _ ↦ ?_).trans_eq (by ring)
  refine probReal_biUnion_rowBox_le y₂ p _ fun u₂ _ ↦ ?_
  refine (probReal_biUnion_finset_le p _ _).trans <|
    (Finset.sum_le_sum fun c₁ _ ↦ (probReal_biUnion_finset_le p _ _).trans <|
      Finset.sum_le_sum fun c₂ _ ↦ prob_existsDistinctInTargets_le p _).trans ?_
  let w₁ : ℕ × Fin 4 × Finset ℕ × Finset ℕ → ℝ := fun c ↦
    ((transPathTargets ρ u₁ c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
  let w₂ : ℕ × Fin 4 × Finset ℕ × Finset ℕ → ℝ := fun c ↦
    ((transPathTargets ρ u₂ c).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
  have hfac : ∀ c₁ ∈ allWalkCodes N, ∀ c₂ ∈ allWalkCodes N,
      (((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
          (crossHorizNhd (2 * ρ) u₂ :: transPathTargets ρ u₂ c₂)).map
        fun A ↦ (#A : ℝ) * (p : ℝ)).prod = K * (w₁ c₁ * w₂ c₂) := fun c₁ _ c₂ _ ↦ by
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.prod_cons, card_crossHorizNhd, K, w₁, w₂]; push_cast; ring
  rw [Finset.sum_congr rfl fun c₁ hc₁ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ hfac c₁ hc₁ c₂ hc₂]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
  have hw₂_nn : 0 ≤ ∑ c₂ ∈ allWalkCodes N, w₂ c₂ := Finset.sum_nonneg fun _ _ ↦
    List.prod_nonneg fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sum_transPath_weight_le ρ N u₁ p) (sum_transPath_weight_le ρ N u₂ p)
      hw₂_nn (by positivity))
    (by positivity)

private lemma prob_eventMergeStraight_le (ρ M N : ℕ) (p : unitInterval) :
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let A₂ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q)
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventMergeStraight ρ M N) ≤
      (2 * (M : ℝ) + 1) ^ 2 * (10 * (ρ : ℝ) + 1) * (8 * (ρ : ℝ) + 1) ^ 2 *
        ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2 * A₂ := by
  intro Q A₂
  rw [eventMergeStraight_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set K : ℝ := ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2
  set B : ℝ := (8 * (ρ : ℝ) + 1) ^ 2
  refine (probReal_biUnion_closePar_le p (C := (2 * (M : ℝ) + 1) * (B * K * A₂))
    (by positivity) _ fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine probReal_biUnion_rowBox_le y₁ p _ fun u₁ _ ↦ ?_
  have hc₁_le : ∀ c₁ ∈ allWalkCodes N,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ z ∈ mergeCands ρ u₁ c₁,
        {ξ₀ | ExistsDistinctInTargets ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
          [crossHorizNhd (2 * ρ) (z.1, y₂)]) ξ₀}) ≤
        (B * K) * (((#c₁.2.2.1 : ℝ) + 2) *
          ((transPathTargets ρ u₁ c₁).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod) := by
    intro c₁ _
    let W : ℝ := ((transPathTargets ρ u₁ c₁).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
    have hW_nn : 0 ≤ W := List.prod_nonneg fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
    refine (probReal_biUnion_le_const p _ _ (C := K * W) fun z _ ↦ ?_).trans ?_
    · refine (prob_existsDistinctInTargets_le p _).trans_eq ?_
      rw [List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        card_crossHorizNhd, K, W]; push_cast; ring
    · have hcard : (#(mergeCands ρ u₁ c₁) : ℝ) ≤ ((#c₁.2.2.1 : ℝ) + 2) * B := by
        dsimp only [B]; exact_mod_cast card_mergeCands_le ρ u₁ c₁
      calc
        (#(mergeCands ρ u₁ c₁) : ℝ) * (K * W)
          ≤ (((#c₁.2.2.1 : ℝ) + 2) * B) * (K * W) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (B * K) * (((#c₁.2.2.1 : ℝ) + 2) * W) := by ring
  refine (probReal_biUnion_finset_le p _ _).trans <| (Finset.sum_le_sum hc₁_le).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_transPath_weighted_le ρ N u₁ p) (by positivity)

private lemma prob_eventMergeTurn_le (ρ M N : ℕ) (p : unitInterval) :
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let A₂ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      ((N : ℝ) * Q + 2) * Real.exp ((N : ℝ) * Q)
    let S_w : ℝ := 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q)
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventMergeTurn ρ M N) ≤
      (2 * (M : ℝ) + 1) ^ 3 * (10 * (ρ : ℝ) + 1) * (8 * (ρ : ℝ) + 1) ^ 2 *
        ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2 * A₂ * S_w := by
  intro Q A₂ S_w
  rw [eventMergeTurn_def]
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set K : ℝ := ((4 * (ρ : ℝ) + 1) * (p : ℝ)) ^ 2
  set B : ℝ := (8 * (ρ : ℝ) + 1) ^ 2
  refine (probReal_biUnion_closePar_le p (C := (2 * (M : ℝ) + 1) ^ 2 * (B * K * A₂ * S_w))
    (by positivity) _ fun y₁ _ y₂ _ ↦ ?_).trans_eq (by ring)
  refine (probReal_biUnion_rowBox_le y₁ p (C := (2 * (M : ℝ) + 1) * B * K * S_w * A₂) _
    fun u₁ _ ↦ ?_).trans_eq (by ring)
  have hc₁_le : ∀ c₁ ∈ allWalkCodes N,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ z ∈ mergeCands ρ u₁ c₁,
        ⋃ u₂ ∈ rowBox M y₂, ⋃ c₂ ∈ suffixCodes N z u₂,
          {ξ₀ | ExistsDistinctInTargets ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
            (crossHorizNhd (2 * ρ) u₂ :: suffixTargets ρ z c₂)) ξ₀}) ≤
        ((2 * (M : ℝ) + 1) * B * K * S_w) * (((#c₁.2.2.1 : ℝ) + 2) *
          ((transPathTargets ρ u₁ c₁).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod) := by
    intro c₁ _
    let W : ℝ := ((transPathTargets ρ u₁ c₁).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
    have hW_nn : 0 ≤ W := List.prod_nonneg fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
    refine (probReal_biUnion_le_const p _ _ (C := (2 * (M : ℝ) + 1) * (K * W * S_w))
      fun z _ ↦ ?_).trans ?_
    · refine probReal_biUnion_rowBox_le y₂ p _ fun u₂ _ ↦ ?_
      refine (probReal_biUnion_finset_le p _ _).trans <|
        (Finset.sum_le_sum fun c₂ _ ↦ prob_existsDistinctInTargets_le p _).trans ?_
      have hfac : ∀ c₂ ∈ suffixCodes N z u₂,
          (((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
              (crossHorizNhd (2 * ρ) u₂ :: suffixTargets ρ z c₂)).map
            fun A ↦ (#A : ℝ) * (p : ℝ)).prod =
          (K * W) * ((suffixTargets ρ z c₂).map fun A ↦ (#A : ℝ) * (p : ℝ)).prod := fun c₂ _ ↦ by
        rw [List.map_append, List.prod_append]
        simp only [List.map_cons, List.prod_cons, card_crossHorizNhd, K, W]; push_cast; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa [S_w, Q, mul_assoc] using sum_suffixTargets_weight_le ρ N z u₂ p) (by positivity)
    · have hcard : (#(mergeCands ρ u₁ c₁) : ℝ) ≤ ((#c₁.2.2.1 : ℝ) + 2) * B := by
        dsimp only [B]; exact_mod_cast card_mergeCands_le ρ u₁ c₁
      calc
        (#(mergeCands ρ u₁ c₁) : ℝ) * ((2 * (M : ℝ) + 1) * (K * W * S_w))
          ≤ (((#c₁.2.2.1 : ℝ) + 2) * B) * ((2 * (M : ℝ) + 1) * (K * W * S_w)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((2 * (M : ℝ) + 1) * B * K * S_w) * (((#c₁.2.2.1 : ℝ) + 2) * W) := by ring
  refine (probReal_biUnion_finset_le p _ _).trans <| (Finset.sum_le_sum hc₁_le).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_transPath_weighted_le ρ N u₁ p) (by positivity)

private lemma prob_horizCloseSatEvent_le (ρ M N : ℕ) (p : unitInterval) :
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let A₁ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      Real.exp ((N : ℝ) * Q)
    let A₂ : ℝ := A₁ * ((N : ℝ) * Q + 2)
    let S_w : ℝ := 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q)
    let R : ℝ := 2 * (M : ℝ) + 1
    let C_par : ℝ := 10 * (ρ : ℝ) + 1
    let B : ℝ := (8 * (ρ : ℝ) + 1) ^ 2
    let K : ℝ := 4 * (ρ : ℝ) + 1
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (HorizCloseSatEvent ρ M N) ≤
      R ^ 3 * C_par * K ^ 2 * (p : ℝ) ^ 4 +
      R ^ 3 * C_par * K ^ 2 * (p : ℝ) ^ 3 * A₁ +
      R ^ 2 * C_par * B * K ^ 2 * (p : ℝ) ^ 3 +
      R ^ 3 * C_par * B * K ^ 2 * (p : ℝ) ^ 3 * S_w +
      R ^ 3 * C_par * (K * (p : ℝ)) ^ 2 * A₁ ^ 2 +
      R ^ 2 * C_par * B * (K * (p : ℝ)) ^ 2 * A₂ +
      R ^ 3 * C_par * B * (K * (p : ℝ)) ^ 2 * A₂ * S_w := by
  intro Q A₁ A₂ S_w R C_par B K
  rw [horizCloseSatEvent_def]
  have hu := fun (X Y : Set (Set (ℤ × ℤ))) ↦
    measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) X Y
  have hle : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      (EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪ EventBBRBHitTurn ρ M N ∪
        EventRBRBDisj ρ M N ∪ EventMergeStraight ρ M N ∪ EventMergeTurn ρ M N) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBB ρ M) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBDisj ρ M N) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBHitStraight ρ M) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventBBRBHitTurn ρ M N) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventRBRBDisj ρ M N) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventMergeStraight ρ M N) +
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (EventMergeTurn ρ M N) := by
    linarith [hu (EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪
        EventBBRBHitTurn ρ M N ∪ EventRBRBDisj ρ M N ∪ EventMergeStraight ρ M N)
        (EventMergeTurn ρ M N),
      hu (EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪
        EventBBRBHitTurn ρ M N ∪ EventRBRBDisj ρ M N) (EventMergeStraight ρ M N),
      hu (EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪
        EventBBRBHitTurn ρ M N) (EventRBRBDisj ρ M N),
      hu (EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M) (EventBBRBHitTurn ρ M N),
      hu (EventBB ρ M ∪ EventBBRBDisj ρ M N) (EventBBRBHitStraight ρ M),
      hu (EventBB ρ M) (EventBBRBDisj ρ M N)]
  have hA₂ : A₂ = 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 * ((N : ℝ) * Q + 2) *
      Real.exp ((N : ℝ) * Q) := by dsimp only [A₂, A₁]; ring
  have h1 := prob_eventBB_le ρ M p
  have h2 := prob_eventBBRBDisj_le ρ M N p
  have h3 := prob_eventBBRBHitStraight_le ρ M p
  have h4 := prob_eventBBRBHitTurn_le ρ M N p
  have h5 := prob_eventRBRBDisj_le ρ M N p
  have h6 := prob_eventMergeStraight_le ρ M N p
  have h7 := prob_eventMergeTurn_le ρ M N p
  dsimp only at h2 h4 h5 h6 h7
  rw [hA₂]
  linarith

/-- Master non-asymptotic probability upper bound for origin occupation by time $t \ge 1$ in
symmetric line growth with $r = s = 2$. -/
theorem prob_origin_mem_crossGrowth_lineGrowthTwo_le (ρ t : ℕ) (ht : 1 ≤ t) (p : unitInterval) :
    let M : ℕ := 2 * ρ * t
    let N : ℕ := t * ρ
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let A₁ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 *
      Real.exp ((N : ℝ) * Q)
    let A₂ : ℝ := A₁ * ((N : ℝ) * Q + 2)
    let S_w : ℝ := 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q)
    let R : ℝ := 2 * (M : ℝ) + 1
    let C_par : ℝ := 10 * (ρ : ℝ) + 1
    let B : ℝ := (8 * (ρ : ℝ) + 1) ^ 2
    let K : ℝ := 4 * (ρ : ℝ) + 1
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ t} ≤
      (p : ℝ) + A₁ + 2 * (
        R ^ 3 * C_par * K ^ 2 * (p : ℝ) ^ 4 +
        R ^ 3 * C_par * K ^ 2 * (p : ℝ) ^ 3 * A₁ +
        R ^ 2 * C_par * B * K ^ 2 * (p : ℝ) ^ 3 +
        R ^ 3 * C_par * B * K ^ 2 * (p : ℝ) ^ 3 * S_w +
        R ^ 3 * C_par * (K * (p : ℝ)) ^ 2 * A₁ ^ 2 +
        R ^ 2 * C_par * B * (K * (p : ℝ)) ^ 2 * A₂ +
        R ^ 3 * C_par * B * (K * (p : ℝ)) ^ 2 * A₂ * S_w) := by
  intro M N Q A₁ A₂ S_w R C_par B K
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have hsub : {ξ₀ : Set (ℤ × ℤ) |
      ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ t} ⊆
      ({ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} ∪ EventStep2 ρ N) ∪
        (HorizCloseSatEvent ρ M N ∪ (Set.image Prod.swap ⁻¹' HorizCloseSatEvent ρ M N)) := by
    intro ξ₀ h0
    rcases origin_mem_crossGrowth_dichotomy ht h0 with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)
  have hswap : μ.real (Set.image Prod.swap ⁻¹' HorizCloseSatEvent ρ M N) =
      μ.real (HorizCloseSatEvent ρ M N) := by
    have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
      measurable_image_set_of_injective Prod.swap_injective
    have hmap := map_image_setBernoulli_univ_of_bijective
      (Prod.swap_bijective : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ)) p
    calc
      μ.real (Set.image Prod.swap ⁻¹' HorizCloseSatEvent ρ M N)
        = (μ.map (Set.image Prod.swap)).real (HorizCloseSatEvent ρ M N) :=
            (map_measureReal_apply hmeas (measurableSet_horizCloseSatEvent ρ M N)).symm
      _ = μ.real (HorizCloseSatEvent ρ M N) := by rw [hmap]
  have hmono : μ.real {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ t} ≤
      μ.real {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} + μ.real (EventStep2 ρ N) +
        2 * μ.real (HorizCloseSatEvent ρ M N) := by
    have h1 := measureReal_mono (μ := μ) hsub
    have h2 := measureReal_union_le (μ := μ)
      ({ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} ∪ EventStep2 ρ N)
      (HorizCloseSatEvent ρ M N ∪ (Set.image Prod.swap ⁻¹' HorizCloseSatEvent ρ M N))
    have h3 := measureReal_union_le (μ := μ) {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} (EventStep2 ρ N)
    have h4 := measureReal_union_le (μ := μ) (HorizCloseSatEvent ρ M N)
      (Set.image Prod.swap ⁻¹' HorizCloseSatEvent ρ M N)
    linarith [hswap]
  have h0_eq : μ.real {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} = (p : ℝ) := probReal_mem_site p (0, 0)
  have hstep2 := prob_eventStep2_le ρ N p
  have hhoriz := prob_horizCloseSatEvent_le ρ M N p
  dsimp only at hhoriz
  linarith

end QuantitativeProbBounds

/-! ### 2. Asymptotic hitting-time lower bound -/

section HittingTimeLowerBound

private lemma tendsto_rpow_half_mul_log_pow_six :
    Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (1 / 2 : ℝ) * (Real.log (1 / (p : ℝ))) ^ 6)
      smallProbFilter (nhds 0) := by
  have htend_inv : Tendsto (fun p : unitInterval ↦ 1 / (p : ℝ)) smallProbFilter atTop := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_nhdsGT_zero.comp tendsto_coe_smallProbFilter
  have hlog_o : (fun p : unitInterval ↦ Real.log (1 / (p : ℝ))) =o[smallProbFilter]
      (fun p : unitInterval ↦ (1 / (p : ℝ)) ^ (1 / 12 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / 12)).comp_tendsto htend_inv
  have hpow_o : (fun p : unitInterval ↦ (Real.log (1 / (p : ℝ))) ^ 6) =o[smallProbFilter]
      (fun p : unitInterval ↦ ((1 / (p : ℝ)) ^ (1 / 12 : ℝ)) ^ 6) := hlog_o.pow (n := 6) (by decide)
  have hdiv : Tendsto (fun p : unitInterval ↦
      (Real.log (1 / (p : ℝ))) ^ 6 / ((1 / (p : ℝ)) ^ (1 / 12 : ℝ)) ^ 6)
      smallProbFilter (nhds 0) := hpow_o.tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp0
  have hden : ((1 / (p : ℝ)) ^ (1 / 12 : ℝ)) ^ (6 : ℕ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 / (p : ℝ)), one_div,
      Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
    congr 1; norm_num
  rw [hden, div_eq_mul_inv, ← Real.rpow_neg hp0.le, neg_neg, mul_comm]

private lemma eventually_pos_hit_scale_two :
    ∀ᶠ p : unitInterval in smallProbFilter,
      0 < (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ)) := by
  filter_upwards [eventually_pos_smallProbFilter, eventually_lt_one_smallProbFilter] with p hp0 hp1
  exact mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.log_pos (one_lt_one_div hp0 hp1))

private lemma seven_term_bound {p L R A₁ A₂ S_w C_par B K D_R D_A1 D_A2 D_Sw : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hL1 : 1 ≤ L)
    (hC_par : 0 ≤ C_par) (hB : 0 ≤ B)
    (hDR : 0 ≤ D_R) (hDA1 : 0 ≤ D_A1) (hDA2 : 0 ≤ D_A2) (hDSw : 0 ≤ D_Sw)
    (hR0 : 0 ≤ R) (hA10 : 0 ≤ A₁) (hA20 : 0 ≤ A₂) (hSw0 : 0 ≤ S_w)
    (hR : R ≤ D_R * (p⁻¹ * L))
    (hA1 : A₁ ≤ D_A1 * p ^ (3 / 4 : ℝ) * L)
    (hA2 : A₂ ≤ D_A2 * p ^ (3 / 4 : ℝ) * L ^ 2)
    (hSw : S_w ≤ D_Sw * p ^ (3 / 4 : ℝ) * L) :
    p + A₁ + 2 * (
      R ^ 3 * C_par * K ^ 2 * p ^ 4 +
      R ^ 3 * C_par * K ^ 2 * p ^ 3 * A₁ +
      R ^ 2 * C_par * B * K ^ 2 * p ^ 3 +
      R ^ 3 * C_par * B * K ^ 2 * p ^ 3 * S_w +
      R ^ 3 * C_par * (K * p) ^ 2 * A₁ ^ 2 +
      R ^ 2 * C_par * B * (K * p) ^ 2 * A₂ +
      R ^ 3 * C_par * B * (K * p) ^ 2 * A₂ * S_w) ≤
    (1 + D_A1 + 2 * (
      D_R ^ 3 * C_par * K ^ 2 +
      D_R ^ 3 * C_par * K ^ 2 * D_A1 +
      D_R ^ 2 * C_par * B * K ^ 2 +
      D_R ^ 3 * C_par * B * K ^ 2 * D_Sw +
      D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2 +
      D_R ^ 2 * C_par * B * K ^ 2 * D_A2 +
      D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw)) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
  have hpow_le : ∀ {α β : ℝ}, β ≤ α → p ^ α ≤ p ^ β := fun hba ↦
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hba
  have hL_pow : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun hab ↦ pow_le_pow_right₀ hL1 hab
  have hU_of : ∀ {α : ℝ} {k : ℕ}, 1 / 2 ≤ α → k ≤ 6 → p ^ α * L ^ k ≤ p ^ (1 / 2 : ℝ) * L ^ 6 :=
    fun hα hk ↦ mul_le_mul (hpow_le hα) (hL_pow hk) (by positivity) (by positivity)
  have hR2_le : R ^ 2 ≤ D_R ^ 2 * p⁻¹ ^ 2 * L ^ 2 := by
    simpa [mul_pow, mul_assoc] using pow_le_pow_left₀ hR0 hR 2
  have hR3_le : R ^ 3 ≤ D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3 := by
    simpa [mul_pow, mul_assoc] using pow_le_pow_left₀ hR0 hR 3
  have hA1sq_le : A₁ ^ 2 ≤ D_A1 ^ 2 * p ^ (3 / 2 : ℝ) * L ^ 2 := by
    have hsq : (p ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = p ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; norm_num
    simpa [mul_pow, hsq, mul_assoc] using pow_le_pow_left₀ hA10 hA1 2
  have hpinv3_p4 : p⁻¹ ^ 3 * p ^ 4 = p := by field_simp [hp0.ne']
  have hpinv3_p3 : p⁻¹ ^ 3 * p ^ 3 = 1 := by field_simp [hp0.ne']
  have hpinv2_p3 : p⁻¹ ^ 2 * p ^ 3 = p := by field_simp [hp0.ne']
  have hpinv2_p2 : p⁻¹ ^ 2 * p ^ 2 = 1 := by field_simp [hp0.ne']
  have hpinv3_p2_32 : p⁻¹ ^ 3 * p ^ 2 * p ^ (3 / 2 : ℝ) = p ^ (1 / 2 : ℝ) := by
    have h1 : p⁻¹ ^ 3 * p ^ 2 = p ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; field_simp [hp0.ne']
    rw [h1, ← Real.rpow_add hp0]; congr 1; norm_num
  have h34_34 : p ^ (3 / 4 : ℝ) * p ^ (3 / 4 : ℝ) = p ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hp0]; congr 1; norm_num
  have hp_U : p ≤ p ^ (1 / 2 : ℝ) * L ^ 6 := by
    simpa [Real.rpow_one] using hU_of (α := 1) (k := 0) (by norm_num) (by omega)
  have hA1_U : A₁ ≤ D_A1 * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
    (by simpa [mul_assoc] using hA1 : A₁ ≤ D_A1 * (p ^ (3 / 4 : ℝ) * L ^ 1)).trans
      (mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) hDA1)
  have ht1 : R ^ 3 * C_par * K ^ 2 * p ^ 4 ≤
      (D_R ^ 3 * C_par * K ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 3 * C_par * K ^ 2 * p ^ 4
        ≤ (D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3) * C_par * K ^ 2 * p ^ 4 := by gcongr
      _ = (D_R ^ 3 * C_par * K ^ 2) * ((p⁻¹ ^ 3 * p ^ 4) * L ^ 3) := by ring
      _ = (D_R ^ 3 * C_par * K ^ 2) * (p ^ (1 : ℝ) * L ^ 3) := by rw [hpinv3_p4, Real.rpow_one]
      _ ≤ (D_R ^ 3 * C_par * K ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) (by positivity)
  have ht2 : R ^ 3 * C_par * K ^ 2 * p ^ 3 * A₁ ≤
      (D_R ^ 3 * C_par * K ^ 2 * D_A1) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 3 * C_par * K ^ 2 * p ^ 3 * A₁
        ≤ (D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3) * C_par * K ^ 2 * p ^ 3 *
            (D_A1 * p ^ (3 / 4 : ℝ) * L) := by gcongr
      _ = (D_R ^ 3 * C_par * K ^ 2 * D_A1) * ((p⁻¹ ^ 3 * p ^ 3) * (p ^ (3 / 4 : ℝ) * L ^ 4)) := by
            ring
      _ = (D_R ^ 3 * C_par * K ^ 2 * D_A1) * (p ^ (3 / 4 : ℝ) * L ^ 4) := by rw [hpinv3_p3, one_mul]
      _ ≤ (D_R ^ 3 * C_par * K ^ 2 * D_A1) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) (by positivity)
  have ht3 : R ^ 2 * C_par * B * K ^ 2 * p ^ 3 ≤
      (D_R ^ 2 * C_par * B * K ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 2 * C_par * B * K ^ 2 * p ^ 3
        ≤ (D_R ^ 2 * p⁻¹ ^ 2 * L ^ 2) * C_par * B * K ^ 2 * p ^ 3 := by gcongr
      _ = (D_R ^ 2 * C_par * B * K ^ 2) * ((p⁻¹ ^ 2 * p ^ 3) * L ^ 2) := by ring
      _ = (D_R ^ 2 * C_par * B * K ^ 2) * (p ^ (1 : ℝ) * L ^ 2) := by rw [hpinv2_p3, Real.rpow_one]
      _ ≤ (D_R ^ 2 * C_par * B * K ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) (by positivity)
  have ht4 : R ^ 3 * C_par * B * K ^ 2 * p ^ 3 * S_w ≤
      (D_R ^ 3 * C_par * B * K ^ 2 * D_Sw) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 3 * C_par * B * K ^ 2 * p ^ 3 * S_w
        ≤ (D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3) * C_par * B * K ^ 2 * p ^ 3 *
            (D_Sw * p ^ (3 / 4 : ℝ) * L) := by gcongr
      _ = (D_R ^ 3 * C_par * B * K ^ 2 * D_Sw) *
            ((p⁻¹ ^ 3 * p ^ 3) * (p ^ (3 / 4 : ℝ) * L ^ 4)) := by ring
      _ = (D_R ^ 3 * C_par * B * K ^ 2 * D_Sw) * (p ^ (3 / 4 : ℝ) * L ^ 4) := by
            rw [hpinv3_p3, one_mul]
      _ ≤ (D_R ^ 3 * C_par * B * K ^ 2 * D_Sw) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) (by positivity)
  have ht5 : R ^ 3 * C_par * (K * p) ^ 2 * A₁ ^ 2 ≤
      (D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 3 * C_par * (K * p) ^ 2 * A₁ ^ 2
        ≤ (D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3) * C_par * (K * p) ^ 2 *
            (D_A1 ^ 2 * p ^ (3 / 2 : ℝ) * L ^ 2) := by gcongr
      _ = (D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2) *
            ((p⁻¹ ^ 3 * p ^ 2 * p ^ (3 / 2 : ℝ)) * L ^ 5) := by ring
      _ = (D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 5) := by rw [hpinv3_p2_32]
      _ ≤ (D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of le_rfl (by omega)) (by positivity)
  have ht6 : R ^ 2 * C_par * B * (K * p) ^ 2 * A₂ ≤
      (D_R ^ 2 * C_par * B * K ^ 2 * D_A2) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 2 * C_par * B * (K * p) ^ 2 * A₂
        ≤ (D_R ^ 2 * p⁻¹ ^ 2 * L ^ 2) * C_par * B * (K * p) ^ 2 *
            (D_A2 * p ^ (3 / 4 : ℝ) * L ^ 2) := by gcongr
      _ = (D_R ^ 2 * C_par * B * K ^ 2 * D_A2) *
            ((p⁻¹ ^ 2 * p ^ 2) * (p ^ (3 / 4 : ℝ) * L ^ 4)) := by ring
      _ = (D_R ^ 2 * C_par * B * K ^ 2 * D_A2) * (p ^ (3 / 4 : ℝ) * L ^ 4) := by
            rw [hpinv2_p2, one_mul]
      _ ≤ (D_R ^ 2 * C_par * B * K ^ 2 * D_A2) * (p ^ (1 / 2 : ℝ) * L ^ 6) :=
            mul_le_mul_of_nonneg_left (hU_of (by norm_num) (by omega)) (by positivity)
  have ht7 : R ^ 3 * C_par * B * (K * p) ^ 2 * A₂ * S_w ≤
      (D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
    calc
      R ^ 3 * C_par * B * (K * p) ^ 2 * A₂ * S_w
        ≤ (D_R ^ 3 * p⁻¹ ^ 3 * L ^ 3) * C_par * B * (K * p) ^ 2 *
            (D_A2 * p ^ (3 / 4 : ℝ) * L ^ 2) * (D_Sw * p ^ (3 / 4 : ℝ) * L) := by gcongr
      _ = (D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw) *
            ((p⁻¹ ^ 3 * p ^ 2 * (p ^ (3 / 4 : ℝ) * p ^ (3 / 4 : ℝ))) * L ^ 6) := by ring
      _ = (D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw) * (p ^ (1 / 2 : ℝ) * L ^ 6) := by
            rw [h34_34, hpinv3_p2_32]
  linarith

/-- For `1 ≤ ρ`, if `t(p) ≤ (8 ρ (8 ρ + 2))⁻¹ p⁻¹ log(1 / p)` eventually along `smallProbFilter`,
then `ℙ_p(0 ∈ ξ_{t(p)}) → 0` for symmetric line growth with `r = s = 2`. -/
theorem tendsto_prob_origin_mem_crossGrowth_lineGrowthTwo_zero {ρ : ℕ} (hρ : 1 ≤ ρ)
    {t : unitInterval → ℕ}
    (ht : ∀ᶠ p : unitInterval in smallProbFilter,
      (t p : ℝ) ≤ (1 / (8 * (ρ : ℝ) * (8 * (ρ : ℝ) + 2))) *
        ((p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ)))) :
    Tendsto (fun p : unitInterval ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ (t p)})
      smallProbFilter (nhds 0) := by
  let cρ : ℝ := 1 / (8 * (ρ : ℝ) * (8 * (ρ : ℝ) + 2))
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  let K : ℝ := 4 * (ρ : ℝ) + 1
  let K₀ : ℝ := 4 * (ρ : ℝ) + 2
  let C_par : ℝ := 10 * (ρ : ℝ) + 1
  let B : ℝ := (8 * (ρ : ℝ) + 1) ^ 2
  let D_N : ℝ := (ρ : ℝ) * cρ + 1
  let D_R : ℝ := 4 * (ρ : ℝ) * cρ + 1
  let D_A1 : ℝ := 4 * D_N * K₀ ^ 2
  let D_A2 : ℝ := 3 * D_A1
  let D_Q : ℝ := 2 * (8 * (ρ : ℝ) + 2)
  let D_Sw : ℝ := 4 * (D_Q + D_N * D_Q ^ 2)
  let C_tot : ℝ := 1 + D_A1 + 2 * (
    D_R ^ 3 * C_par * K ^ 2 +
    D_R ^ 3 * C_par * K ^ 2 * D_A1 +
    D_R ^ 2 * C_par * B * K ^ 2 +
    D_R ^ 3 * C_par * B * K ^ 2 * D_Sw +
    D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2 +
    D_R ^ 2 * C_par * B * K ^ 2 * D_A2 +
    D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw)
  have hdom : Tendsto (fun p : unitInterval ↦
      C_tot * ((p : ℝ) ^ (1 / 2 : ℝ) * (Real.log (1 / (p : ℝ))) ^ 6))
      smallProbFilter (nhds 0) := by
    simpa using tendsto_rpow_half_mul_log_pow_six.const_mul C_tot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_lt_smallProbFilter (by positivity : (0 : ℝ) < 1 / Real.exp 1), ht] with
    p hp0 hpe htp
  have hp1 : (p : ℝ) < 1 := hpe.trans (by
    rw [div_lt_one (Real.exp_pos 1)]; exact Real.one_lt_exp_iff.mpr zero_lt_one)
  let L : ℝ := Real.log (1 / (p : ℝ))
  have hL1 : 1 ≤ L := by
    have he_le : Real.exp 1 ≤ 1 / (p : ℝ) := (le_div_iff₀ hp0).mpr (by
      have h := (lt_div_iff₀ (Real.exp_pos 1)).mp hpe; linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he_le)
  have hp_inv_ge1 : 1 ≤ (p : ℝ)⁻¹ := (one_le_inv₀ hp0).mpr hp1.le
  have hpL_ge1 : 1 ≤ (p : ℝ)⁻¹ * L := by nlinarith
  by_cases ht0 : t p = 0
  · rw [ht0]
    have heq : {ξ₀ : Set (ℤ × ℤ) |
        ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ 0} =
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} := by ext ξ₀; simp [crossGrowth_zero]
    rw [heq, probReal_mem_site]
    have hC1 : 1 ≤ C_tot := by
      dsimp only [C_tot]; linarith [show 0 ≤ D_A1 + 2 * (
        D_R ^ 3 * C_par * K ^ 2 + D_R ^ 3 * C_par * K ^ 2 * D_A1 +
        D_R ^ 2 * C_par * B * K ^ 2 + D_R ^ 3 * C_par * B * K ^ 2 * D_Sw +
        D_R ^ 3 * C_par * K ^ 2 * D_A1 ^ 2 + D_R ^ 2 * C_par * B * K ^ 2 * D_A2 +
        D_R ^ 3 * C_par * B * K ^ 2 * D_A2 * D_Sw) by positivity]
    have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) * L ^ 6 := by
      have h1 : (p : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      exact h1.trans (by
        simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 : 1 ≤ L ^ 6)
          (Real.rpow_nonneg hp0.le (1 / 2 : ℝ)))
    exact hp_le.trans (le_mul_of_one_le_left (by positivity) hC1)
  · have ht1 : 1 ≤ t p := Nat.one_le_iff_ne_zero.mpr ht0
    let M : ℕ := 2 * ρ * t p
    let N : ℕ := t p * ρ
    let Q : ℝ := 2 * ((8 * (ρ : ℝ) + 2) * (p : ℝ))
    let A₁ : ℝ := 4 * ((N : ℝ) + 1) * ((4 * (ρ : ℝ) + 2) * (p : ℝ)) ^ 2 * Real.exp ((N : ℝ) * Q)
    let A₂ : ℝ := A₁ * ((N : ℝ) * Q + 2)
    let S_w : ℝ := 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q)
    let R : ℝ := 2 * (M : ℝ) + 1
    have hQ_eq : Q = D_Q * (p : ℝ) := by dsimp only [Q, D_Q]; ring
    have htp' : (t p : ℝ) ≤ cρ * ((p : ℝ)⁻¹ * L) := by
      simpa [Real.rpow_neg_one, cρ, L] using htp
    have hN_le : (N : ℝ) + 1 ≤ D_N * ((p : ℝ)⁻¹ * L) := by
      have hNc : (N : ℝ) = (t p : ℝ) * (ρ : ℝ) := by simp only [N, Nat.cast_mul]
      have h1 := mul_le_mul_of_nonneg_right htp' hρ_pos.le
      rw [hNc]; dsimp only [D_N]; linarith
    have hR_le : R ≤ D_R * ((p : ℝ)⁻¹ * L) := by
      have hMc : (M : ℝ) = 2 * (ρ : ℝ) * (t p : ℝ) := by simp only [M, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := mul_le_mul_of_nonneg_left htp' (show (0 : ℝ) ≤ 4 * (ρ : ℝ) by positivity)
      dsimp only [R, D_R]; rw [hMc]; linarith
    have hNQ_le : (N : ℝ) * Q ≤ (1 / 4 : ℝ) * L := by
      have hNc : (N : ℝ) = (t p : ℝ) * (ρ : ℝ) := by simp only [N, Nat.cast_mul]
      rw [hNc, hQ_eq]
      have hmul : (t p : ℝ) * (p : ℝ) ≤ cρ * L := by
        have h1 := mul_le_mul_of_nonneg_right htp' hp0.le
        have h2 : cρ * ((p : ℝ)⁻¹ * L) * (p : ℝ) = cρ * L := by field_simp [hp0.ne']
        linarith
      have hcancel : (ρ : ℝ) * D_Q * cρ = 1 / 4 := by dsimp only [D_Q, cρ]; field_simp; ring
      calc
        (t p : ℝ) * (ρ : ℝ) * (D_Q * (p : ℝ))
          = ((ρ : ℝ) * D_Q) * ((t p : ℝ) * (p : ℝ)) := by ring
        _ ≤ ((ρ : ℝ) * D_Q) * (cρ * L) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ((ρ : ℝ) * D_Q * cρ) * L := by ring
        _ = (1 / 4 : ℝ) * L := by rw [hcancel]
    have hexp_le : Real.exp ((N : ℝ) * Q) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc
        Real.exp ((N : ℝ) * Q) ≤ Real.exp ((1 / 4 : ℝ) * L) := Real.exp_le_exp.mpr hNQ_le
        _ = (1 / (p : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / (p : ℝ)), mul_comm]
        _ = (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
    have hp_mul_34 :
        (p : ℝ)⁻¹ * (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) = (p : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (p : ℝ)⁻¹ * (p : ℝ) ^ 2 = (p : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one, sq]; field_simp [hp0.ne']
      rw [h1, ← Real.rpow_add hp0]; congr 1; norm_num
    have hA1_le : A₁ ≤ D_A1 * (p : ℝ) ^ (3 / 4 : ℝ) * L := by
      calc
        A₁ = 4 * ((N : ℝ) + 1) * K₀ ^ 2 * (p : ℝ) ^ 2 * Real.exp ((N : ℝ) * Q) := by
              dsimp only [A₁, K₀]; ring
        _ ≤ 4 * (D_N * ((p : ℝ)⁻¹ * L)) * K₀ ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
              refine mul_le_mul ?_ hexp_le (Real.exp_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hN_le (by norm_num)) (by positivity)) (by positivity)
        _ = D_A1 * ((p : ℝ)⁻¹ * (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 4 : ℝ))) * L := by
              dsimp only [D_A1]; ring
        _ = D_A1 * (p : ℝ) ^ (3 / 4 : ℝ) * L := by rw [hp_mul_34]
    have hA2_le : A₂ ≤ D_A2 * (p : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
      calc
        A₂ = A₁ * ((N : ℝ) * Q + 2) := rfl
        _ ≤ (D_A1 * (p : ℝ) ^ (3 / 4 : ℝ) * L) * (3 * L) :=
            mul_le_mul hA1_le (by linarith) (by positivity) (by positivity)
        _ = D_A2 * (p : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by dsimp only [D_A2]; ring
    have hQsum_le : Q + ((N : ℝ) + 1) * Q ^ 2 ≤ (D_Q + D_N * D_Q ^ 2) * (p : ℝ) * L := by
      have hq1 : Q ≤ D_Q * (p : ℝ) * L := by
        rw [hQ_eq]; simpa using mul_le_mul_of_nonneg_left hL1 (show 0 ≤ D_Q * (p : ℝ) by positivity)
      have hq2 : ((N : ℝ) + 1) * Q ^ 2 ≤ D_N * D_Q ^ 2 * (p : ℝ) * L := by
        calc
          ((N : ℝ) + 1) * Q ^ 2 ≤ (D_N * ((p : ℝ)⁻¹ * L)) * (D_Q * (p : ℝ)) ^ 2 := by
              rw [hQ_eq]; exact mul_le_mul_of_nonneg_right hN_le (by positivity)
          _ = D_N * D_Q ^ 2 * ((p : ℝ)⁻¹ * (p : ℝ) ^ 2) * L := by ring
          _ = D_N * D_Q ^ 2 * (p : ℝ) * L := by
              have : (p : ℝ)⁻¹ * (p : ℝ) ^ 2 = (p : ℝ) := by rw [sq]; field_simp [hp0.ne']
              rw [this]
      linarith
    have hSw_le : S_w ≤ D_Sw * (p : ℝ) ^ (3 / 4 : ℝ) * L := by
      have hp134 : (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ)) = (p : ℝ) ^ (3 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_add hp0]; congr 1; norm_num
      calc
        S_w = 4 * (Q + ((N : ℝ) + 1) * Q ^ 2) * Real.exp ((N : ℝ) * Q) := rfl
        _ ≤ 4 * ((D_Q + D_N * D_Q ^ 2) * (p : ℝ) * L) * (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQsum_le (by norm_num)) hexp_le
              (Real.exp_nonneg _) (by positivity)
        _ = D_Sw * ((p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ))) * L := by dsimp only [D_Sw]; ring
        _ = D_Sw * (p : ℝ) ^ (3 / 4 : ℝ) * L := by rw [hp134]
    exact (prob_origin_mem_crossGrowth_lineGrowthTwo_le ρ (t p) ht1 p).trans
      (seven_term_bound hp0 hp1 hL1 (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hR_le hA1_le hA2_le hSw_le)

/-- Hitting-time stochastic lower bound for symmetric line growth with $r = s = 2$:
$T \gtrsim p^{-1} \log(1 / p)$ for every $\rho \ge 1$. -/
theorem stochGe_crossOriginHitTime_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) := by
  rw [stochGe_iff_tendsto_prob_le eventually_pos_hit_scale_two]
  intro t ht_nn ht_o
  set cρ : ℝ := 1 / (8 * (ρ : ℝ) * (8 * (ρ : ℝ) + 2))
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hcρ_pos : 0 < cρ := by dsimp only [cρ]; positivity
  have ht_floor : ∀ᶠ p : unitInterval in smallProbFilter,
      ((⌊t p⌋₊ : ℕ) : ℝ) ≤ cρ * ((p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) := by
    filter_upwards [ht_nn, eventually_pos_hit_scale_two, ht_o.bound hcρ_pos] with p htnn ha hb
    rw [Real.norm_of_nonneg htnn, Real.norm_of_nonneg ha.le] at hb
    exact (Nat.floor_le htnn).trans hb
  have hzero := tendsto_prob_origin_mem_crossGrowth_lineGrowthTwo_zero hρ ht_floor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [ht_nn] with p htnn
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ξ₀ hle ↦ ?_)
  rw [Set.mem_ofPred_eq, ennrealLeReal_of_nonneg htnn] at hle
  have hne_top : crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ ≠ ⊤ := by
    intro htop
    simp [htop] at hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hk_le : k ≤ ⌊t p⌋₊ := by
    refine Nat.le_floor ?_
    have hle' : ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal (t p) := by
      simpa [← hk, ENNReal.ofReal_natCast] using hle
    exact (ENNReal.ofReal_le_ofReal_iff htnn).mp hle'
  have hhit_le : crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ ≤ (⌊t p⌋₊ : ℕ∞) := by
    rw [← hk]; exact_mod_cast hk_le
  exact crossOriginHitTime_le_coe_iff.mp hhit_le

/-- High-probability form of `\label{lemma-line-lower-2}`: if $t(p) \ge 0$ eventually and
$t(p) \ll p^{-1} \log(1 / p)$, then $T \ge t(p)$ with high probability. -/
theorem withHighProb_crossOriginHitTime_ge_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 1 ≤ ρ)
    {t : unitInterval → ℝ} (ht_nn : ∀ᶠ p in smallProbFilter, 0 ≤ t p)
    (ht : t =o[smallProbFilter] (fun p : unitInterval ↦
      (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ)))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealGeReal
        (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) (t p)}) := by
  have hprob_le : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealLeReal
        (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) (t p)})
      smallProbFilter (nhds 0) :=
    (stochGe_iff_tendsto_prob_le eventually_pos_hit_scale_two).mp
      (stochGe_crossOriginHitTime_lineGrowthZeroSet_two hρ) t ht_nn ht
  have hm_ge : ∀ᶠ p : unitInterval in smallProbFilter, MeasurableSet
      {ξ₀ : Set (ℤ × ℤ) | ennrealGeReal
        (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) (t p)} :=
    Eventually.of_forall fun p ↦ measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) (t p)
  rw [withHighProb_iff_tendsto_compl_zero hm_ge]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob_le
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [ht_nn] with p htnn
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ξ₀ hnot ↦ ?_)
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, ennrealGeReal_of_nonneg htnn, not_le] at hnot
  exact (ennrealLeReal_of_nonneg htnn).mpr hnot.le

/-- **`\label{lemma-line-lower-2}`**: for symmetric line growth with $r = s = 2$ and $\rho \ge 1$,
if $t(p) \ll p^{-1} \log(1 / p)$, then $T \gtrsim t(p)$. -/
theorem lemma_line_lower_2 {ρ : ℕ} (hρ : 1 ≤ ρ) {t : unitInterval → ℝ}
    (ht : t =o[smallProbFilter] (fun p : unitInterval ↦
      (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ)))) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞)) t := by
  refine (stochGe_crossOriginHitTime_lineGrowthZeroSet_two hρ).mono_scale ?_
  filter_upwards [eventually_pos_hit_scale_two, ht.bound zero_lt_one] with p ha hb
  rw [Real.norm_of_nonneg ha.le, one_mul, Real.norm_eq_abs] at hb
  exact (le_abs_self (t p)).trans hb

end HittingTimeLowerBound

/-! ### 3. Critical-length lower bound ($L_c \gtrsim p^{-1}$) -/

section CriticalLengthLowerBound

/-- Union bound for a close black pair in `latticeBox2D n`:
$\mathbb{P}_p(\text{HasCloseBlackPair } \rho \, B_n) \le n^2 (8\rho + 2) p^2$. -/
theorem prob_hasCloseBlackPair_latticeBox2D_le (ρ n : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | HasCloseBlackPair ρ (latticeBox2D n) ξ₀} ≤
      (n : ℝ) ^ 2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 := by
  classical
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hsub : {ξ₀ : Set (ℤ × ℤ) | HasCloseBlackPair ρ (latticeBox2D n) ξ₀} ⊆
      ⋃ b₁ ∈ latticeBox2D n,
        {ξ₀ | ExistsDistinctInTargets [{b₁}, (crossNhd (2 * ρ) b₁).erase b₁] ξ₀} := by
    intro ξ₀ hpair
    obtain ⟨b₁, hb₁B, b₂, _, hb₁ξ, hb₂ξ, hne, hclose⟩ :=
      (hasCloseBlackPair_def ρ (latticeBox2D n) ξ₀).mp hpair
    refine Set.mem_iUnion₂.mpr ⟨b₁, hb₁B, (existsDistinctInTargets_def _ _).mpr
      ⟨[b₁, b₂], rfl, by simp [hne], fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> assumption, fun j hj ↦ ?_⟩⟩
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Finset.mem_erase, mem_crossNhd]
      refine ⟨hne.symm, ?_⟩
      rcases hclose with ⟨hy, hx⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by rw [abs_sub_comm]; exact hx, hy.symm⟩
      · exact Or.inr ⟨hx.symm, by rw [abs_sub_comm]; exact hy⟩
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | HasCloseBlackPair ρ (latticeBox2D n) ξ₀}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ b₁ ∈ latticeBox2D n,
            {ξ₀ | ExistsDistinctInTargets [{b₁}, (crossNhd (2 * ρ) b₁).erase b₁] ξ₀}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ b₁ ∈ latticeBox2D n, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ExistsDistinctInTargets [{b₁}, (crossNhd (2 * ρ) b₁).erase b₁] ξ₀} :=
          probReal_biUnion_finset_le p (latticeBox2D n) _
    _ ≤ ∑ b₁ ∈ latticeBox2D n,
          (([{b₁}, (crossNhd (2 * ρ) b₁).erase b₁] : List (Finset (ℤ × ℤ))).map
            fun A ↦ (#A : ℝ) * (p : ℝ)).prod :=
          Finset.sum_le_sum fun b₁ _ ↦ prob_existsDistinctInTargets_le p _
    _ ≤ ∑ _b₁ ∈ latticeBox2D n, (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun b₁ _ ↦ ?_
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            Finset.card_singleton, Nat.cast_one, one_mul, mul_one]
          have hcard : (#((crossNhd (2 * ρ) b₁).erase b₁) : ℝ) ≤ 8 * (ρ : ℝ) + 2 := by
            have h1 := Finset.card_erase_le (s := crossNhd (2 * ρ) b₁) (a := b₁)
            have h2 := card_crossNhd_le (2 * ρ) b₁
            exact_mod_cast (by omega : #((crossNhd (2 * ρ) b₁).erase b₁) ≤ 8 * ρ + 2)
          calc
            (p : ℝ) * ((#((crossNhd (2 * ρ) b₁).erase b₁) : ℝ) * (p : ℝ))
              ≤ (p : ℝ) * ((8 * (ρ : ℝ) + 2) * (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hp) hp
            _ = (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 := by ring
    _ = (n : ℝ) ^ 2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 := by
          rw [Finset.sum_const, card_latticeBox2D, nsmul_eq_mul]; push_cast; ring

/-- When $n(p) \ll p^{-1}$, the $0$-boundary configuration in $B_{n(p)}$ is inert after one step
with high probability for symmetric line growth with $r = s = 2$. -/
theorem withHighProb_inert_on_latticeBox2D_lineGrowthZeroSet_two (ρ : ℕ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      (fun p : unitInterval ↦ (p : ℝ) ^ (-(1 : ℝ)))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | crossGrowthOn (lineGrowthZeroSet 2 2) ρ
          (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1 =
        ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))}) := by
  have hm : ∀ p : unitInterval, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
      crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1 =
        ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))} := fun p ↦ by
    have heq : {ξ₀ : Set (ℤ × ℤ) |
        crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1 =
          ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))} =
        ⋂ x ∈ latticeBox2D (n p),
          ({ξ₀ | x ∈ crossGrowthOn (lineGrowthZeroSet 2 2) ρ
              (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1}ᶜ ∪ {ξ₀ | x ∈ ξ₀}) := by
      ext ξ₀
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h x hx
        by_cases hx1 : x ∈ crossGrowthOn (lineGrowthZeroSet 2 2) ρ
            (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1
        · right; rw [h] at hx1; exact hx1.1
        · exact Or.inl hx1
      · intro h
        refine Set.Subset.antisymm (fun x hx1 ↦ ?_) ?_
        · have hxB : x ∈ (latticeBox2D (n p) : Set (ℤ × ℤ)) :=
            crossGrowthOn_subset _ _ _ _ _ hx1
          exact ⟨(h x (Finset.mem_coe.mp hxB)).resolve_left (not_not.mpr hx1), hxB⟩
        · rw [← crossGrowthOn_zero (lineGrowthZeroSet 2 2) ρ (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀]
          exact crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le 1)
    rw [heq]
    exact (latticeBox2D (n p)).measurableSet_biInter fun x _ ↦
      ((measurableSet_mem x).preimage (measurable_crossGrowthOn _ _ _ _)).compl.union
        (measurableSet_mem x)
  rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm)]
  have hprod_o : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ)) smallProbFilter (nhds 0) := by
    have hdiv := hn.tendsto_div_nhds_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp0
    rw [Real.rpow_neg_one, div_inv_eq_mul]
  have hbound_zero : Tendsto (fun p : unitInterval ↦
      ((n p : ℝ) * (p : ℝ)) ^ 2 * (8 * (ρ : ℝ) + 2)) smallProbFilter (nhds 0) := by
    simpa using (hprod_o.pow 2).mul_const (8 * (ρ : ℝ) + 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun p ↦ ?_)
  have hsub : {ξ₀ : Set (ℤ × ℤ) | crossGrowthOn (lineGrowthZeroSet 2 2) ρ
        (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀ 1 =
      ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))}ᶜ ⊆
      {ξ₀ | HasCloseBlackPair ρ (latticeBox2D (n p)) ξ₀} := fun _ h ↦
    exists_close_black_pair_of_not_inert_on_latticeBox2D h
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real _
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | HasCloseBlackPair ρ (latticeBox2D (n p)) ξ₀} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (n p : ℝ) ^ 2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 :=
          prob_hasCloseBlackPair_latticeBox2D_le ρ (n p) p
    _ = ((n p : ℝ) * (p : ℝ)) ^ 2 * (8 * (ρ : ℝ) + 2) := by ring

private lemma prob_isBoxSpanned_one_lineGrowthTwo_le (ρ : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpanned (lineGrowthZeroSet 2 2) ρ 1 ξ₀} ≤ (p : ℝ) := by
  have hsub : {ξ₀ : Set (ℤ × ℤ) | IsBoxSpanned (lineGrowthZeroSet 2 2) ρ 1 ξ₀} ⊆
      {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} := by
    intro ξ₀ hspan
    by_contra h0
    have hempty : ξ₀ ∩ (latticeBox2D 1 : Set (ℤ × ℤ)) = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Finset.mem_coe, mem_latticeBox2D, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hξ, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hxeq : (x, y) = (0, 0) := Prod.ext (by omega) (by omega)
      exact h0 (hxeq ▸ hξ)
    have hall : ∀ t, crossGrowthOn (lineGrowthZeroSet 2 2) ρ
        (latticeBox2D 1 : Set (ℤ × ℤ)) ξ₀ t = ∅ := by
      intro t
      induction t with
      | zero => rw [crossGrowthOn_zero, hempty]
      | succ t ih =>
        rw [crossGrowthOn_succ, ih]
        ext x
        simp only [Set.mem_inter_iff, mem_crossStep, Set.mem_empty_iff_false, false_or,
          crossHorizCount_def, crossVertCount_def, Set.inter_empty, Set.ncard_empty,
          mem_lineGrowthZeroSet, iff_false, not_and]
        intro hcnt _
        exact hcnt (by omega) (by omega)
    rw [Set.mem_ofPred_eq, isBoxSpanned_def, crossGrowthOnInf_def] at hspan
    have h0B : ((0 : ℤ), (0 : ℤ)) ∈ (latticeBox2D 1 : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, mem_latticeBox2D]; omega
    rw [← hspan] at h0B
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h0B
    rw [hall t] at ht
    exact ht
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsBoxSpanned (lineGrowthZeroSet 2 2) ρ 1 ξ₀}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} :=
          measureReal_mono hsub
    _ = (p : ℝ) := probReal_mem_site p (0, 0)

/-- Critical-length stochastic lower bound for symmetric line growth with $r = s = 2$ and
$\rho \ge 1$: $L_c \gtrsim p^{-1}$. -/
theorem stochGe_criticalLength_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ (criticalLength (lineGrowthZeroSet 2 2) ρ p : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-(1 : ℝ)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ht_o
  set δ : ℝ := 1 / (2 * Real.sqrt (8 * (ρ : ℝ) + 2))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_lt_smallProbFilter (by norm_num : (0 : ℝ) < 1 / 2),
    ht_nn, ha_pos, ht_o.bound hδ_pos] with p hp0 hp_half htnn hpa hb
  rw [Real.norm_of_nonneg htnn, Real.norm_of_nonneg hpa.le, Real.rpow_neg_one] at hb
  have hcrit_ge : ((⌊t p⌋₊ + 1 : ℕ) : ℕ∞) ≤ criticalLength (lineGrowthZeroSet 2 2) ρ p := by
    refine le_criticalLength_of_forall_lt fun n hn1 hn_lt ↦ ?_
    by_cases hn2 : 2 ≤ n
    · have hn_le : (n : ℝ) ≤ t p :=
        (Nat.cast_le.mpr (by omega : n ≤ ⌊t p⌋₊)).trans (Nat.floor_le htnn)
      have hnp : (n : ℝ) * (p : ℝ) ≤ δ := by
        calc
          (n : ℝ) * (p : ℝ) ≤ t p * (p : ℝ) := mul_le_mul_of_nonneg_right hn_le hp0.le
          _ ≤ (δ * (p : ℝ)⁻¹) * (p : ℝ) := mul_le_mul_of_nonneg_right hb hp0.le
          _ = δ := by field_simp [hp0.ne']
      have hsq : ((n : ℝ) * (p : ℝ)) ^ 2 * (8 * (ρ : ℝ) + 2) ≤ 1 / 4 := by
        have h1 : ((n : ℝ) * (p : ℝ)) ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnp 2
        have hδsq : δ ^ 2 * (8 * (ρ : ℝ) + 2) = 1 / 4 := by
          dsimp only [δ]
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp; ring
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 8 * (ρ : ℝ) + 2 by positivity)
        linarith
      have hsub : {ξ₀ : Set (ℤ × ℤ) | IsBoxSpanned (lineGrowthZeroSet 2 2) ρ n ξ₀} ⊆
          {ξ₀ | HasCloseBlackPair ρ (latticeBox2D n) ξ₀} := fun _ h ↦
        exists_close_black_pair_of_isBoxSpanned hρ hn2 h
      have hprob := (measureReal_mono hsub).trans
        (prob_hasCloseBlackPair_latticeBox2D_le ρ n p)
      have hre : (n : ℝ) ^ 2 * (8 * (ρ : ℝ) + 2) * (p : ℝ) ^ 2 =
          ((n : ℝ) * (p : ℝ)) ^ 2 * (8 * (ρ : ℝ) + 2) := by ring
      linarith
    · have hn1_eq : n = 1 := by omega
      rw [hn1_eq]
      exact (prob_isBoxSpanned_one_lineGrowthTwo_le ρ p).trans_lt hp_half
  have hempty : {ξ₀ : Set (ℤ × ℤ) |
      ennrealLeReal (criticalLength (lineGrowthZeroSet 2 2) ρ p : ℝ≥0∞) (t p)} = ∅ := by
    ext _
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [ennrealLeReal_of_nonneg htnn, not_le]
    have hlt_real : t p < ((⌊t p⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t p)
    calc
      ENNReal.ofReal (t p) < ENNReal.ofReal ((⌊t p⌋₊ + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real
      _ = ((⌊t p⌋₊ + 1 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
      _ = (((⌊t p⌋₊ + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_coe _).symm
      _ ≤ (criticalLength (lineGrowthZeroSet 2 2) ρ p : ℝ≥0∞) := ENat.toENNReal_mono hcrit_ge
  rw [hempty, measureReal_empty]

end CriticalLengthLowerBound

/-! ### 4. Main Theorem, critical power, and non-purity -/

section MainTheoremAndNonPurity

/-- **`\label{thm-liner2}` (hitting-time part)**: for symmetric line growth with $r = s = 2$ and
$\rho \ge 2$, $T \asymp p^{-1} \log(1 / p)$. -/
theorem thm_liner2_hitTime {ρ : ℕ} (hρ : 2 ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) := by
  rw [stochAsymp_def]
  have hup := stochLe_crossOriginHitTime_lineGrowthZeroSet_symm (r := 2) (ρ := ρ) le_rfl hρ
  have hsub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at hup
  exact ⟨hup, stochGe_crossOriginHitTime_lineGrowthZeroSet_two (by omega)⟩

/-- **`\label{thm-liner2}` (critical-length part)**: for symmetric line growth with $r = s = 2$ and
$\rho \ge 2$, $L_c \asymp p^{-1}$. -/
theorem thm_liner2_criticalLength {ρ : ℕ} (hρ : 2 ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ (criticalLength (lineGrowthZeroSet 2 2) ρ p : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) := by
  rw [stochAsymp_def]
  have hup := stochLe_criticalLength_lineGrowthZeroSet_symm (r := 2) (ρ := ρ) le_rfl hρ
  have hsub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at hup
  exact ⟨hup, stochGe_criticalLength_lineGrowthZeroSet_two (by omega)⟩

/-- **`\label{thm-liner2}`**: for symmetric line growth with $r = s = 2$ and $\rho \ge 2$, both
$T \asymp p^{-1} \log(1 / p)$ and $L_c \asymp p^{-1}$. -/
theorem thm_liner2 {ρ : ℕ} (hρ : 2 ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) ∧
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ (criticalLength (lineGrowthZeroSet 2 2) ρ p : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) :=
  ⟨thm_liner2_hitTime hρ, thm_liner2_criticalLength hρ⟩

/-- Lower power $\gamma_l = 1$ for symmetric line growth with $r = s = 2$ and $\rho \ge 1$. -/
theorem isLowerPower_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 1 ≤ ρ) :
    IsLowerPower (lineGrowthZeroSet 2 2) ρ 1 := by
  rw [isLowerPower_def]
  refine ⟨zero_lt_one, fun ε hε ↦ ?_⟩
  refine (stochGe_crossOriginHitTime_lineGrowthZeroSet_two hρ).mono_scale ?_
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_lt_smallProbFilter (by positivity : (0 : ℝ) < 1 / Real.exp 1)] with p hp0 hpe
  have hp1 : (p : ℝ) < 1 := hpe.trans (by
    rw [div_lt_one (Real.exp_pos 1)]; exact Real.one_lt_exp_iff.mpr zero_lt_one)
  have hL1 : 1 ≤ Real.log (1 / (p : ℝ)) := by
    have he_le : Real.exp 1 ≤ 1 / (p : ℝ) := (le_div_iff₀ hp0).mpr (by
      have h := (lt_div_iff₀ (Real.exp_pos 1)).mp hpe; linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he_le)
  have hpow : (p : ℝ) ^ (-(1 - ε)) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
  calc
    (p : ℝ) ^ (-(1 - ε)) ≤ (p : ℝ) ^ (-(1 : ℝ)) * 1 := by simpa using hpow
    _ ≤ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hp0.le _)

/-- Critical power $\gamma_c = 1$ for symmetric line growth with $r = s = 2$ and $\rho \ge 2$. -/
theorem isCriticalPower_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsCriticalPower (lineGrowthZeroSet 2 2) ρ 1 := by
  rw [isCriticalPower_def]
  have hup := isUpperPower_lineGrowthZeroSet_symm (r := 2) (ρ := ρ) le_rfl hρ
  have hsub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at hup
  exact ⟨isLowerPower_lineGrowthZeroSet_two (by omega), hup⟩

/-- Non-purity of the critical power $\gamma_c = 1$ for symmetric line growth with $r = s = 2$
(`lng2.tex` Section 3): $T \gtrsim p^{-1} \log(1 / p)$ rules out $T \lesssim p^{-1}$. -/
theorem not_isPureCriticalPower_lineGrowthZeroSet_two {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ¬ IsPureCriticalPower (lineGrowthZeroSet 2 2) ρ 1 := by
  intro hpure
  have hle : StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) :=
    ((stochAsymp_def _ _ _).mp ((isPureCriticalPower_def _ _ _).mp hpure).2).1
  let t : unitInterval → ℝ := fun p ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.sqrt (Real.log (1 / (p : ℝ)))
  have htend_log : Tendsto (fun p : unitInterval ↦ Real.log (1 / (p : ℝ))) smallProbFilter atTop :=
    Real.tendsto_log_atTop.comp (by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_nhdsGT_zero.comp tendsto_coe_smallProbFilter)
  have htend_sqrt : Tendsto (fun p : unitInterval ↦ Real.sqrt (Real.log (1 / (p : ℝ))))
      smallProbFilter atTop := by
    rw [tendsto_atTop]
    intro B
    refine (htend_log.eventually (Filter.eventually_ge_atTop ((max B 0) ^ 2))).mono fun p hp ↦ ?_
    have h1 : max B 0 ≤ Real.sqrt (Real.log (1 / (p : ℝ))) := by
      rw [← Real.sqrt_sq (le_max_right B 0)]
      exact Real.sqrt_le_sqrt hp
    exact (le_max_left B 0).trans h1
  have ht_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < t p := by
    filter_upwards [eventually_pos_smallProbFilter, eventually_lt_one_smallProbFilter] with
      p hp0 hp1
    exact mul_pos (Real.rpow_pos_of_pos hp0 _)
      (Real.sqrt_pos.mpr (Real.log_pos (one_lt_one_div hp0 hp1)))
  have ho_left : (fun p : unitInterval ↦ (p : ℝ) ^ (-(1 : ℝ))) =o[smallProbFilter] t := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter,
      htend_sqrt.eventually (Filter.eventually_ge_atTop (1 / c))] with p hp0 hsq
    have hrp : 0 < (p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hp0 _
    have hsq_pos : 0 < Real.sqrt (Real.log (1 / (p : ℝ))) := by
      have : (0 : ℝ) < 1 / c := by positivity
      linarith
    rw [Real.norm_of_nonneg hrp.le, Real.norm_of_nonneg (mul_pos hrp hsq_pos).le]
    have h1 : 1 ≤ c * Real.sqrt (Real.log (1 / (p : ℝ))) := by
      have := (div_le_iff₀ hc).mp hsq; linarith
    calc
      (p : ℝ) ^ (-(1 : ℝ)) = (p : ℝ) ^ (-(1 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ (-(1 : ℝ)) * (c * Real.sqrt (Real.log (1 / (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 hrp.le
      _ = c * t p := by dsimp only [t]; ring
  have ho_right : t =o[smallProbFilter]
      (fun p : unitInterval ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, eventually_lt_one_smallProbFilter,
      htend_sqrt.eventually (Filter.eventually_ge_atTop (1 / c))] with p hp0 hp1 hsq
    have hrp : 0 < (p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hp0 _
    have hL : 0 < Real.log (1 / (p : ℝ)) := Real.log_pos (one_lt_one_div hp0 hp1)
    have hsq_pos : 0 < Real.sqrt (Real.log (1 / (p : ℝ))) := Real.sqrt_pos.mpr hL
    rw [Real.norm_of_nonneg (mul_pos hrp hsq_pos).le, Real.norm_of_nonneg (mul_pos hrp hL).le]
    have h1 : 1 ≤ c * Real.sqrt (Real.log (1 / (p : ℝ))) := by
      have := (div_le_iff₀ hc).mp hsq; linarith
    have h2 : Real.sqrt (Real.log (1 / (p : ℝ))) ≤ c * Real.log (1 / (p : ℝ)) := by
      calc
        Real.sqrt (Real.log (1 / (p : ℝ))) = Real.sqrt (Real.log (1 / (p : ℝ))) * 1 :=
            (mul_one _).symm
        _ ≤ Real.sqrt (Real.log (1 / (p : ℝ))) * (c * Real.sqrt (Real.log (1 / (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left h1 hsq_pos.le
        _ = c * (Real.sqrt (Real.log (1 / (p : ℝ))) * Real.sqrt (Real.log (1 / (p : ℝ)))) := by
            ring
        _ = c * Real.log (1 / (p : ℝ)) := by rw [Real.mul_self_sqrt hL.le]
    calc
      t p = (p : ℝ) ^ (-(1 : ℝ)) * Real.sqrt (Real.log (1 / (p : ℝ))) := rfl
      _ ≤ (p : ℝ) ^ (-(1 : ℝ)) * (c * Real.log (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hrp.le
      _ = c * ((p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) := by ring
  have hmX : ∀ p : unitInterval, Measurable fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have ha1_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-(1 : ℝ)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  have htend1 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealLeReal (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) (t p)})
      smallProbFilter (nhds 1) :=
    (withHighProb_def _ _).mp
      ((stochLe_iff_withHighProb_le hmX ha1_pos).mp hle t ht_pos ho_left)
  have htend0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealLeReal (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞) (t p)})
      smallProbFilter (nhds 0) :=
    (stochGe_iff_tendsto_prob_le eventually_pos_hit_scale_two).mp
      (stochGe_crossOriginHitTime_lineGrowthZeroSet_two hρ) t (ht_pos.mono fun _ h ↦ h.le) ho_right
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 htend0
  norm_num at h10

end MainTheoremAndNonPurity

end Papers.arxiv_2305_04378
