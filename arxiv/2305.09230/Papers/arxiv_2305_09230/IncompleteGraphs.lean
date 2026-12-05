module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09230.CompleteDeterministic
public import Papers.arxiv_2305_09230.CompleteRandom
public import Papers.arxiv_2305_09230.NetworkLowerBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incomplete-Graph Lower Bounds (Section 4, Theorem 3) and Non-Vacuity Witnesses

This module proves Theorem 3 (`main.tex:228-240`) of David Eppstein's
*Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`) by instantiating
`network_graph_lower_bound` with Corollary `cor:clos` (`exists_nonBlockingNetwork_pow`) and
Lemma `lem:expander` (`exists_nonBlockingNetwork_log`), together with concrete non-degenerate
non-vacuity witnesses for all main results:

* `incomplete_graph_lower_bound_dense`: when `m ≥ α * n ^ (1 + ε)` (`ε, α > 0`), lower bound
  `Ω(m * n)` on deterministic relaxation length, expected reduced cost, and high-probability
  randomized relaxation steps.
* `incomplete_graph_lower_bound_sparse`: for all `2 ≤ n` and `n ≤ m ≤ 2 * Nat.choose n 2`, lower
  bound `Ω(m * n / log n)`.
* `incomplete_graph_lower_bound`: combined Theorem 3 statement.
* Concrete non-vacuity witnesses on `Fin 3`, `Fin 4`, and the capacity-`4` Clos network.
-/

public section

namespace Papers.arxiv_2305_09230

open scoped ENNReal

/-- Real logarithm growth bound: `Real.log x ≤ 4 * x ^ (1 / 4)` for all `x > 0`. -/
private theorem log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hx] at h1
  linarith

/-- **Theorem 3 (dense regime, `main.tex:228-230`)**: For any constants `ε > 0` and `α > 0`,
there exists a constant `C > 0` such that for every `n ≥ 2` and `m` satisfying
`n ≤ m ≤ 2 * Nat.choose n 2` and `α * n ^ (1 + ε) ≤ m`, there exists a loopless `n`-vertex,
`m`-edge directed graph `G` with source `s` and hard weight distribution `D` on which:
* every deterministic non-adaptive relaxation sequence has expected reduced cost (and length) at
  least `C * m * n`,
* every guaranteed-correct randomized algorithm has worst-case expected reduced cost at least
  `C * m * n`, and
* every randomized algorithm erring with probability at most `δ ≤ 1 / 8` uses at least
  `C * m * n` relaxation steps. -/
theorem incomplete_graph_lower_bound_dense {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 2 ≤ n → n ≤ m → m ≤ 2 * Nat.choose n 2 →
        α * (n : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
        ∃ (G : Digraph (Fin n)) (s : Fin n) (D : WeightDist G s),
          (∀ u, ¬ G.Adj u u) ∧
          edgeCount G = m ∧
          (∀ σ : ValidRelaxSeq G s,
            ENNReal.ofReal (C * (m : ℝ) * (n : ℝ)) ≤ distExpectedReducedCost G s σ D) ∧
          (∀ σ : ValidRelaxSeq G s, C * (m : ℝ) * (n : ℝ) ≤ (σ.1.length : ℝ)) ∧
          (∀ ℬ : ValidRandRelaxAlg G s, ∃ w : ValidWeight G s,
            ENNReal.ofReal (C * (m : ℝ) * (n : ℝ)) ≤ expectedReducedCost G s ℬ w) ∧
          (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ),
            δ ≤ 1 / 8 →
            (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
            (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
            C * (m : ℝ) * (n : ℝ) ≤ (steps : ℝ)) := by
  obtain ⟨C₁₀, C₂, hC₁₀, hC₂, hnet⟩ := exists_nonBlockingNetwork_pow (ε := ε / 2) (by positivity)
  let C₁ : ℝ := max C₁₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((2 * C₂ / α) ^ (2 / ε) + 1) (8 * C₁ + 8))
  have hN₀_pos : 0 < (N₀ : ℝ) := lt_trans (by positivity) hN₀
  let C_big : ℝ := 1 / (4096 * C₁ ^ 3)
  let C_small : ℝ := 1 / ((N₀ : ℝ) ^ 3)
  let C : ℝ := min C_big C_small
  have hC_pos : 0 < C := lt_min (by positivity) (by positivity)
  refine ⟨C, hC_pos, ?_⟩
  intro n m hn hm_lo hm_hi hm_dense
  by_cases hn_big : N₀ ≤ n
  · have hn_real : max ((2 * C₂ / α) ^ (2 / ε) + 1) (8 * C₁ + 8) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast hn_big)
    have hn_gt1 : (2 * C₂ / α) ^ (2 / ε) < (n : ℝ) := by
      have := lt_of_le_of_lt (le_max_left _ _) hn_real; linarith
    have hn_gt2 : 8 * C₁ < (n : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hn_real; linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    let c : ℕ := Nat.floor ((n : ℝ) / (2 * C₁))
    have hc_real_ge4 : (4 : ℝ) ≤ (n : ℝ) / (2 * C₁) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hc4 : 4 ≤ c := Nat.le_floor hc_real_ge4
    have hc_le_real : (c : ℝ) ≤ (n : ℝ) / (2 * C₁) := Nat.floor_le (by positivity)
    have hc_gt_real : (n : ℝ) / (4 * C₁) ≤ (c : ℝ) := by
      have h1 : (n : ℝ) / (2 * C₁) - 1 < (c : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (1 : ℝ) ≤ (n : ℝ) / (4 * C₁) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : (n : ℝ) / (2 * C₁) - (n : ℝ) / (4 * C₁) = (n : ℝ) / (4 * C₁) := by ring
      linarith [h1, h2, h3]
    have hc_le_n : (c : ℝ) ≤ (n : ℝ) := by
      calc (c : ℝ) ≤ (n : ℝ) / (2 * C₁) := hc_le_real
        _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left hn_pos.le one_pos (by linarith)
        _ = (n : ℝ) := div_one _
    have h2c_le_n : 2 * c ≤ n := by
      have h : (2 * (c : ℝ)) ≤ (n : ℝ) := by
        calc 2 * (c : ℝ) ≤ 2 * ((n : ℝ) / (2 * C₁)) := by linarith
          _ = (n : ℝ) / C₁ := by field_simp
          _ ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left hn_pos.le one_pos hC₁_ge1
          _ = (n : ℝ) := div_one _
      exact_mod_cast h
    obtain ⟨v, N, hnb, hout, hv_real, hmN_real⟩ := hnet c (by omega)
    have hv : v ≤ n := by
      have hv' : (v : ℝ) ≤ (n : ℝ) := by
        calc (v : ℝ) ≤ C₁₀ * (c : ℝ) := hv_real
          _ ≤ C₁ * (c : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
          _ ≤ C₁ * ((n : ℝ) / (2 * C₁)) := mul_le_mul_of_nonneg_left hc_le_real hC₁_pos.le
          _ = (n : ℝ) / 2 := by field_simp
          _ ≤ (n : ℝ) := by linarith
      exact_mod_cast hv'
    have hmN_le_half : 2 * edgeCount N.graph ≤ m := by
      have hpow_ge : 2 * C₂ / α ≤ (n : ℝ) ^ (ε / 2) := by
        have hbase_nn : 0 ≤ 2 * C₂ / α := by positivity
        have hstep : ((2 * C₂ / α) ^ (2 / ε)) ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow (by positivity) hn_gt1.le (by positivity)
        rw [← Real.rpow_mul hbase_nn, show (2 / ε) * (ε / 2) = 1 by field_simp,
          Real.rpow_one] at hstep
        exact hstep
      have hpow_c : (c : ℝ) ^ (1 + ε / 2) ≤ (n : ℝ) ^ (1 + ε / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le_n (by positivity)
      have hprod : (n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      have hreal : 2 * (edgeCount N.graph : ℝ) ≤ (m : ℝ) := by
        calc 2 * (edgeCount N.graph : ℝ)
            ≤ 2 * (C₂ * (c : ℝ) ^ (1 + ε / 2)) := by linarith
          _ ≤ 2 * (C₂ * (n : ℝ) ^ (1 + ε / 2)) := by gcongr
          _ = α * (2 * C₂ / α) * (n : ℝ) ^ (1 + ε / 2) := by field_simp
          _ ≤ α * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2) := by gcongr
          _ = α * ((n : ℝ) ^ (1 + ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
          _ = α * (n : ℝ) ^ (1 + ε) := by rw [hprod]
          _ ≤ (m : ℝ) := hm_dense
      exact_mod_cast hreal
    let d : ℕ := min c (m / (2 * c))
    have hd1 : 1 ≤ d := le_min (by omega) (Nat.div_pos (le_trans h2c_le_n hm_lo) (by omega))
    have hdc : d ≤ c := min_le_left _ _
    have hm_cd : edgeCount N.graph + c * d ≤ m := by
      have hcd_le : 2 * (c * d) ≤ m := by
        have h1 : d ≤ m / (2 * c) := min_le_right _ _
        have h2 : 2 * c * d ≤ 2 * c * (m / (2 * c)) := Nat.mul_le_mul_left _ h1
        have h3 : 2 * c * (m / (2 * c)) ≤ m := Nat.mul_div_le m (2 * c)
        nlinarith
      omega
    obtain ⟨G, s, D, hloop, hedge, hdist, hdet, hyao, hrand⟩ :=
      network_graph_lower_bound N hnb hout hv hc4 hd1 hdc hm_cd hm_hi
    have hk_ge : (c : ℝ) / 8 ≤ ((c / 4 : ℕ) : ℝ) := by
      have hnat : c ≤ 8 * (c / 4) := by omega
      have hreal : (c : ℝ) ≤ 8 * ((c / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hkcd_ge : (1 / (512 * C₁ ^ 3)) * (m : ℝ) * (n : ℝ) ≤
        (((c / 4) * (c * d) : ℕ) : ℝ) := by
      push_cast
      by_cases hcase : m / (2 * c) ≤ c
      · have hd_eq : d = m / (2 * c) := min_eq_right hcase
        have h4cd : m ≤ 4 * (c * d) := by
          have hrem : m < 2 * c * (m / (2 * c) + 1) := by
            have := Nat.lt_div_mul_add (a := m) (b := 2 * c) (by omega)
            linarith
          rw [← hd_eq] at hrem
          nlinarith
        have h4cd_r : (m : ℝ) ≤ 4 * ((c : ℝ) * (d : ℝ)) := by exact_mod_cast h4cd
        have h1 : (1 / (128 * C₁)) * (m : ℝ) * (n : ℝ) ≤
            ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (d : ℝ)) := by
          calc (1 / (128 * C₁)) * (m : ℝ) * (n : ℝ)
              = ((n : ℝ) / (4 * C₁) / 8) * ((m : ℝ) / 4) := by ring
            _ ≤ ((c : ℝ) / 8) * ((c : ℝ) * (d : ℝ)) := by
                gcongr
                linarith [h4cd_r]
            _ ≤ ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (d : ℝ)) := by gcongr
        have hcoef : 1 / (512 * C₁ ^ 3) ≤ 1 / (128 * C₁) := by
          have hpow : 128 * C₁ ≤ 512 * C₁ ^ 3 := by nlinarith [sq_nonneg (C₁ - 1)]
          exact one_div_le_one_div_of_le (by positivity) hpow
        calc (1 / (512 * C₁ ^ 3)) * (m : ℝ) * (n : ℝ)
            ≤ (1 / (128 * C₁)) * (m : ℝ) * (n : ℝ) := by gcongr
          _ ≤ ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (d : ℝ)) := h1
      · have hd_eq : d = c := min_eq_left (by omega)
        rw [hd_eq]
        have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : m ≤ n * (n - 1) := by rw [← two_mul_choose_two]; exact hm_hi
          have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          have h3 : (m : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1.trans h2
          rwa [sq]
        calc (1 / (512 * C₁ ^ 3)) * (m : ℝ) * (n : ℝ)
            ≤ (1 / (512 * C₁ ^ 3)) * (n : ℝ) ^ 2 * (n : ℝ) := by gcongr
          _ = (((n : ℝ) / (4 * C₁)) / 8) * (((n : ℝ) / (4 * C₁)) * ((n : ℝ) / (4 * C₁))) := by
              ring
          _ ≤ ((c : ℝ) / 8) * ((c : ℝ) * (c : ℝ)) := by gcongr
          _ ≤ ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (c : ℝ)) := by gcongr
    have hCbig_eq : C_big * (m : ℝ) * (n : ℝ) =
        ((1 / (512 * C₁ ^ 3)) * (m : ℝ) * (n : ℝ)) / 8 := by
      dsimp only [C_big]; ring
    have hCbig_le8 : C_big * (m : ℝ) * (n : ℝ) ≤
        (1 / 8 : ℝ) * (((c / 4) * (c * d) : ℕ) : ℝ) := by
      linarith [hCbig_eq, hkcd_ge]
    have hC_le_big : C * (m : ℝ) * (n : ℝ) ≤ C_big * (m : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)) (Nat.cast_nonneg n)
    have hC_bound : C * (m : ℝ) * (n : ℝ) ≤ ((((c / 4) * (c * d) : ℕ) : ℝ) / 4) := by
      have hnn : (0 : ℝ) ≤ (((c / 4) * (c * d) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hC_le_big, hCbig_le8, hnn]
    refine ⟨G, s, D, hloop, hedge, ?_, ?_, ?_, ?_⟩
    · intro σ
      exact (ENNReal.ofReal_le_ofReal hC_bound).trans (hdist σ)
    · intro σ
      exact hC_bound.trans (hdet σ)
    · intro ℬ
      obtain ⟨w, hw⟩ := hyao ℬ
      exact ⟨w, (ENNReal.ofReal_le_ofReal hC_bound).trans hw⟩
    · intro 𝒜 steps δ hδ hlen herr
      have hrand_le := hrand 𝒜 steps δ (by linarith) hlen herr
      have hstep1 : (1 / 8 : ℝ) * (((c / 4) * (c * d) : ℕ) : ℝ) ≤
          (1 / 4 - δ) * (((c / 4) * (c * d) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact (hC_le_big.trans (hCbig_le8.trans hstep1)).trans hrand_le
  · obtain ⟨G, s, D, hloop, hedge, hdist, hdet, hyao, hrand⟩ :=
      exists_small_graph_lower_bound hn hm_lo hm_hi
    have hmn_le : (m : ℝ) * (n : ℝ) ≤ (N₀ : ℝ) ^ 3 := by
      have hn_lt : n < N₀ := by omega
      have hm_le_n2 : m ≤ n * n := by
        have h1 : m ≤ n * (n - 1) := by rw [← two_mul_choose_two]; exact hm_hi
        exact h1.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have h1 : m * n ≤ N₀ * N₀ * N₀ :=
        Nat.mul_le_mul (hm_le_n2.trans (Nat.mul_le_mul hn_lt.le hn_lt.le)) hn_lt.le
      have h2 : (m : ℝ) * (n : ℝ) ≤ (N₀ : ℝ) * (N₀ : ℝ) * (N₀ : ℝ) := by exact_mod_cast h1
      simpa [pow_three, mul_assoc] using h2
    have hC_le1 : C * (m : ℝ) * (n : ℝ) ≤ 1 := by
      calc C * (m : ℝ) * (n : ℝ)
          ≤ C_small * (m : ℝ) * (n : ℝ) := by gcongr; exact min_le_right _ _
        _ = (1 / (N₀ : ℝ) ^ 3) * ((m : ℝ) * (n : ℝ)) := by ring
        _ ≤ (1 / (N₀ : ℝ) ^ 3) * (N₀ : ℝ) ^ 3 := by gcongr
        _ = 1 := by field_simp
    refine ⟨G, s, D, hloop, hedge, ?_, ?_, ?_, ?_⟩
    · intro σ
      exact (ENNReal.ofReal_le_ofReal hC_le1).trans (by simpa using hdist σ)
    · intro σ
      exact hC_le1.trans (hdet σ)
    · intro ℬ
      obtain ⟨w, hw⟩ := hyao ℬ
      exact ⟨w, (ENNReal.ofReal_le_ofReal hC_le1).trans (by simpa using hw)⟩
    · intro 𝒜 steps δ hδ hlen herr
      exact hC_le1.trans (hrand 𝒜 steps δ (by linarith) hlen herr)

/-- **Theorem 3 (sparse regime, `main.tex:228-230`)**: There exists a constant `C > 0` such that
for every `n ≥ 2` and every `m` with `n ≤ m ≤ 2 * Nat.choose n 2`, there exists a loopless
`n`-vertex, `m`-edge directed graph `G` with source `s` and hard weight distribution `D` on which:
* every deterministic non-adaptive relaxation sequence has expected reduced cost (and length) at
  least `C * (m * n / Real.log n)`,
* every guaranteed-correct randomized algorithm has worst-case expected reduced cost at least
  `C * (m * n / Real.log n)`, and
* every randomized algorithm erring with probability at most `δ ≤ 1 / 8` uses at least
  `C * (m * n / Real.log n)` relaxation steps. -/
theorem incomplete_graph_lower_bound_sparse :
    ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 2 ≤ n → n ≤ m → m ≤ 2 * Nat.choose n 2 →
        ∃ (G : Digraph (Fin n)) (s : Fin n) (D : WeightDist G s),
          (∀ u, ¬ G.Adj u u) ∧
          edgeCount G = m ∧
          (∀ σ : ValidRelaxSeq G s,
            ENNReal.ofReal (C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))) ≤
              distExpectedReducedCost G s σ D) ∧
          (∀ σ : ValidRelaxSeq G s,
            C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ (σ.1.length : ℝ)) ∧
          (∀ ℬ : ValidRandRelaxAlg G s, ∃ w : ValidWeight G s,
            ENNReal.ofReal (C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))) ≤
              expectedReducedCost G s ℬ w) ∧
          (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ),
            δ ≤ 1 / 8 →
            (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
            (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
            C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ (steps : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C_dense, hC_dense_pos, hdense⟩ :=
    incomplete_graph_lower_bound_dense (ε := 1 / 2) (α := 1) (by norm_num) (by norm_num)
  obtain ⟨C₁, C₂, hC₁, hC₂, hnet⟩ := exists_nonBlockingNetwork_log
  let K : ℝ := max C₁ (max (2 * C₂) (1 / Real.log 2))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  have hC₁_le : C₁ ≤ K := le_max_left _ _
  have h2C₂_le : 2 * C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hlog2_inv_le : 1 / Real.log 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((64 * K) ^ 2 + 16)
  have hN₀_pos : 0 < (N₀ : ℝ) := lt_trans (by positivity) hN₀
  let C_sparse : ℝ := 1 / (65536 * K ^ 3)
  let C_small : ℝ := Real.log 2 / ((N₀ : ℝ) ^ 3)
  let C : ℝ := min (C_dense * Real.log 2) (min C_sparse C_small)
  have hC_pos : 0 < C := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨C, hC_pos, ?_⟩
  intro n m hn hm_lo hm_hi
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hmd : (1 : ℝ) * (n : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ (m : ℝ)
  · obtain ⟨G, s, D, hloop, hedge, hdist, hdet, hyao, hrand⟩ := hdense n m hn hm_lo hm_hi hmd
    have hC_le : C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ C_dense * (m : ℝ) * (n : ℝ) := by
      have h1 : C ≤ C_dense * Real.log 2 := min_le_left _ _
      have hdiv : Real.log 2 / Real.log (n : ℝ) ≤ 1 := (div_le_one hlogn_pos).2 hlogn_ge
      calc C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))
          ≤ (C_dense * Real.log 2) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) := by gcongr
        _ = C_dense * (Real.log 2 / Real.log (n : ℝ)) * ((m : ℝ) * (n : ℝ)) := by ring
        _ ≤ C_dense * 1 * ((m : ℝ) * (n : ℝ)) := by gcongr
        _ = C_dense * (m : ℝ) * (n : ℝ) := by ring
    refine ⟨G, s, D, hloop, hedge, ?_, ?_, ?_, ?_⟩
    · intro σ
      exact (ENNReal.ofReal_le_ofReal hC_le).trans (hdist σ)
    · intro σ
      exact hC_le.trans (hdet σ)
    · intro ℬ
      obtain ⟨w, hw⟩ := hyao ℬ
      exact ⟨w, (ENNReal.ofReal_le_ofReal hC_le).trans hw⟩
    · intro 𝒜 steps δ hδ hlen herr
      exact hC_le.trans (hrand 𝒜 steps δ hδ hlen herr)
  · push Not at hmd
    rw [one_mul] at hmd
    by_cases hn_big : N₀ ≤ n
    · have hn_real : (64 * K) ^ 2 + 16 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn_big)
      have hlog_bound : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
        log_le_four_mul_rpow_quarter hn_pos
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsq_le : 64 * K ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (64 * K) ^ (2 : ℝ) ≤ (n : ℝ) := by rw [Real.rpow_two]; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul (by positivity)] at h2
        simpa using h2
      have h34_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hdiv_ge : (8 : ℝ) ≤ (n : ℝ) / (2 * K * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hprod : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc 8 * (2 * K * Real.log (n : ℝ))
            ≤ 8 * (2 * K * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
          _ = (64 * K) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr; exact hsq_le.trans h34_ge
          _ = (n : ℝ) := hprod
      let c : ℕ := Nat.floor ((n : ℝ) / (2 * K * Real.log (n : ℝ)))
      have hc4 : 4 ≤ c := Nat.le_floor (by linarith [hdiv_ge])
      have hc_le_real : (c : ℝ) ≤ (n : ℝ) / (2 * K * Real.log (n : ℝ)) :=
        Nat.floor_le (by positivity)
      have hc_ge_real : (n : ℝ) / (4 * K * Real.log (n : ℝ)) ≤ (c : ℝ) := by
        have h1 : (n : ℝ) / (2 * K * Real.log (n : ℝ)) - 1 < (c : ℝ) := Nat.sub_one_lt_floor _
        have hhalf : (n : ℝ) / (2 * K * Real.log (n : ℝ)) =
            2 * ((n : ℝ) / (4 * K * Real.log (n : ℝ))) := by ring
        linarith [h1, hdiv_ge, hhalf]
      have h2Klog_ge2 : (2 : ℝ) ≤ 2 * K * Real.log (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ K * Real.log (n : ℝ) := by
          calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp
            _ ≤ K * Real.log (n : ℝ) := by gcongr
        linarith [h1]
      have h2c_le_n : 2 * c ≤ n := by
        have h : 2 * (c : ℝ) ≤ (n : ℝ) := by
          calc 2 * (c : ℝ)
              ≤ 2 * ((n : ℝ) / (2 * K * Real.log (n : ℝ))) := by linarith only [hc_le_real]
            _ = (n : ℝ) / (K * Real.log (n : ℝ)) := by field_simp
            _ ≤ (n : ℝ) / 1 :=
                div_le_div_of_nonneg_left hn_pos.le one_pos (by linarith only [h2Klog_ge2])
            _ = (n : ℝ) := div_one _
        exact_mod_cast h
      have hlogc_le : Real.log (c : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : c ≤ n))
      obtain ⟨v, N, hnb, hout, hv_real, hmN_real⟩ := hnet c (by omega)
      have hv : v ≤ n := by
        have hv' : (v : ℝ) ≤ (n : ℝ) := by
          calc (v : ℝ) ≤ C₁ * (c : ℝ) * Real.log (c : ℝ) := hv_real
            _ ≤ K * ((n : ℝ) / (2 * K * Real.log (n : ℝ))) * Real.log (n : ℝ) := by gcongr
            _ = (n : ℝ) / 2 := by field_simp
            _ ≤ (n : ℝ) := by linarith [hn_pos]
        exact_mod_cast hv'
      have hmN_le_half : 2 * edgeCount N.graph ≤ m := by
        have hreal : 2 * (edgeCount N.graph : ℝ) ≤ (m : ℝ) := by
          have hm_ge_n : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          calc 2 * (edgeCount N.graph : ℝ)
              ≤ 2 * (C₂ * (c : ℝ) * Real.log (c : ℝ)) := by linarith [hmN_real]
            _ = (2 * C₂) * (c : ℝ) * Real.log (c : ℝ) := by ring
            _ ≤ K * ((n : ℝ) / (2 * K * Real.log (n : ℝ))) * Real.log (n : ℝ) := by gcongr
            _ = (n : ℝ) / 2 := by field_simp
            _ ≤ (m : ℝ) := by linarith [hm_ge_n, hn_pos]
        exact_mod_cast hreal
      let d : ℕ := min c (m / (2 * c))
      have hd1 : 1 ≤ d := le_min (by omega) (Nat.div_pos (le_trans h2c_le_n hm_lo) (by omega))
      have hdc : d ≤ c := min_le_left _ _
      have hm_cd : edgeCount N.graph + c * d ≤ m := by
        have hcd_le : 2 * (c * d) ≤ m := by
          have h1 : d ≤ m / (2 * c) := min_le_right _ _
          have h2 : 2 * c * d ≤ 2 * c * (m / (2 * c)) := Nat.mul_le_mul_left _ h1
          have h3 : 2 * c * (m / (2 * c)) ≤ m := Nat.mul_div_le m (2 * c)
          nlinarith
        omega
      obtain ⟨G, s, D, hloop, hedge, hdist, hdet, hyao, hrand⟩ :=
        network_graph_lower_bound N hnb hout hv hc4 hd1 hdc hm_cd hm_hi
      have hk_ge : (c : ℝ) / 8 ≤ ((c / 4 : ℕ) : ℝ) := by
        have hnat : c ≤ 8 * (c / 4) := by omega
        have hreal : (c : ℝ) ≤ 8 * ((c / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith [hreal]
      have hkcd_ge : (1 / (8192 * K ^ 3)) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤
          (((c / 4) * (c * d) : ℕ) : ℝ) := by
        push_cast
        by_cases hcase : m / (2 * c) ≤ c
        · have hd_eq : d = m / (2 * c) := min_eq_right hcase
          have h4cd : m ≤ 4 * (c * d) := by
            have hrem : m < 2 * c * (m / (2 * c) + 1) := by
              have := Nat.lt_div_mul_add (a := m) (b := 2 * c) (by omega)
              linarith
            rw [← hd_eq] at hrem
            nlinarith
          have h4cd_r : (m : ℝ) ≤ 4 * ((c : ℝ) * (d : ℝ)) := by exact_mod_cast h4cd
          have hK_ge1 : 1 ≤ K := by
            have hlog2_lt1 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith [this]
            have hinv : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2).2 hlog2_lt1
            exact hinv.trans hlog2_inv_le
          have hcoef : 1 / (8192 * K ^ 3) ≤ 1 / (128 * K) := by
            have hpow : 128 * K ≤ 8192 * K ^ 3 := by nlinarith [sq_nonneg (K - 1)]
            exact one_div_le_one_div_of_le (by positivity) hpow
          calc (1 / (8192 * K ^ 3)) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))
              ≤ (1 / (128 * K)) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) := by gcongr
            _ = (((n : ℝ) / (4 * K * Real.log (n : ℝ))) / 8) * ((m : ℝ) / 4) := by ring
            _ ≤ ((c : ℝ) / 8) * ((c : ℝ) * (d : ℝ)) := by
                gcongr
                linarith [h4cd_r]
            _ ≤ ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (d : ℝ)) := by gcongr
        · have hd_eq : d = c := min_eq_left (by omega)
          rw [hd_eq]
          have hlog2_sq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogn_pos.le hlog_bound 2
            have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              norm_num
            have h4sq : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [mul_pow, hrpow]; norm_num
            linarith [hsq, h4sq]
          have hmn_bound : (m : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
              16 * ((n : ℝ) ^ 3 / (Real.log (n : ℝ)) ^ 3) := by
            have hpow3 : (n : ℝ) ^ (1 + (1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
                (n : ℝ) ^ 3 := by
              calc (n : ℝ) ^ (1 + (1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
                  = (n : ℝ) ^ (1 + (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) := by ring
                _ = (n : ℝ) ^ (1 + (1 / 2 : ℝ) + (1 / 2 : ℝ)) * (n : ℝ) := by
                    rw [← Real.rpow_add hn_pos]
                _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) := by norm_num
                _ = (n : ℝ) ^ 3 := by rw [Real.rpow_two]; ring
            have hstep : (m : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ 3 := by
              calc (m : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
                  ≤ (n : ℝ) ^ (1 + (1 / 2 : ℝ)) * (n : ℝ) * (16 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
                    gcongr
                _ = 16 * ((n : ℝ) ^ (1 + (1 / 2 : ℝ)) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
                _ = 16 * (n : ℝ) ^ 3 := by rw [hpow3]
            rw [div_le_iff₀ hlogn_pos]
            calc (m : ℝ) * (n : ℝ)
                = ((m : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ 2 := by
                  field_simp
              _ ≤ (16 * (n : ℝ) ^ 3) / (Real.log (n : ℝ)) ^ 2 := by gcongr
              _ = 16 * ((n : ℝ) ^ 3 / (Real.log (n : ℝ)) ^ 3) * Real.log (n : ℝ) := by
                  field_simp
          calc (1 / (8192 * K ^ 3)) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))
              ≤ (1 / (8192 * K ^ 3)) * (16 * ((n : ℝ) ^ 3 / (Real.log (n : ℝ)) ^ 3)) := by
                gcongr
            _ = (((n : ℝ) / (4 * K * Real.log (n : ℝ))) / 8) *
                  (((n : ℝ) / (4 * K * Real.log (n : ℝ))) *
                    ((n : ℝ) / (4 * K * Real.log (n : ℝ)))) := by ring
            _ ≤ ((c : ℝ) / 8) * ((c : ℝ) * (c : ℝ)) := by gcongr
            _ ≤ ((c / 4 : ℕ) : ℝ) * ((c : ℝ) * (c : ℝ)) := by gcongr
      have hCsp_eq : C_sparse * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) =
          ((1 / (8192 * K ^ 3)) * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))) / 8 := by
        dsimp only [C_sparse]; ring
      have hCsp_le8 : C_sparse * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤
          (1 / 8 : ℝ) * (((c / 4) * (c * d) : ℕ) : ℝ) := by
        linarith only [hCsp_eq, hkcd_ge]
      have hC_le_sp : C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤
          C_sparse * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      have hC_bound : C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤
          ((((c / 4) * (c * d) : ℕ) : ℝ) / 4) := by
        have hnn : (0 : ℝ) ≤ (((c / 4) * (c * d) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hC_le_sp, hCsp_le8, hnn]
      refine ⟨G, s, D, hloop, hedge, ?_, ?_, ?_, ?_⟩
      · intro σ
        exact (ENNReal.ofReal_le_ofReal hC_bound).trans (hdist σ)
      · intro σ
        exact hC_bound.trans (hdet σ)
      · intro ℬ
        obtain ⟨w, hw⟩ := hyao ℬ
        exact ⟨w, (ENNReal.ofReal_le_ofReal hC_bound).trans hw⟩
      · intro 𝒜 steps δ hδ hlen herr
        have hrand_le := hrand 𝒜 steps δ (by linarith only [hδ]) hlen herr
        have hstep1 : (1 / 8 : ℝ) * (((c / 4) * (c * d) : ℕ) : ℝ) ≤
            (1 / 4 - δ) * (((c / 4) * (c * d) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ]) (Nat.cast_nonneg _)
        exact (hC_le_sp.trans (hCsp_le8.trans hstep1)).trans hrand_le
    · obtain ⟨G, s, D, hloop, hedge, hdist, hdet, hyao, hrand⟩ :=
        exists_small_graph_lower_bound hn hm_lo hm_hi
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ (N₀ : ℝ) ^ 3 := by
        have hn_lt : n < N₀ := by omega
        have hm_le_n2 : m ≤ n * n := by
          have h1 : m ≤ n * (n - 1) := by rw [← two_mul_choose_two]; exact hm_hi
          exact h1.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        have h1 : m * n ≤ N₀ * N₀ * N₀ :=
          Nat.mul_le_mul (hm_le_n2.trans (Nat.mul_le_mul hn_lt.le hn_lt.le)) hn_lt.le
        have h2 : (m : ℝ) * (n : ℝ) ≤ (N₀ : ℝ) * (N₀ : ℝ) * (N₀ : ℝ) := by exact_mod_cast h1
        simpa [pow_three, mul_assoc] using h2
      have hC_le1 : C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ 1 := by
        have hC_le_sm : C ≤ C_small := (min_le_right _ _).trans (min_le_right _ _)
        calc C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ))
            ≤ C_small * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) := by gcongr
          _ ≤ C_small * ((N₀ : ℝ) ^ 3 / Real.log 2) := by gcongr
          _ = (Real.log 2 / (N₀ : ℝ) ^ 3) * ((N₀ : ℝ) ^ 3 / Real.log 2) := rfl
          _ = 1 := by field_simp
      refine ⟨G, s, D, hloop, hedge, ?_, ?_, ?_, ?_⟩
      · intro σ
        exact (ENNReal.ofReal_le_ofReal hC_le1).trans (by simpa using hdist σ)
      · intro σ
        exact hC_le1.trans (hdet σ)
      · intro ℬ
        obtain ⟨w, hw⟩ := hyao ℬ
        exact ⟨w, (ENNReal.ofReal_le_ofReal hC_le1).trans (by simpa using hw)⟩
      · intro 𝒜 steps δ hδ hlen herr
        exact hC_le1.trans (hrand 𝒜 steps δ (by linarith only [hδ]) hlen herr)

/-- **Theorem 3 (combined statement, `main.tex:228-230`)**:
(1) For all `n ≥ 2` and `n ≤ m ≤ 2 * Nat.choose n 2`, there is a loopless `n`-vertex, `m`-edge
digraph requiring `Ω(m * n / log n)` relaxation steps for every deterministic or high-probability
randomized non-adaptive shortest-path relaxation algorithm;
(2) whenever `m ≥ α * n ^ (1 + ε)` for constants `ε, α > 0`, the lower bound improves to
`Ω(m * n)`. -/
theorem incomplete_graph_lower_bound :
    (∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 2 ≤ n → n ≤ m → m ≤ 2 * Nat.choose n 2 →
        ∃ (G : Digraph (Fin n)) (s : Fin n),
          (∀ u, ¬ G.Adj u u) ∧ edgeCount G = m ∧
          (∀ σ : ValidRelaxSeq G s, C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ (σ.1.length : ℝ)) ∧
          (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ), δ ≤ 1 / 8 →
            (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
            (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
            C * ((m : ℝ) * (n : ℝ) / Real.log (n : ℝ)) ≤ (steps : ℝ))) ∧
    (∀ ε α : ℝ, 0 < ε → 0 < α →
      ∃ C : ℝ, 0 < C ∧
        ∀ n m : ℕ, 2 ≤ n → n ≤ m → m ≤ 2 * Nat.choose n 2 →
          α * (n : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
          ∃ (G : Digraph (Fin n)) (s : Fin n),
            (∀ u, ¬ G.Adj u u) ∧ edgeCount G = m ∧
            (∀ σ : ValidRelaxSeq G s, C * (m : ℝ) * (n : ℝ) ≤ (σ.1.length : ℝ)) ∧
            (∀ (𝒜 : RandRelaxAlg G) (steps : ℕ) (δ : ℝ), δ ≤ 1 / 8 →
              (∀ σ ∈ 𝒜.support, σ.length ≤ steps) →
              (∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ δ) →
              C * (m : ℝ) * (n : ℝ) ≤ (steps : ℝ))) := by
  constructor
  · obtain ⟨C, hC, h⟩ := incomplete_graph_lower_bound_sparse
    refine ⟨C, hC, fun n m hn hm_lo hm_hi ↦ ?_⟩
    obtain ⟨G, s, _, hloop, hedge, _, hdet, _, hrand⟩ := h n m hn hm_lo hm_hi
    exact ⟨G, s, hloop, hedge, hdet, hrand⟩
  · intro ε α hε hα
    obtain ⟨C, hC, h⟩ := incomplete_graph_lower_bound_dense hε hα
    refine ⟨C, hC, fun n m hn hm_lo hm_hi hd ↦ ?_⟩
    obtain ⟨G, s, _, hloop, hedge, _, hdet, _, hrand⟩ := h n m hn hm_lo hm_hi hd
    exact ⟨G, s, hloop, hedge, hdet, hrand⟩

/-! ### Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Non-vacuity witness for Theorem 1 (`complete_deterministic_lower_bound_exact_of_all`) on
the complete loopless digraph `K₃` (`Fin 3`, `6` edges) using `bellmanFordSeq`. -/
theorem witness_complete_deterministic_K3 :
    ∃ σ : List (DirEdge (looplessCompleteDigraph (Fin 3))),
      IsCorrectOnAll (looplessCompleteDigraph (Fin 3)) (0 : Fin 3) σ ∧
      (Fintype.card (Fin 3)) ^ 3 ≤ 6 * σ.length + Fintype.card (Fin 3) := by
  refine ⟨bellmanFordSeq (looplessCompleteDigraph (Fin 3)),
    bellmanFordSeq_isCorrectOnAll _ _, ?_⟩
  exact complete_deterministic_lower_bound_exact_of_all (0 : Fin 3) _
    (bellmanFordSeq_isCorrectOnAll _ _)

/-- Non-vacuity witness for Theorem 2 (`complete_random_lower_bound_quant`) on `K₃` (`Fin 3`)
using the deterministic Bellman–Ford algorithm as a `0`-error `RandRelaxAlg`. -/
theorem witness_complete_random_K3 :
    ∃ (𝒜 : RandRelaxAlg (looplessCompleteDigraph (Fin 3))) (steps : ℕ),
      (∀ σ ∈ 𝒜.support, σ.length ≤ steps) ∧
      (∀ w : ValidWeight (looplessCompleteDigraph (Fin 3)) (0 : Fin 3),
        relaxErrorProb (looplessCompleteDigraph (Fin 3)) (0 : Fin 3) 𝒜 w ≤ 0) ∧
      ((3 : ℝ) ^ 3 / 12 ≤ (steps : ℝ) + 3 / 12 + 3 ^ 2 / 8) := by
  let G := looplessCompleteDigraph (Fin 3)
  let σ := bellmanFordSeq G
  have hcorr : ∀ w : ValidWeight G (0 : Fin 3), IsCorrect G (0 : Fin 3) w.1 σ :=
    isCorrectOnAll_iff.1 (bellmanFordSeq_isCorrectOnAll G (0 : Fin 3))
  have herr : ∀ w : ValidWeight G (0 : Fin 3),
      relaxErrorProb G (0 : Fin 3) (PMF.pure σ) w ≤ 0 := fun w ↦ by
    rw [relaxErrorProb_pure_of_isCorrect G (0 : Fin 3) σ w (hcorr w)]
  have hlen : ∀ τ ∈ (PMF.pure σ).support, τ.length ≤ σ.length := fun τ hτ ↦ by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hτ
    rw [hτ]
  refine ⟨PMF.pure σ, σ.length, hlen, herr, ?_⟩
  have hlb := complete_random_lower_bound_quant (0 : Fin 3) (PMF.pure σ) σ.length 0 hlen herr
  simpa using hlb

/-- Non-vacuity witness for Lemma 4 (`clos_lemma`) on `K_{2,2}`, producing a capacity-`4`
rearrangeable non-blocking network with `16` vertices and `24` directed edges. -/
theorem witness_clos_capacity4 :
    let K2 := completeBipartiteNetwork 2
    (closNetwork K2 K2).IsRearrangeableNonBlocking ∧
    (closNetwork K2 K2).NoEdgeOutToIn ∧
    Nat.card (ClosVertex K2 K2) = 16 ∧
    edgeCount (closNetwork K2 K2).graph = 24 := by
  have h := clos_lemma (completeBipartiteNetwork 2)
    (completeBipartiteNetwork_isRearrangeableNonBlocking 2)
  rw [card_completeBipartiteNetwork, edgeCount_completeBipartiteNetwork] at h
  simpa using h

/-- Non-vacuity witness for Theorem 3 (`incomplete_graph_lower_bound_sparse` and
`incomplete_graph_lower_bound_dense`) at non-degenerate parameters `(n, m) = (4, 6)`. -/
theorem witness_incomplete_graph_params :
    2 ≤ (4 : ℕ) ∧ (4 : ℕ) ≤ 6 ∧ 6 ≤ 2 * Nat.choose 4 2 ∧
    (1 / 2 : ℝ) * (4 : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ (6 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by decide, ?_⟩
  have h4 : (4 : ℝ) ^ (1 + (1 / 2 : ℝ)) = 8 := by
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end Papers.arxiv_2305_09230
