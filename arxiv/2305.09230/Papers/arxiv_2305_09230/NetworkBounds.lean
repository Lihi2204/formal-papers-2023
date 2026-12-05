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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_09230.NonBlockingNetworks

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Rearrangeable Non-Blocking Network Bounds (Section 4)

This module derives the two asymptotic rearrangeable non-blocking network constructions of
Section 4 of David Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation*
(`arXiv:2305.09230`) from the 3-stage Clos network of `NonBlockingNetworks`:

* **Lemma 4 (`lem:expander`)**: `exists_benesNetwork`, `exists_nonBlockingNetwork_clog`, and
  `exists_nonBlockingNetwork_log` — Beizer/Beneš recursive construction yielding rearrangeable
  non-blocking networks of capacity `c` with `O(c log c)` vertices and edges.
* **Corollary 3 (`cor:clos`)**: `exists_nonBlockingNetwork_pow` — iterated Clos capacity-squaring
  yielding, for every `ε > 0`, rearrangeable non-blocking networks of capacity `c` with `O(c)`
  vertices and `O(c^(1 + ε))` edges.
-/

public section

namespace Papers.arxiv_2305_09230

/-! ### Lemma 4 (`lem:expander`): Recursive Beneš / Beizer Construction (`O(c log c)`) -/

/-- Exact recursive Beneš/Beizer rearrangeable non-blocking network of capacity `2^k` with
`2^k * (2 + 2 * k)` vertices and `2^k * (1 + 4 * k)` edges. -/
theorem exists_benesNetwork (k : ℕ) :
    ∃ (v : ℕ) (N : DirectedNetwork (Fin v) (2 ^ k)),
      v = 2 ^ k * (2 + 2 * k) ∧
      edgeCount N.graph = 2 ^ k * (1 + 4 * k) ∧
      N.IsRearrangeableNonBlocking ∧
      N.NoEdgeOutToIn := by
  induction k with
  | zero =>
    let N0 := (completeBipartiteNetwork 1).reindex (Fintype.equivFin (Fin 1 ⊕ Fin 1))
    have hv : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
    refine ⟨Fintype.card (Fin 1 ⊕ Fin 1), N0, by simp [hv], ?_, ?_, ?_⟩
    · rw [DirectedNetwork.edgeCount_reindex, edgeCount_completeBipartiteNetwork]
      norm_num
    · exact DirectedNetwork.isRearrangeableNonBlocking_reindex _ _
        (completeBipartiteNetwork_isRearrangeableNonBlocking 1)
    · exact DirectedNetwork.noEdgeOutToIn_reindex _ _
        (completeBipartiteNetwork_noEdgeOutToIn 1)
  | succ k ih =>
    obtain ⟨v, N, hv, hm, hnb, _⟩ := ih
    let Nstep := closNetwork (completeBipartiteNetwork 2) N
    have : Fintype (ClosVertex (completeBipartiteNetwork 2) N) := Fintype.ofFinite _
    let v' := Fintype.card (ClosVertex (completeBipartiteNetwork 2) N)
    let N' := Nstep.reindex (Fintype.equivFin _)
    have hv' : v' = 2 ^ (k + 1) * (2 + 2 * (k + 1)) := by
      have hcard := card_closVertex (completeBipartiteNetwork 2) N
      rw [Nat.card_eq_fintype_card] at hcard
      change v' = _ at hcard
      rw [hcard, card_completeBipartiteNetwork, Fintype.card_fin, hv]
      have h1 : 2 * 2 ^ k * (2 * 2) + 2 * (2 ^ k * (2 + 2 * k)) =
          2 ^ (k + 1) * (2 + 2 * (k + 1)) + 2 * 2 * 2 ^ k := by
        rw [pow_succ]; ring
      omega
    have hm' : edgeCount N'.graph = 2 ^ (k + 1) * (1 + 4 * (k + 1)) := by
      rw [DirectedNetwork.edgeCount_reindex, edgeCount_closNetwork,
        edgeCount_completeBipartiteNetwork, hm, pow_succ]
      ring
    have hnb' : N'.IsRearrangeableNonBlocking :=
      DirectedNetwork.isRearrangeableNonBlocking_reindex _ _
        (closNetwork_isRearrangeableNonBlocking _ _
          (completeBipartiteNetwork_isRearrangeableNonBlocking 2) hnb)
    have hout' : N'.NoEdgeOutToIn :=
      DirectedNetwork.noEdgeOutToIn_reindex _ _ (closNetwork_noEdgeOutToIn _ _)
    have hcap : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
    exact ⟨v', hcap ▸ N', hv', by cases hcap; exact hm', by cases hcap; exact hnb',
      by cases hcap; exact hout'⟩

/-- Discrete version of Lemma 4 (`lem:expander`): for every capacity `c ≥ 1`, there exists a
rearrangeable non-blocking network of capacity `c` with at most `2c(2 + 2 ⌈log₂ c⌉)` vertices and
at most `2c(1 + 4 ⌈log₂ c⌉)` edges. -/
theorem exists_nonBlockingNetwork_clog {c : ℕ} (hc : 1 ≤ c) :
    ∃ (v : ℕ) (N : DirectedNetwork (Fin v) c),
      v ≤ 2 * c * (2 + 2 * Nat.clog 2 c) ∧
      edgeCount N.graph ≤ 2 * c * (1 + 4 * Nat.clog 2 c) ∧
      N.IsRearrangeableNonBlocking ∧
      N.NoEdgeOutToIn := by
  let k := Nat.clog 2 c
  have hcle : c ≤ 2 ^ k := (Nat.clog_le_iff_le_pow one_lt_two).1 le_rfl
  obtain ⟨v, N, hv, hm, hnb, hout⟩ := exists_benesNetwork k
  have hpow_le : 2 ^ k ≤ 2 * c := by
    rcases Nat.eq_or_lt_of_le hc with rfl | hc2
    · simp [k]
    · have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hcle
        omega
      have hlt : 2 ^ (k - 1) < c := by
        by_contra hge
        push Not at hge
        have hle := (Nat.clog_le_iff_le_pow one_lt_two).2 hge
        change k ≤ k - 1 at hle
        omega
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  refine ⟨v, N.restrictCapacity hcle, ?_, ?_,
    N.isRearrangeableNonBlocking_restrictCapacity hcle hnb,
    N.noEdgeOutToIn_restrictCapacity hcle hout⟩
  · rw [hv]
    exact Nat.mul_le_mul_right _ hpow_le
  · rw [DirectedNetwork.graph_restrictCapacity, hm]
    exact Nat.mul_le_mul_right _ hpow_le

/-- Helper bound: for `c ≥ 2`, `Nat.clog 2 c * Real.log 2 ≤ 2 * Real.log c`. -/
private theorem clog_two_mul_log_two_le {c : ℕ} (hc : 2 ≤ c) :
    (Nat.clog 2 c : ℝ) * Real.log 2 ≤ 2 * Real.log (c : ℝ) := by
  have hkpos : 1 ≤ Nat.clog 2 c := by
    by_contra h0
    have hk0 : Nat.clog 2 c = 0 := by omega
    have hcle : c ≤ 2 ^ Nat.clog 2 c := (Nat.clog_le_iff_le_pow one_lt_two).1 le_rfl
    rw [hk0] at hcle
    omega
  have hlt_nat : 2 ^ (Nat.clog 2 c - 1) < c := by
    by_contra hge
    push Not at hge
    have hle := (Nat.clog_le_iff_le_pow one_lt_two).2 hge
    omega
  have hlt_real : ((2 : ℝ) ^ (Nat.clog 2 c - 1)) < (c : ℝ) := by
    exact_mod_cast hlt_nat
  have hlog_pow : ((Nat.clog 2 c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (c : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (Nat.clog 2 c - 1)) < Real.log (c : ℝ) :=
      Real.log_lt_log (by positivity) hlt_real
    rwa [Real.log_pow] at h1
  have hlog2_le : Real.log 2 ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have hcast : (Nat.clog 2 c : ℝ) = ((Nat.clog 2 c - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hkpos).symm
  rw [hcast, add_mul, one_mul]
  linarith

/-- **Lemma 4 (`lem:expander`, Beizer 1962 / Pippenger 1978)**: For every capacity `c ≥ 2`, there
exists a rearrangeable non-blocking network of capacity `c` with `O(c log c)` vertices and edges. -/
theorem exists_nonBlockingNetwork_log :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ c : ℕ, 2 ≤ c →
        ∃ (v : ℕ) (N : DirectedNetwork (Fin v) c),
          N.IsRearrangeableNonBlocking ∧
          N.NoEdgeOutToIn ∧
          (v : ℝ) ≤ C₁ * (c : ℝ) * Real.log (c : ℝ) ∧
          (edgeCount N.graph : ℝ) ≤ C₂ * (c : ℝ) * Real.log (c : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨12 / Real.log 2, 18 / Real.log 2, by positivity, by positivity, ?_⟩
  intro c hc
  obtain ⟨v, N, hv, hm, hnb, hout⟩ := exists_nonBlockingNetwork_clog (by omega : 1 ≤ c)
  have hk_bound := clog_two_mul_log_two_le hc
  have hlog2_le : Real.log 2 ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  refine ⟨v, N, hnb, hout, ?_, ?_⟩
  · have hdiv : (2 + 2 * (Nat.clog 2 c : ℝ)) ≤ (6 / Real.log 2) * Real.log (c : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hv_real : (v : ℝ) ≤ 2 * (c : ℝ) * (2 + 2 * (Nat.clog 2 c : ℝ)) := by
      exact_mod_cast hv
    calc (v : ℝ) ≤ 2 * (c : ℝ) * (2 + 2 * (Nat.clog 2 c : ℝ)) := hv_real
      _ ≤ 2 * (c : ℝ) * ((6 / Real.log 2) * Real.log (c : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (12 / Real.log 2) * (c : ℝ) * Real.log (c : ℝ) := by ring
  · have hdiv : (1 + 4 * (Nat.clog 2 c : ℝ)) ≤ (9 / Real.log 2) * Real.log (c : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hm_real : (edgeCount N.graph : ℝ) ≤ 2 * (c : ℝ) * (1 + 4 * (Nat.clog 2 c : ℝ)) := by
      exact_mod_cast hm
    calc (edgeCount N.graph : ℝ) ≤ 2 * (c : ℝ) * (1 + 4 * (Nat.clog 2 c : ℝ)) := hm_real
      _ ≤ 2 * (c : ℝ) * ((9 / Real.log 2) * Real.log (c : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (18 / Real.log 2) * (c : ℝ) * Real.log (c : ℝ) := by ring

/-! ### Corollary 3 (`cor:clos`): Iterated Clos Networks (`O(c)` Vertices, `O(c^(1+ε))` Edges) -/

/-- Inductive step for Corollary `cor:clos`: for every `i : ℕ`, there exist constants `A, B > 0`
such that every capacity `c ≥ 1` admits a rearrangeable non-blocking network with at most `A * c`
vertices and at most `B * c ^ (1 + 2^(-i))` edges. -/
private theorem exists_nonBlockingNetwork_pow_two_inv (i : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ c : ℕ, 1 ≤ c →
        ∃ (v : ℕ) (N : DirectedNetwork (Fin v) c),
          N.IsRearrangeableNonBlocking ∧
          N.NoEdgeOutToIn ∧
          (v : ℝ) ≤ A * (c : ℝ) ∧
          (edgeCount N.graph : ℝ) ≤ B * (c : ℝ) ^ (1 + (1 / 2 : ℝ) ^ i) := by
  induction i with
  | zero =>
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    intro c _
    let N := (completeBipartiteNetwork c).reindex (Fintype.equivFin (Fin c ⊕ Fin c))
    refine ⟨Fintype.card (Fin c ⊕ Fin c), N,
      DirectedNetwork.isRearrangeableNonBlocking_reindex _ _
        (completeBipartiteNetwork_isRearrangeableNonBlocking c),
      DirectedNetwork.noEdgeOutToIn_reindex _ _ (completeBipartiteNetwork_noEdgeOutToIn c),
      ?_, ?_⟩
    · rw [card_completeBipartiteNetwork]
      push_cast
      linarith
    · rw [DirectedNetwork.edgeCount_reindex, edgeCount_completeBipartiteNetwork]
      have hexp : (1 : ℝ) + (1 / 2 : ℝ) ^ 0 = (2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_two, one_mul]
      push_cast
      exact le_rfl
  | succ i ih =>
    obtain ⟨A, B, hA, hB, hih⟩ := ih
    refine ⟨12 * A, 48 * B, by positivity, by positivity, ?_⟩
    intro c hc
    let b : ℕ := Nat.sqrt (c - 1) + 1
    have hb1 : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    have hcle : c ≤ b * b := by
      have hlt : c - 1 < b ^ 2 := Nat.lt_succ_sqrt' (c - 1)
      rw [sq] at hlt
      omega
    have hb2_le : b * b ≤ 4 * c := by
      let s := Nat.sqrt (c - 1)
      have hs : s * s ≤ c - 1 := Nat.sqrt_le (c - 1)
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · change (s + 1) * (s + 1) ≤ 4 * c
        rw [hs0]
        omega
      · change (s + 1) * (s + 1) ≤ 4 * c
        have hle : (s + 1) * (s + 1) ≤ 4 * (s * s) := by nlinarith
        omega
    obtain ⟨vb, Nb, hnb_b, _, hvb, hmb⟩ := hih b hb1
    obtain ⟨hnb_clos, hout_clos, hcard_clos, hedge_clos⟩ := clos_lemma Nb hnb_b
    have : Fintype (ClosVertex Nb Nb) := Fintype.ofFinite _
    let v := Fintype.card (ClosVertex Nb Nb)
    let N := ((closNetwork Nb Nb).reindex (Fintype.equivFin _)).restrictCapacity hcle
    refine ⟨v, N,
      DirectedNetwork.isRearrangeableNonBlocking_restrictCapacity _ hcle
        (DirectedNetwork.isRearrangeableNonBlocking_reindex _ _ hnb_clos),
      DirectedNetwork.noEdgeOutToIn_restrictCapacity _ hcle
        (DirectedNetwork.noEdgeOutToIn_reindex _ _ hout_clos),
      ?_, ?_⟩
    · have hv_nat : v ≤ 3 * b * vb := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_clos
        change v = 3 * b * vb - 2 * b ^ 2 at hcard_clos
        omega
      have hv_real : (v : ℝ) ≤ 3 * (b : ℝ) * (vb : ℝ) := by exact_mod_cast hv_nat
      have hb2_real : (b : ℝ) * (b : ℝ) ≤ 4 * (c : ℝ) := by exact_mod_cast hb2_le
      calc (v : ℝ) ≤ 3 * (b : ℝ) * (vb : ℝ) := hv_real
        _ ≤ 3 * (b : ℝ) * (A * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hvb (by positivity)
        _ = 3 * A * ((b : ℝ) * (b : ℝ)) := by ring
        _ ≤ 3 * A * (4 * (c : ℝ)) := mul_le_mul_of_nonneg_left hb2_real (by positivity)
        _ = 12 * A * (c : ℝ) := by ring
    · have hm_real : (edgeCount N.graph : ℝ) = 3 * (b : ℝ) * (edgeCount Nb.graph : ℝ) := by
        rw [DirectedNetwork.graph_restrictCapacity, DirectedNetwork.edgeCount_reindex, hedge_clos]
        push_cast
        ring
      rw [hm_real]
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
      have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
      have hpow_step : (b : ℝ) * (b : ℝ) ^ (1 + (1 / 2 : ℝ) ^ i) =
          ((b : ℝ) ^ (2 : ℝ)) ^ (1 + (1 / 2 : ℝ) ^ (i + 1)) := by
        rw [← Real.rpow_one_add' hb_pos.le (by positivity),
          ← Real.rpow_mul hb_pos.le]
        congr 1
        rw [pow_succ]
        ring
      have hb2_real : (b : ℝ) ^ (2 : ℝ) ≤ 4 * (c : ℝ) := by
        rw [Real.rpow_two, sq]
        exact_mod_cast hb2_le
      have hexp_le2 : (1 : ℝ) + (1 / 2 : ℝ) ^ (i + 1) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h4pow : (4 : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ) ^ (i + 1)) ≤ 16 := by
        calc (4 : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ) ^ (i + 1))
            ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
          _ = 16 := by norm_num
      calc 3 * (b : ℝ) * (edgeCount Nb.graph : ℝ)
          ≤ 3 * (b : ℝ) * (B * (b : ℝ) ^ (1 + (1 / 2 : ℝ) ^ i)) :=
            mul_le_mul_of_nonneg_left hmb (by positivity)
        _ = 3 * B * ((b : ℝ) * (b : ℝ) ^ (1 + (1 / 2 : ℝ) ^ i)) := by ring
        _ = 3 * B * ((b : ℝ) ^ (2 : ℝ)) ^ (1 + (1 / 2 : ℝ) ^ (i + 1)) := by rw [hpow_step]
        _ ≤ 3 * B * (4 * (c : ℝ)) ^ (1 + (1 / 2 : ℝ) ^ (i + 1)) := by
            gcongr
        _ = 3 * B * ((4 : ℝ) ^ (1 + (1 / 2 : ℝ) ^ (i + 1)) *
              (c : ℝ) ^ (1 + (1 / 2 : ℝ) ^ (i + 1))) := by
            rw [Real.mul_rpow (by norm_num) hc_pos.le]
        _ ≤ 3 * B * (16 * (c : ℝ) ^ (1 + (1 / 2 : ℝ) ^ (i + 1))) := by
            gcongr
        _ = 48 * B * (c : ℝ) ^ (1 + (1 / 2 : ℝ) ^ (i + 1)) := by ring

/-- **Corollary 3 (`cor:clos`)**: For any constant `ε > 0`, there exist constants `C₁, C₂ > 0`
such that for every capacity `c ≥ 1`, there exists a rearrangeable non-blocking network of capacity
`c` with at most `C₁ * c` vertices and at most `C₂ * c ^ (1 + ε)` edges. -/
theorem exists_nonBlockingNetwork_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ c : ℕ, 1 ≤ c →
        ∃ (v : ℕ) (N : DirectedNetwork (Fin v) c),
          N.IsRearrangeableNonBlocking ∧
          N.NoEdgeOutToIn ∧
          (v : ℝ) ≤ C₁ * (c : ℝ) ∧
          (edgeCount N.graph : ℝ) ≤ C₂ * (c : ℝ) ^ (1 + ε) := by
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨A, B, hA, hB, hnet⟩ := exists_nonBlockingNetwork_pow_two_inv i
  refine ⟨A, B, hA, hB, ?_⟩
  intro c hc
  obtain ⟨v, N, hnb, hout, hv, hm⟩ := hnet c hc
  refine ⟨v, N, hnb, hout, hv, ?_⟩
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  exact hm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)) hB.le)

end Papers.arxiv_2305_09230
