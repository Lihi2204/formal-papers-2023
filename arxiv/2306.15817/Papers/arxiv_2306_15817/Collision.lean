module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.ParallelCollision
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Element Distinctness, Set Collision, and Dyadic Bipartite Partition

This module proves Theorem 4.3 (`\label{thm:ed}`, `main.tex:342-400`), the output-sensitive
`k`-ListCollision machines (`exists_kListCollision_machine_adaptive`,
`exists_kListCollision_machine_oblivious`), and `dyadicBipBlocks_partition` (`main.tex:424`) of
Yu and Zhan (`arXiv:2306.15817`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Quantitative space and time bounds for Algorithms 2 and 3 -/

/-- Logarithmic domination: `Nat.log 2 x ≤ Real.logb 2 (x + 2)` for every `x : ℕ`. -/
theorem natLog_le_logb_add_two (x : ℕ) :
    (Nat.log 2 x : ℝ) ≤ Real.logb 2 ((x : ℝ) + 2) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpow : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) + 2 := by
      have h1 : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hx
      rw [Nat.cast_pow, Nat.cast_ofNat] at h1; linarith
    calc (Nat.log 2 x : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 x) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((x : ℝ) + 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow

/-- Under a polynomial domain-size bound `|D| ≤ C_D * (n + 2) ^ d_D` (`C_D > 0`), for every
sub-instance size `m ≤ 4 * n` over a domain `E` of size `|E| ≤ |D| + 8 * n`, we have
`log₂(m + |E| + 2) ≤ C_L * log₂(n + 2)`. -/
theorem logb_subinstance_le {C_D : ℝ} {d_D : ℕ} (hCD : 0 < C_D) :
    ∃ C_L : ℝ, 1 ≤ C_L ∧
      ∀ {n m cardD cardE : ℕ}, 1 ≤ n → m ≤ 4 * n → cardE ≤ cardD + 8 * n →
        (cardD : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
        Real.logb 2 ((m : ℝ) + (cardE : ℝ) + 2) ≤ C_L * Real.logb 2 ((n : ℝ) + 2) := by
  let M : ℝ := C_D + 14
  let C_L : ℝ := Real.logb 2 M + (d_D : ℝ) + 2
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [hCD]
  have hlogM : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  refine ⟨C_L, by dsimp [C_L]; linarith [Nat.cast_nonneg (α := ℝ) d_D],
    fun {n m cardD cardE} _ hm hE hD ↦ ?_⟩
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnpow : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (d_D + 1) :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.succ_ne_zero d_D)
  have hd_pow : ((n : ℝ) + 2) ^ d_D ≤ ((n : ℝ) + 2) ^ (d_D + 1) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_succ d_D)
  have hsum : (m : ℝ) + (cardE : ℝ) + 2 ≤ M * ((n : ℝ) + 2) ^ (d_D + 1) := by
    have hmr : (m : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hm
    have hEr : (cardE : ℝ) ≤ (cardD : ℝ) + 8 * (n : ℝ) := by exact_mod_cast hE
    have h14 : 12 * (n : ℝ) + 2 ≤ 14 * ((n : ℝ) + 2) ^ (d_D + 1) := by linarith
    have hD' : (cardD : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ (d_D + 1) :=
      hD.trans (mul_le_mul_of_nonneg_left hd_pow hCD.le)
    dsimp [M]; linarith
  calc Real.logb 2 ((m : ℝ) + (cardE : ℝ) + 2)
      ≤ Real.logb 2 (M * ((n : ℝ) + 2) ^ (d_D + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hsum
    _ = Real.logb 2 M + ((d_D : ℝ) + 1) * Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Nat.cast_add,
          Nat.cast_one]
    _ ≤ C_L * Real.logb 2 ((n : ℝ) + 2) := by
        dsimp [C_L]
        have : Real.logb 2 M ≤ Real.logb 2 M * Real.logb 2 ((n : ℝ) + 2) :=
          le_mul_of_one_le_right hlogM hlog1
        linarith

/-- Explicit space upper bound for the Algorithm 2 state cardinality. -/
private theorem card_alg2_le_two_pow {K k' cardE A_T S₀ : ℕ}
    (_hK : 1 ≤ K) (hk' : k' ≤ (2 ^ K) ^ 2) (hA : 1 ≤ A_T) :
    2 * (K + 1) * 4 ^ K * (k' + 1) * (1 + cardE + (A_T * 2 ^ K + 1) * 2 ^ S₀) ≤
      2 ^ (S₀ + 6 * K + Nat.log 2 (cardE + 1) + Nat.log 2 A_T + 8) := by
  have h1 : K + 1 ≤ 2 ^ K := by
    have := Nat.lt_two_pow_self (n := K); omega
  have h4K : 4 ^ K = 2 ^ (2 * K) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hk1 : k' + 1 ≤ 2 ^ (2 * K + 1) := by
    have hpos2 : 1 ≤ (2 ^ K) ^ 2 := sq_pos_of_pos (Nat.two_pow_pos K)
    rw [pow_succ', mul_comm 2 K, pow_mul]; omega
  let LE := Nat.log 2 (cardE + 1) + 1
  have hE : 1 + cardE ≤ 2 ^ LE := by
    rw [add_comm]; exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (cardE + 1)).le
  let LA := Nat.log 2 A_T + 1
  have hAt : A_T ≤ 2 ^ LA := (Nat.lt_pow_succ_log_self Nat.one_lt_two A_T).le
  have hAN : (A_T * 2 ^ K + 1) * 2 ^ S₀ ≤ 2 ^ (LA + K + 1 + S₀) := by
    have ha1 : A_T * 2 ^ K + 1 ≤ 2 * (A_T * 2 ^ K) := by
      have : 1 ≤ A_T * 2 ^ K := Nat.mul_pos hA (Nat.two_pow_pos K); omega
    calc (A_T * 2 ^ K + 1) * 2 ^ S₀ ≤ (2 * (2 ^ LA * 2 ^ K)) * 2 ^ S₀ :=
          Nat.mul_le_mul_right _ (ha1.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hAt)))
      _ = 2 ^ (LA + K + 1 + S₀) := by rw [pow_add, pow_add, pow_add, pow_one]; ring
  have hinner : 1 + cardE + (A_T * 2 ^ K + 1) * 2 ^ S₀ ≤ 2 ^ (LE + LA + K + S₀ + 2) := by
    have p1 : 2 ^ LE ≤ 2 ^ (LE + LA + K + S₀ + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have p2 : 2 ^ (LA + K + 1 + S₀) ≤ 2 ^ (LE + LA + K + S₀ + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 1 + cardE + (A_T * 2 ^ K + 1) * 2 ^ S₀
        ≤ 2 ^ (LE + LA + K + S₀ + 1) + 2 ^ (LE + LA + K + S₀ + 1) :=
          Nat.add_le_add (hE.trans p1) (hAN.trans p2)
      _ = 2 ^ (LE + LA + K + S₀ + 2) := by rw [← two_mul, ← pow_succ']
  calc 2 * (K + 1) * 4 ^ K * (k' + 1) * (1 + cardE + (A_T * 2 ^ K + 1) * 2 ^ S₀)
      ≤ 2 ^ 1 * 2 ^ K * 2 ^ (2 * K) * 2 ^ (2 * K + 1) * 2 ^ (LE + LA + K + S₀ + 2) := by
        rw [h4K]
        exact Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) le_rfl) hk1) hinner
    _ = 2 ^ (1 + K + 2 * K + (2 * K + 1) + (LE + LA + K + S₀ + 2)) := by
        simp only [pow_add]
    _ ≤ 2 ^ (S₀ + 6 * K + Nat.log 2 (cardE + 1) + Nat.log 2 A_T + 8) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [LE, LA]; omega)

/-- Explicit time upper bound for the Algorithm 2 dyadic level sum (`main.tex:364`):
`2 * min (4^K) (4m+4) + ∑_{h=1}^K min (4^(K-h)) (4m+4) * (A_T * 2^h + 1) ≤ 32 (K+1) A_T max(m,n) √n`
whenever `1 ≤ n` and `2 ^ K ≤ 2 * n`. -/
private theorem alg2_time_bound {n K m A_T : ℕ} (hn : 1 ≤ n) (hN : 2 ^ K ≤ 2 * n) (hA : 1 ≤ A_T) :
    ((2 * min (4 ^ K) (4 * m + 4) +
      ∑ h ∈ Finset.Icc 1 K, min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1) : ℕ) : ℝ) ≤
      32 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * Real.sqrt (n : ℝ) := by
  let L0 : ℕ := 2 ^ (K / 2)
  have hL0_sq : L0 * L0 ≤ 2 * n := by
    calc L0 * L0 = 2 ^ (K / 2 + K / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 * n := hN
  have hL0_r : (L0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hc : ((L0 * L0 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hL0_sq
    push_cast at hc ⊢; linarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hterm : ∀ h ∈ Finset.Icc 1 K,
      min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1) ≤ 16 * A_T * max m n * L0 := by
    intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨_, hhK⟩
    have ha1 : A_T * 2 ^ h + 1 ≤ 2 * A_T * 2 ^ h := by
      have : 1 ≤ A_T * 2 ^ h := Nat.mul_pos hA (Nat.two_pow_pos h)
      rw [mul_assoc]; omega
    by_cases hhalf : h ≤ K / 2
    · have h2h : 2 ^ h ≤ L0 := Nat.pow_le_pow_right (by norm_num) hhalf
      have hm4 : 4 * m + 4 ≤ 8 * max m n := by
        have := le_max_left m n; have := le_max_right m n; omega
      calc min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1)
          ≤ (8 * max m n) * (2 * A_T * L0) :=
            Nat.mul_le_mul ((min_le_right _ _).trans hm4)
              (ha1.trans (Nat.mul_le_mul_left _ h2h))
        _ = 16 * A_T * max m n * L0 := by ring
    · have hpow : 4 ^ (K - h) * 2 ^ h ≤ 2 ^ K * L0 := by
        have h4 : 4 ^ (K - h) = 2 ^ (2 * (K - h)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4, ← pow_add]
        dsimp only [L0]; rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNmax : 2 ^ K ≤ 2 * max m n := hN.trans (Nat.mul_le_mul_left 2 (le_max_right m n))
      calc min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1)
          ≤ 4 ^ (K - h) * (2 * A_T * 2 ^ h) := Nat.mul_le_mul (min_le_left _ _) ha1
        _ = 2 * A_T * (4 ^ (K - h) * 2 ^ h) := by ring
        _ ≤ 2 * A_T * ((2 * max m n) * L0) :=
            Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_right L0 hNmax))
        _ = 4 * (A_T * max m n * L0) := by ring
        _ ≤ 16 * (A_T * max m n * L0) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 16 * A_T * max m n * L0 := by ring
  have hleaf : 2 * min (4 ^ K) (4 * m + 4) ≤ 16 * A_T * max m n * L0 := by
    have hm4 : 2 * (4 * m + 4) ≤ 16 * max m n := by
      have := le_max_left m n; have := le_max_right m n; omega
    have hL1 : 1 ≤ L0 := Nat.one_le_two_pow
    calc 2 * min (4 ^ K) (4 * m + 4) ≤ 16 * max m n :=
          (Nat.mul_le_mul_left 2 (min_le_right _ _)).trans hm4
      _ = 16 * 1 * max m n * 1 := by ring
      _ ≤ 16 * A_T * max m n * L0 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hA)) hL1
  have hnat : 2 * min (4 ^ K) (4 * m + 4) +
      ∑ h ∈ Finset.Icc 1 K, min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1) ≤
      (K + 1) * (16 * A_T * max m n * L0) := by
    have hs : (∑ h ∈ Finset.Icc 1 K, min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1)) ≤
        K * (16 * A_T * max m n * L0) := by
      calc _ ≤ ∑ _h ∈ Finset.Icc 1 K, 16 * A_T * max m n * L0 := Finset.sum_le_sum hterm
        _ = (Finset.Icc 1 K).card * (16 * A_T * max m n * L0) := by simp
        _ ≤ K * (16 * A_T * max m n * L0) :=
            Nat.mul_le_mul_right _ (by simp)
    rw [Nat.add_mul, one_mul, add_comm (K * _)]
    exact Nat.add_le_add hleaf hs
  calc ((2 * min (4 ^ K) (4 * m + 4) +
        ∑ h ∈ Finset.Icc 1 K, min (4 ^ (K - h)) (4 * m + 4) * (A_T * 2 ^ h + 1) : ℕ) : ℝ)
      ≤ (((K + 1) * (16 * A_T * max m n * L0) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 16 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * (L0 : ℝ) := by push_cast; ring
    _ ≤ 16 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hL0_r (by positivity)
    _ = 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * Real.sqrt (n : ℝ) := by ring

/-- Explicit space upper bound for the Algorithm 3 state cardinality. -/
private theorem card_alg3_le_two_pow {K k' p S S₀ A_T cardE nG : ℕ}
    (hK : 2 ≤ K) (hk' : k' ≤ (2 ^ K) ^ 2) (hp : 1 ≤ p) (hBp : 4 * p ≤ S) (hSN : S ≤ 2 ^ K)
    (hA : 1 ≤ A_T) (hnG : nG ≤ 2 ^ K) :
    let N := 2 ^ K
    let h₀ := K / 2
    let Bcap := 4 * p
    2 * (nG * nG) * (h₀ + 1) * (4 * Bcap + 1) ^ (2 * (h₀ + 1)) *
      N ^ (8 * Bcap * (h₀ + 1)) * (Bcap + 1) * N ^ (2 * Bcap) *
      (2 ^ S₀) ^ Bcap * (k' + 1) * (Bcap + Bcap * cardE + (A_T * N + 1) * N) ≤
      2 ^ (S * (S₀ + 16 * K * K) + 10 * K + Nat.log 2 (cardE + 1) + Nat.log 2 A_T + 16) := by
  intro N h₀ Bcap
  have hh₀K : h₀ + 1 ≤ K := by dsimp [h₀]; omega
  have hB_le_N : Bcap ≤ N := hBp.trans hSN
  have h1 : nG * nG ≤ 2 ^ (2 * K) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hnG hnG
  have h2 : h₀ + 1 ≤ 2 ^ K := hh₀K.trans (Nat.lt_two_pow_self (n := K)).le
  have h3 : (4 * Bcap + 1) ^ (2 * (h₀ + 1)) ≤ 2 ^ (2 * K * (K + 3)) := by
    have hb : 4 * Bcap + 1 ≤ 2 ^ (K + 3) := by
      have : 4 * Bcap + 1 ≤ 8 * N := by have : 1 ≤ N := Nat.one_le_two_pow; omega
      calc 4 * Bcap + 1 ≤ 2 ^ 3 * 2 ^ K := this
        _ = 2 ^ (K + 3) := by rw [← pow_add, add_comm]
    calc (4 * Bcap + 1) ^ (2 * (h₀ + 1))
        ≤ (2 ^ (K + 3)) ^ (2 * K) :=
          (Nat.pow_le_pow_left hb _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) (Nat.mul_le_mul_left 2 hh₀K))
      _ = 2 ^ (2 * K * (K + 3)) := by rw [← pow_mul, mul_comm]
  have h4 : N ^ (8 * Bcap * (h₀ + 1)) ≤ 2 ^ (8 * S * K * K) := by
    dsimp [N]; rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc K * (8 * Bcap * (h₀ + 1)) ≤ K * (8 * S * K) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hBp) hh₀K)
      _ = 8 * S * K * K := by ring
  have h5 : Bcap + 1 ≤ 2 ^ (K + 1) := by rw [pow_succ']; change Bcap + 1 ≤ 2 * N; omega
  have h6 : N ^ (2 * Bcap) ≤ 2 ^ (2 * S * K) := by
    dsimp [N]; rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc K * (2 * Bcap) ≤ K * (2 * S) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hBp)
      _ = 2 * S * K := by ring
  have h7 : (2 ^ S₀) ^ Bcap ≤ 2 ^ (S * S₀) := by
    rw [← pow_mul, mul_comm S₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right S₀ hBp)
  have h8 : k' + 1 ≤ 2 ^ (2 * K + 1) := by
    have hN2 : 1 ≤ N ^ 2 := sq_pos_of_pos (Nat.two_pow_pos K)
    have hk'N : k' ≤ N ^ 2 := hk'
    rw [pow_succ', mul_comm 2 K, pow_mul]; change k' + 1 ≤ 2 * N ^ 2; omega
  let LE := Nat.log 2 (cardE + 1) + 1
  let LA := Nat.log 2 A_T + 1
  have h9 : Bcap + Bcap * cardE + (A_T * N + 1) * N ≤ 2 ^ (LE + LA + 2 * K + 3) := by
    have hE : cardE + 1 ≤ 2 ^ LE := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
    have hAt : A_T ≤ 2 ^ LA := (Nat.lt_pow_succ_log_self Nat.one_lt_two A_T).le
    have ha : Bcap + Bcap * cardE ≤ 2 ^ (K + LE) := by
      calc Bcap + Bcap * cardE = Bcap * (cardE + 1) := by ring
        _ ≤ 2 ^ K * 2 ^ LE := Nat.mul_le_mul hB_le_N hE
        _ = 2 ^ (K + LE) := (pow_add 2 K LE).symm
    have hb : (A_T * N + 1) * N ≤ 2 ^ (LA + 2 * K + 1) := by
      have h1' : A_T * N + 1 ≤ 2 * (A_T * N) := by
        have : 1 ≤ A_T * N := Nat.mul_pos hA (Nat.two_pow_pos K); omega
      calc (A_T * N + 1) * N ≤ 2 * (2 ^ LA * 2 ^ K) * 2 ^ K :=
            Nat.mul_le_mul_right _ (h1'.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hAt)))
        _ = 2 ^ (LA + 2 * K + 1) := by rw [two_mul K, pow_add, pow_add, pow_add, pow_one]; ring
    have p1 : 2 ^ (K + LE) ≤ 2 ^ (LE + LA + 2 * K + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have p2 : 2 ^ (LA + 2 * K + 1) ≤ 2 ^ (LE + LA + 2 * K + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc Bcap + Bcap * cardE + (A_T * N + 1) * N
        ≤ 2 ^ (LE + LA + 2 * K + 2) + 2 ^ (LE + LA + 2 * K + 2) :=
          Nat.add_le_add (ha.trans p1) (hb.trans p2)
      _ = 2 ^ (LE + LA + 2 * K + 3) := by rw [← two_mul, ← pow_succ']
  have hexp : 1 + 2 * K + K + 2 * K * (K + 3) + 8 * S * K * K + (K + 1) + 2 * S * K +
      S * S₀ + (2 * K + 1) + (LE + LA + 2 * K + 3) ≤
      S * (S₀ + 16 * K * K) + 10 * K + Nat.log 2 (cardE + 1) + Nat.log 2 A_T + 16 := by
    have hS4 : 4 ≤ S := by omega
    have hSK : 2 * (K * K) ≤ S * (K * K) := Nat.mul_le_mul_right (K * K) (by omega)
    have hK1 : 2 * S * K ≤ S * (K * K) := by nlinarith
    have h6K : 6 * K ≤ 3 * (K * K) := by nlinarith
    dsimp only [LE, LA]
    nlinarith
  calc 2 * (nG * nG) * (h₀ + 1) * (4 * Bcap + 1) ^ (2 * (h₀ + 1)) *
        N ^ (8 * Bcap * (h₀ + 1)) * (Bcap + 1) * N ^ (2 * Bcap) *
        (2 ^ S₀) ^ Bcap * (k' + 1) * (Bcap + Bcap * cardE + (A_T * N + 1) * N)
      ≤ 2 ^ 1 * 2 ^ (2 * K) * 2 ^ K * 2 ^ (2 * K * (K + 3)) *
        2 ^ (8 * S * K * K) * 2 ^ (K + 1) * 2 ^ (2 * S * K) *
        2 ^ (S * S₀) * 2 ^ (2 * K + 1) * 2 ^ (LE + LA + 2 * K + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4) h5) h6) h7) h8) h9
    _ = 2 ^ (1 + 2 * K + K + 2 * K * (K + 3) + 8 * S * K * K + (K + 1) + 2 * S * K +
          S * S₀ + (2 * K + 1) + (LE + LA + 2 * K + 3)) := by
        repeat rw [← pow_add]
    _ ≤ 2 ^ (S * (S₀ + 16 * K * K) + 10 * K + Nat.log 2 (cardE + 1) + Nat.log 2 A_T + 16) :=
        Nat.pow_le_pow_right (by norm_num) hexp

/-- Explicit time upper bound for Algorithm 3 (`main.tex:397-400, 422`):
`Cmax * (2 * Bcap + ∑_{h=1}^{h₀} (A_T * 2^h * (g * 2^(h₀ - h)) + 1))`
`≤ 2048 * (K + 1)² * A_T * max(m, n) * √(n / S)`. -/
private theorem alg3_time_bound {n S K m A_T : ℕ}
    (hK : 2 ≤ K) (hS4 : 4 ≤ S) (hSn : S ≤ n) (hnN : n ≤ 2 ^ K) (hN : 2 ^ K ≤ 2 * n)
    (hA : 1 ≤ A_T) :
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let p := S / 4
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    let Cmax := nG * nG + h₀ * (m / p + 1)
    ((Cmax * (2 * Bcap +
      ∑ h ∈ Finset.Icc 1 h₀, (A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) + 1)) : ℕ) : ℝ) ≤
      2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
        Real.sqrt ((n : ℝ) / (S : ℝ)) := by
  intro h₀ M₀ p Bcap g nG Cmax
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hS_le_8p : S ≤ 8 * p := by dsimp [p]; omega
  have hBp_le_S : Bcap ≤ S := by dsimp [Bcap, p]; omega
  have hs1 : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ p)
  have hp_le_g2 : p ≤ g * g := by
    have hlt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
    change p ≤ (2 * Nat.sqrt p) * (2 * Nat.sqrt p)
    nlinarith
  have hg2_le_B : g * g ≤ Bcap := by
    have hsq : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    change (2 * Nat.sqrt p) * (2 * Nat.sqrt p) ≤ 4 * p
    nlinarith
  have hg2_le_S : g * g ≤ S := hg2_le_B.trans hBp_le_S
  have hM0_sq : M₀ * M₀ ≤ 4 * n := by
    calc M₀ * M₀ = 2 ^ (2 * (K - h₀)) := by dsimp [M₀]; rw [two_mul, pow_add]
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by dsimp [h₀]; omega)
      _ = 2 * 2 ^ K := pow_succ' 2 K
      _ ≤ 4 * n := by omega
  have hg_le_M0 : g ≤ M₀ := by
    have hM2 : 2 ^ K ≤ M₀ * M₀ := by
      dsimp [M₀]; rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by dsimp [h₀]; omega)
    have hBpN : Bcap ≤ 2 ^ K := (hBp_le_S.trans hSn).trans hnN
    have hg2_M2 : g * g ≤ M₀ * M₀ := (hg2_le_B.trans hBpN).trans hM2
    nlinarith
  -- Bound `Cmax * p ≤ 18 * (K + 1) * max m n`.
  have hnG2_p : nG * nG * p ≤ 16 * n := by
    have h1 : nG * g ≤ 2 * M₀ := by
      change (M₀ + g - 1) / g * g ≤ 2 * M₀
      have := Nat.div_mul_le_self (M₀ + g - 1) g; omega
    calc nG * nG * p ≤ nG * nG * (g * g) := Nat.mul_le_mul_left _ hp_le_g2
      _ = (nG * g) * (nG * g) := by ring
      _ ≤ (2 * M₀) * (2 * M₀) := Nat.mul_le_mul h1 h1
      _ = 4 * (M₀ * M₀) := by ring
      _ ≤ 16 * n := by omega
  have hmp_p : (m / p + 1) * p ≤ 2 * max m n := by
    rw [add_mul, one_mul]
    have h1 : m / p * p ≤ m := Nat.div_mul_le_self m p
    have h2 : p ≤ n := (by dsimp [p]; omega : p ≤ S).trans hSn
    have := le_max_left m n; have := le_max_right m n; omega
  have hCmax_p : Cmax * p ≤ 18 * (K + 1) * max m n := by
    have hh₀K : h₀ ≤ K + 1 := (Nat.div_le_self K 2).trans (Nat.le_succ K)
    have h1 : nG * nG * p ≤ 16 * (K + 1) * max m n := by
      calc nG * nG * p ≤ 16 * max m n :=
            hnG2_p.trans (Nat.mul_le_mul_left 16 (le_max_right m n))
        _ = 16 * 1 * max m n := by ring
        _ ≤ 16 * (K + 1) * max m n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
    have h2 : h₀ * (m / p + 1) * p ≤ 2 * (K + 1) * max m n := by
      calc h₀ * (m / p + 1) * p = h₀ * ((m / p + 1) * p) := mul_assoc _ _ _
        _ ≤ (K + 1) * (2 * max m n) := Nat.mul_le_mul hh₀K hmp_p
        _ = 2 * (K + 1) * max m n := by ring
    calc Cmax * p = nG * nG * p + h₀ * (m / p + 1) * p := add_mul _ _ p
      _ ≤ 16 * (K + 1) * max m n + 2 * (K + 1) * max m n := Nat.add_le_add h1 h2
      _ = 18 * (K + 1) * max m n := by ring
  have hCmax_r : (Cmax : ℝ) ≤ 144 * ((K : ℝ) + 1) * (max m n : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Cmax * S ≤ 144 * (K + 1) * max m n := by
      calc Cmax * S ≤ Cmax * (8 * p) := Nat.mul_le_mul_left Cmax hS_le_8p
        _ = 8 * (Cmax * p) := by ring
        _ ≤ 8 * (18 * (K + 1) * max m n) := Nat.mul_le_mul_left 8 hCmax_p
        _ = 144 * (K + 1) * max m n := by ring
    have hc : ((Cmax * S : ℕ) : ℝ) ≤ ((144 * (K + 1) * max m n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hc; linarith
  -- Bound local cost `≤ 4 * (K + 1) * A_T * √(n * S)`.
  let loc : ℕ := 2 * Bcap + ∑ h ∈ Finset.Icc 1 h₀, (A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) + 1)
  have hgL0_sq : (g * 2 ^ h₀) * (g * 2 ^ h₀) ≤ 2 * n * S := by
    have hL2 : 2 ^ h₀ * 2 ^ h₀ ≤ 2 * n := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by norm_num) (by dsimp [h₀]; omega)).trans hN
    calc (g * 2 ^ h₀) * (g * 2 ^ h₀) = (2 ^ h₀ * 2 ^ h₀) * (g * g) := by ring
      _ ≤ (2 * n) * S := Nat.mul_le_mul hL2 hg2_le_S
      _ = 2 * n * S := by ring
  have hgL0_r : ((g * 2 ^ h₀ : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * (S : ℝ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (((g * 2 ^ h₀) * (g * 2 ^ h₀) : ℕ) : ℝ) ≤ ((2 * n * S : ℕ) : ℝ) := by
      exact_mod_cast hgL0_sq
    generalize g * 2 ^ h₀ = X at h1 ⊢
    push_cast at h1
    rw [mul_assoc] at h1
    rw [sq, show (2 : ℝ) ^ 2 * ((n : ℝ) * (S : ℝ)) = 4 * ((n : ℝ) * (S : ℝ)) by ring]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) S)]
  have hBcap_r : (Bcap : ℝ) ≤ Real.sqrt ((n : ℝ) * (S : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hc : ((Bcap * Bcap : ℕ) : ℝ) ≤ ((n * S : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (hBp_le_S.trans hSn) hBp_le_S
    push_cast at hc; linarith
  have hloc_nat : loc ≤ 2 * Bcap + 2 * K * A_T * (g * 2 ^ h₀) := by
    dsimp only [loc]
    refine Nat.add_le_add_left ?_ _
    have hg_pos : 0 < g := by change 0 < 2 * Nat.sqrt p; omega
    have hper : ∀ h ∈ Finset.Icc 1 h₀,
        A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) + 1 ≤ 2 * A_T * (g * 2 ^ h₀) := by
      intro h hh
      have hh2 := (Finset.mem_Icc.mp hh).2
      have heq : A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) = A_T * (g * 2 ^ h₀) := by
        have hp' : 2 ^ h * 2 ^ (h₀ - h) = 2 ^ h₀ := by
          rw [← pow_add, Nat.add_sub_of_le hh2]
        calc A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) = A_T * (g * (2 ^ h * 2 ^ (h₀ - h))) := by ring
          _ = A_T * (g * 2 ^ h₀) := by rw [hp']
      have hpos : 1 ≤ A_T * (g * 2 ^ h₀) :=
        Nat.mul_pos hA (Nat.mul_pos hg_pos (Nat.two_pow_pos h₀))
      rw [heq, mul_assoc 2 A_T]
      generalize A_T * (g * 2 ^ h₀) = Y at hpos ⊢
      omega
    have hcard_Icc : (Finset.Icc 1 h₀).card ≤ K := by
      rw [Nat.card_Icc]; change K / 2 + 1 - 1 ≤ K; omega
    calc (∑ h ∈ Finset.Icc 1 h₀, (A_T * 2 ^ h * (g * 2 ^ (h₀ - h)) + 1))
        ≤ ∑ _h ∈ Finset.Icc 1 h₀, 2 * A_T * (g * 2 ^ h₀) := Finset.sum_le_sum hper
      _ = (Finset.Icc 1 h₀).card * (2 * A_T * (g * 2 ^ h₀)) := by simp
      _ ≤ K * (2 * A_T * (g * 2 ^ h₀)) := Nat.mul_le_mul_right _ hcard_Icc
      _ = 2 * K * A_T * (g * 2 ^ h₀) := by ring
  have hloc_r : (loc : ℝ) ≤ 4 * ((K : ℝ) + 1) * (A_T : ℝ) * Real.sqrt ((n : ℝ) * (S : ℝ)) := by
    have hAr : (1 : ℝ) ≤ (A_T : ℝ) := by exact_mod_cast hA
    have hc : (loc : ℝ) ≤ 2 * (Bcap : ℝ) + 2 * (K : ℝ) * (A_T : ℝ) * ((g * 2 ^ h₀ : ℕ) : ℝ) := by
      have h1 : ((loc : ℕ) : ℝ) ≤ ((2 * Bcap + 2 * K * A_T * (g * 2 ^ h₀) : ℕ) : ℝ) := by
        exact_mod_cast hloc_nat
      generalize g * 2 ^ h₀ = X at h1 ⊢
      push_cast at h1
      exact h1
    have h1 : 2 * (Bcap : ℝ) ≤ 4 * (A_T : ℝ) * Real.sqrt ((n : ℝ) * (S : ℝ)) := by
      have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) * (S : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have h2 : 2 * (K : ℝ) * (A_T : ℝ) * ((g * 2 ^ h₀ : ℕ) : ℝ) ≤
        4 * (K : ℝ) * (A_T : ℝ) * Real.sqrt ((n : ℝ) * (S : ℝ)) := by
      have hk_nn : 0 ≤ 2 * (K : ℝ) * (A_T : ℝ) := by positivity
      nlinarith
    linarith
  -- Multiply `hCmax_r` and `hloc_r`: `√(n * S) / S = √(n / S)`!
  have hsqrt_cancel : Real.sqrt ((n : ℝ) * (S : ℝ)) / (S : ℝ) =
      Real.sqrt ((n : ℝ) / (S : ℝ)) := by
    have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_div (Nat.cast_nonneg n)]
    have hself : Real.sqrt (S : ℝ) / (S : ℝ) = 1 / Real.sqrt (S : ℝ) := by
      rw [div_eq_div_iff hSpos.ne' (Real.sqrt_pos.mpr hSpos).ne', one_mul,
        Real.mul_self_sqrt hSpos.le]
    rw [mul_div_assoc, hself, mul_one_div]
  change ((Cmax * loc : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc (Cmax : ℝ) * (loc : ℝ)
      ≤ (144 * ((K : ℝ) + 1) * (max m n : ℝ) / (S : ℝ)) *
          (4 * ((K : ℝ) + 1) * (A_T : ℝ) * Real.sqrt ((n : ℝ) * (S : ℝ))) :=
        mul_le_mul hCmax_r hloc_r (Nat.cast_nonneg loc) (by positivity)
    _ = 576 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
          (Real.sqrt ((n : ℝ) * (S : ℝ)) / (S : ℝ)) := by ring
    _ = 576 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
          Real.sqrt ((n : ℝ) / (S : ℝ)) := by rw [hsqrt_cancel]
    _ ≤ 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
          Real.sqrt ((n : ℝ) / (S : ℝ)) := by gcongr; norm_num

/-! ### Output-sensitive `k`-ListCollision machines (`main.tex:422`) -/

private theorem card_setCollision_le_mul {n : ℕ} {D : Type*} [DecidableEq D]
    (A B : Fin n → D) :
    (setCollision A B).card ≤ n * n := by
  have hinj : Set.InjOn (fun t : Fin n × Fin n × D ↦ (t.1, t.2.1))
      (setCollision A B : Set (Fin n × Fin n × D)) := by
    rintro ⟨i₁, j₁, x₁⟩ h₁ ⟨i₂, j₂, x₂⟩ h₂ he
    rw [Finset.mem_coe, mem_setCollision_iff] at h₁ h₂
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact Prod.ext rfl (Prod.ext rfl (h₁.1.symm.trans h₂.1))
  calc (setCollision A B).card
      = ((setCollision A B).image fun t ↦ (t.1, t.2.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
    _ = n * n := by simp

/-- **Output-sensitive `k`-ListCollision machine (adaptive `LD`, `main.tex:422`).**
Given `n, k ≥ 1`, space/time budgets `S₀, A_T` (`1 ≤ A_T`), and deterministic `LD` programs of
space `S₀` and time `A_T * 2 ^ h` on `PadDomain (2 ^ K) D` (`K = Nat.log 2 n + 1`), produces a
finite-state `AdaptiveQueryMachine` solving `k`-ListCollision in space
`S₀ + 6 K + log₂(|D| + 4n + 1) + log₂ A_T + 8` and time `32 (K + 1) A_T max(m, n) √n`. -/
theorem exists_kListCollision_machine_adaptive {n k S₀ A_T : ℕ} {D : Type}
    [Fintype D] [DecidableEq D] (hn : 1 ≤ n) (hk : 1 ≤ k) (hA : 1 ≤ A_T)
    (P : (h : ℕ) → DecisionBranchingProgram
      (Fin (2 ^ h) ⊕ Fin (2 ^ h)) (PadDomain (2 ^ (Nat.log 2 n + 1)) D))
    (hPTS : ∀ h, 1 ≤ h → h ≤ Nat.log 2 n + 1 → (P h).HasTimeSpace S₀ (A_T * 2 ^ h)) :
    let K := Nat.log 2 n + 1
    let N := 2 ^ K
    let S' := S₀ + 6 * K + Nat.log 2 (Fintype.card D + 2 * N + 1) + Nat.log 2 A_T + 8
    ∃ (σ : Type) (_ : Fintype σ)
      (M : AdaptiveQueryMachine σ (Fin n ⊕ Fin n) D (Fin n × Fin n × D)),
      Fintype.card σ ≤ 2 ^ S' ∧
      ∀ (A B : Fin n → D),
        (∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ N) (hs' : s' + 2 ^ h ≤ N),
          1 ≤ h → h ≤ K →
          (P h).eval (subSliceInput
              (Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B))
              (2 ^ h) s s' hs hs') =
            listDistinctness (subSliceInput
              (Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B))
              (2 ^ h) s s' hs hs')) →
        let m := min k (setCollision A B).card
        ∃ (t : ℕ) (sf : σ) (out : List (Fin n × Fin n × D)),
          M.runSteps (Sum.elim A B) t M.init = (sf, out) ∧
          M.halted sf = true ∧
          out.Nodup ∧
          out.length = m ∧
          IsKListCollisionOutput k A B out.toFinset ∧
          (t : ℝ) ≤ 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * Real.sqrt (n : ℝ) := by
  intro K N S'
  have hn_le_N : n ≤ N := (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  have hN_le_2n : N ≤ 2 * n := by
    dsimp [N, K]; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  let k' : ℕ := min k (n * n)
  have hk'1 : 1 ≤ k' := le_min hk (Nat.mul_pos hn hn)
  have hk'_N2 : k' ≤ N ^ 2 :=
    (min_le_right _ _).trans (by rw [sq]; exact Nat.mul_le_mul hn_le_N hn_le_N)
  obtain ⟨σ, hfin, Mraw, hcard, hrun⟩ :=
    exists_alg2_dyadic_machine (K := K) (k := k') (S₀ := S₀) (Tmax := A_T * N)
      (E := PadDomain N D) hk'1 (fun h ↦ A_T * 2 ^ h)
      (fun h _ hhK ↦ Nat.mul_le_mul_left A_T (Nat.pow_le_pow_right (by norm_num) hhK))
      P hPTS
  let _ : Fintype σ := hfin
  have hcardE : Fintype.card (PadDomain N D) = Fintype.card D + 2 * N := card_padDomain N D
  have hσ_le : Fintype.card σ ≤ 2 ^ S' := by
    rw [hcard, hcardE]
    exact card_alg2_le_two_pow (Nat.succ_le_succ (Nat.zero_le _)) hk'_N2 hA
  refine ⟨σ, hfin, unpadQueryMachine hn Mraw, hσ_le, fun A B hPok ↦ ?_⟩
  have hsc_le_n2 : (setCollision A B).card ≤ n * n := card_setCollision_le_mul A B
  have hmin_eq : min k' (setCollision A B).card = min k (setCollision A B).card := by
    dsimp [k']; omega
  have hmin_pad : min k' (setCollision (padListLeft (N := N) A) (padListRight (N := N) B)).card =
      min k (setCollision A B).card := by
    rw [card_setCollision_padList hn_le_N, hmin_eq]
  obtain ⟨t, sf, out, hr, hhalt, hnd, hsub, hlen, ht⟩ := hrun (padListLeft A) (padListRight B) hPok
  obtain ⟨hnd', hlen', hspec'⟩ :=
    isKListCollisionOutput_filterMap_unpad hn_le_N A B out hnd hsub hlen
  rw [hmin_eq] at hlen'
  have hspec_k : IsKListCollisionOutput k A B (out.filterMap (unpadCollision (n := n))).toFinset :=
    ⟨hspec'.1, hspec'.2.trans hmin_eq⟩
  refine ⟨t, sf, out.filterMap (unpadCollision (n := n)), ?_,
    by rw [halted_unpadQueryMachine]; exact hhalt, hnd', hlen', hspec_k, ?_⟩
  · rw [init_unpadQueryMachine, runSteps_unpadQueryMachine, hr]
  · rw [hmin_pad] at ht
    exact (Nat.cast_le.mpr ht).trans (alg2_time_bound hn hN_le_2n hA)

/-- **Output-sensitive `k`-ListCollision machine (oblivious `LD`, `main.tex:422`).**
When each `(P h)` is oblivious, solves `k`-ListCollision for `1 ≤ S ≤ n` in space `Õ(S)` and time
`2048 (K + 1)² A_T max(m, n) √(n / S)`. -/
theorem exists_kListCollision_machine_oblivious {n k S S₀ A_T : ℕ} {D : Type}
    [Fintype D] [DecidableEq D] (hn : 1 ≤ n) (hk : 1 ≤ k) (hS : 1 ≤ S) (hSn : S ≤ n)
    (hA : 1 ≤ A_T)
    (P : (h : ℕ) → DecisionBranchingProgram
      (Fin (2 ^ h) ⊕ Fin (2 ^ h)) (PadDomain (2 ^ (Nat.log 2 n + 1)) D))
    (hPTS : ∀ h, 1 ≤ h → h ≤ Nat.log 2 n + 1 → (P h).HasTimeSpace S₀ (A_T * 2 ^ h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ Nat.log 2 n + 1 → (P h).IsOblivious) :
    let K := Nat.log 2 n + 1
    let N := 2 ^ K
    let S' := S * (S₀ + 16 * K * K) + 10 * K +
      Nat.log 2 (Fintype.card D + 2 * N + 1) + Nat.log 2 A_T + 16
    ∃ (σ : Type) (_ : Fintype σ)
      (M : AdaptiveQueryMachine σ (Fin n ⊕ Fin n) D (Fin n × Fin n × D)),
      Fintype.card σ ≤ 2 ^ S' ∧
      ∀ (A B : Fin n → D),
        (∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ N) (hs' : s' + 2 ^ h ≤ N),
          1 ≤ h → h ≤ K →
          (P h).eval (subSliceInput
              (Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B))
              (2 ^ h) s s' hs hs') =
            listDistinctness (subSliceInput
              (Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B))
              (2 ^ h) s s' hs hs')) →
        let m := min k (setCollision A B).card
        ∃ (t : ℕ) (sf : σ) (out : List (Fin n × Fin n × D)),
          M.runSteps (Sum.elim A B) t M.init = (sf, out) ∧
          M.halted sf = true ∧
          out.Nodup ∧
          out.length = m ∧
          IsKListCollisionOutput k A B out.toFinset ∧
          (t : ℝ) ≤ 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
            Real.sqrt ((n : ℝ) / (S : ℝ)) := by
  intro K N S'
  by_cases hS4 : 4 ≤ S
  · have hn_lt_N : n < N := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hn_le_N : n ≤ N := hn_lt_N.le
    have hN_le_2n : N ≤ 2 * n := by
      dsimp [N, K]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hK2 : 2 ≤ K := by
      have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
      dsimp [K]; omega
    let p : ℕ := S / 4
    have hp1 : 1 ≤ p := by dsimp [p]; omega
    have hBp_S : 4 * p ≤ S := by dsimp [p]; omega
    have hBp_N : 4 * p ≤ N := (hBp_S.trans hSn).trans hn_le_N
    let k' : ℕ := min k (n * n)
    have hk'1 : 1 ≤ k' := le_min hk (Nat.mul_pos hn hn)
    have hk'_N2 : k' ≤ N ^ 2 :=
      (min_le_right _ _).trans (by rw [sq]; exact Nat.mul_le_mul hn_le_N hn_le_N)
    let _ : Nonempty (PadDomain N D) := ⟨Sum.inr (false, ⟨0, Nat.two_pow_pos K⟩)⟩
    obtain ⟨σ, hfin, Mraw, hcard, hrun⟩ :=
      exists_alg3_dyadic_machine (K := K) (k := k') (p := p) (S₀ := S₀) (Tmax := A_T * N)
        (E := PadDomain N D) hK2 hk'1 hp1 hBp_N (fun h ↦ A_T * 2 ^ h)
        (fun h _ hh2 ↦ Nat.mul_le_mul_left A_T
          (Nat.pow_le_pow_right (by norm_num) (hh2.trans (Nat.div_le_self K 2))))
        P (fun h h1 hh2 ↦ hPTS h h1 (hh2.trans (Nat.div_le_self K 2)))
        (fun h h1 hh2 ↦ hPobl h h1 (hh2.trans (Nat.div_le_self K 2)))
    let _ : Fintype σ := hfin
    have hcardE : Fintype.card (PadDomain N D) = Fintype.card D + 2 * N := card_padDomain N D
    have hnG_le : (2 ^ (K - K / 2) + 2 * Nat.sqrt p - 1) / (2 * Nat.sqrt p) ≤ N := by
      have hg2 : 2 ≤ 2 * Nat.sqrt p := by
        have := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ p); omega
      have hM_le : 2 ^ (K - K / 2) ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have h1 : (2 ^ (K - K / 2) + 2 * Nat.sqrt p - 1) / (2 * Nat.sqrt p) <
          2 ^ (K - K / 2) + 1 := by
        refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
        rw [Nat.add_mul, one_mul]
        have hM1 : 1 ≤ 2 ^ (K - K / 2) := Nat.one_le_two_pow
        have hMg : 2 ^ (K - K / 2) ≤ 2 ^ (K - K / 2) * (2 * Nat.sqrt p) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact (Nat.le_of_lt_succ h1).trans hM_le
    have hσ_le : Fintype.card σ ≤ 2 ^ S' := by
      rw [hcard, hcardE]
      exact card_alg3_le_two_pow hK2 hk'_N2 hp1 hBp_S (hSn.trans hn_le_N) hA hnG_le
    refine ⟨σ, hfin, unpadQueryMachine hn Mraw, hσ_le, fun A B hPok ↦ ?_⟩
    have hsc_le_n2 : (setCollision A B).card ≤ n * n := card_setCollision_le_mul A B
    have hmin_eq : min k' (setCollision A B).card = min k (setCollision A B).card := by
      dsimp [k']; omega
    have hmin_pad :
        min k' (setCollision (padListLeft (N := N) A) (padListRight (N := N) B)).card =
        min k (setCollision A B).card := by
      rw [card_setCollision_padList hn_le_N, hmin_eq]
    obtain ⟨t, sf, out, hr, hhalt, hnd, hsub, hlen, ht⟩ :=
      hrun (padListLeft A) (padListRight B)
        (fun h s s' hs hs' h1 hh2 ↦ hPok h s s' hs hs' h1 (hh2.trans (Nat.div_le_self K 2)))
    obtain ⟨hnd', hlen', hspec'⟩ :=
      isKListCollisionOutput_filterMap_unpad hn_le_N A B out hnd hsub hlen
    rw [hmin_eq] at hlen'
    have hspec_k : IsKListCollisionOutput k A B
        (out.filterMap (unpadCollision (n := n))).toFinset :=
      ⟨hspec'.1, hspec'.2.trans (by rw [hmin_eq])⟩
    refine ⟨t, sf, out.filterMap (unpadCollision (n := n)), ?_,
      by rw [halted_unpadQueryMachine]; exact hhalt, hnd', hlen', hspec_k, ?_⟩
    · rw [init_unpadQueryMachine, runSteps_unpadQueryMachine, hr]
    · rw [hmin_pad] at ht
      exact (Nat.cast_le.mpr ht).trans (alg3_time_bound hK2 hS4 hSn hn_le_N hN_le_2n hA)
  · -- Small space `1 ≤ S ≤ 3`: Algorithm 2 already achieves `S' = Õ(1) = Õ(S)` and
    -- `T' ≤ 32 (K+1) A_T max(m,n) √n ≤ 64 (K+1) A_T max(m,n) √(n / S)`!
    obtain ⟨σ, hfin, M, hσ, hrun⟩ :=
      exists_kListCollision_machine_adaptive (k := k) hn hk hA P hPTS
    let _ : Fintype σ := hfin
    have hS_mono : S₀ + 6 * K + Nat.log 2 (Fintype.card D + 2 * N + 1) + Nat.log 2 A_T + 8 ≤
        S' := by
      dsimp [S']
      have h1 : S₀ + 16 * K * K ≤ S * (S₀ + 16 * K * K) := le_mul_of_one_le_left (Nat.zero_le _) hS
      omega
    refine ⟨σ, hfin, M, hσ.trans (Nat.pow_le_pow_right (by norm_num) hS_mono), fun A B hPok ↦ ?_⟩
    intro m
    obtain ⟨t, sf, out, hr, hh, hnd, hlen, hspec, ht⟩ := hrun A B hPok
    refine ⟨t, sf, out, hr, hh, hnd, hlen, hspec, ?_⟩
    change (t : ℝ) ≤ 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * Real.sqrt (n : ℝ) at ht
    refine ht.trans ?_
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / (S : ℝ)) := by
      have hS_le4 : (S : ℝ) ≤ 4 := by exact_mod_cast (show S ≤ 4 by omega)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
      rw [show (2 : ℝ) ^ 2 * ((n : ℝ) / (S : ℝ)) = (4 * (n : ℝ)) / (S : ℝ) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hK_sq : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := le_self_pow₀ hK1 (by norm_num)
    calc 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (max m n : ℝ) * Real.sqrt (n : ℝ)
        ≤ 32 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
            (2 * Real.sqrt ((n : ℝ) / (S : ℝ))) := by gcongr
      _ ≤ 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
            Real.sqrt ((n : ℝ) / (S : ℝ)) := by
          have : 0 ≤ ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (max m n : ℝ) *
            Real.sqrt ((n : ℝ) / (S : ℝ)) := by positivity
          linarith

/-! ### Theorem 4.3: Element Distinctness and Set Collision -/

/-- Polylogarithmic upper-bound predicate for deterministic `ElementDistinctness` branching
programs (Definition 6, `main.tex:330-332, 342-344`): space `Õ(1)` and time `Õ(m)` over any finite
domain `D` (where `log₂(m + |D| + 2) = Θ(log m)` whenever `|D| = poly(m)`). -/
@[expose]
def HasPolylogDetED (oblivious : Bool) : Prop :=
  ∃ (C_S C_T : ℝ) (d_S d_T : ℕ), 0 < C_S ∧ 0 < C_T ∧
    ∀ (m : ℕ) (E : Type) [Fintype E] [DecidableEq E], 1 ≤ m →
      ∃ (S₀ T₀ : ℕ) (P : DecisionBranchingProgram (Fin m) E),
        P.HasTimeSpace S₀ T₀ ∧
        (oblivious = true → P.IsOblivious) ∧
        P.Computes (elementDistinctness (n := m) (D := E)) ∧
        (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_S ∧
        (T₀ : ℝ) ≤ C_T * (m : ℝ) * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_T

/-- Extract uniform integer budgets `(S₀, A_T)` from a polylogarithmic time-space bound across all
dyadic levels `1 ≤ h ≤ K = Nat.log 2 n + 1` over a polynomial-size domain `|D| ≤ C_D (n+2)^d_D`. -/
theorem uniform_level_budgets {C_S C_T C_D : ℝ} {d_S d_T d_D : ℕ}
    (hCS : 0 < C_S) (hCT : 0 < C_T) (hCD : 0 < C_D) :
    ∃ (B_S B_T : ℝ) (e_S e_T : ℕ), 1 ≤ B_S ∧ 1 ≤ B_T ∧
      ∀ (n cardD cardE : ℕ), 1 ≤ n → cardE ≤ cardD + 8 * n →
        (cardD : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
        let L := Real.logb 2 ((n : ℝ) + 2)
        let S₀ := ⌈C_S * (B_S * L) ^ d_S⌉₊
        let A_T := max 1 ⌈2 * C_T * (B_S * L) ^ d_T⌉₊
        (∀ m, 1 ≤ m → m ≤ 4 * n →
          C_S * (Real.logb 2 ((m : ℝ) + (cardE : ℝ) + 2)) ^ d_S ≤ (S₀ : ℝ)) ∧
        (∀ h, 1 ≤ h → 2 ^ h ≤ 2 * n →
          C_T * ((2 * 2 ^ h : ℕ) : ℝ) *
            (Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) + (cardE : ℝ) + 2)) ^ d_T ≤
            ((A_T * 2 ^ h : ℕ) : ℝ)) ∧
        (S₀ : ℝ) ≤ B_T * L ^ e_S ∧
        (A_T : ℝ) ≤ B_T * L ^ e_T ∧
        (Nat.log 2 A_T : ℝ) ≤ 2 * B_T * L := by
  obtain ⟨C_L, hCL1, hsub⟩ := logb_subinstance_le (d_D := d_D) hCD
  let B_T : ℝ := max 1 (max (C_S * C_L ^ d_S + 1)
    (max (2 * C_T * C_L ^ d_T + 2) (Real.logb 2 (2 * C_T * C_L ^ d_T + 4) + (d_T : ℝ) + 2)))
  refine ⟨C_L, B_T, d_S, d_T, hCL1, le_max_left 1 _, fun n cardD cardE hn hE hD ↦ ?_⟩
  intro L S₀ A_T
  have hL1 : (1 : ℝ) ≤ L := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m _ hm4
    have hlog := hsub hn hm4 hE hD
    have hnn : 0 ≤ Real.logb 2 ((m : ℝ) + (cardE : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) cardE])
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog d_S) hCS.le).trans (Nat.le_ceil _)
  · intro h _ h2h
    have hlog := hsub hn (show 2 * 2 ^ h ≤ 4 * n by omega) hE hD
    have hnn : 0 ≤ Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) + (cardE : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * 2 ^ h), Nat.cast_nonneg (α := ℝ) cardE])
    have hA_ge : 2 * C_T * (C_L * L) ^ d_T ≤ (A_T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    calc C_T * ((2 * 2 ^ h : ℕ) : ℝ) *
          (Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) + (cardE : ℝ) + 2)) ^ d_T
        ≤ C_T * ((2 * 2 ^ h : ℕ) : ℝ) * (C_L * L) ^ d_T :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog d_T) (by positivity)
      _ = (2 * C_T * (C_L * L) ^ d_T) * ((2 ^ h : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (A_T : ℝ) * ((2 ^ h : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hA_ge (by positivity)
      _ = ((A_T * 2 ^ h : ℕ) : ℝ) := (Nat.cast_mul A_T (2 ^ h)).symm
  · have h1 : (S₀ : ℝ) ≤ C_S * C_L ^ d_S * L ^ d_S + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ C_S * (C_L * L) ^ d_S by positivity)).le.trans_eq (by ring)
    have hLp : (1 : ℝ) ≤ L ^ d_S := one_le_pow₀ hL1
    have hB : C_S * C_L ^ d_S + 1 ≤ B_T :=
      (le_max_left _ _).trans (le_max_right 1 _)
    calc (S₀ : ℝ) ≤ (C_S * C_L ^ d_S + 1) * L ^ d_S := by nlinarith
      _ ≤ B_T * L ^ d_S := mul_le_mul_of_nonneg_right hB (by positivity)
  · have hceil : (⌈2 * C_T * (C_L * L) ^ d_T⌉₊ : ℝ) ≤ 2 * C_T * C_L ^ d_T * L ^ d_T + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ 2 * C_T * (C_L * L) ^ d_T by positivity)).le.trans_eq (by ring)
    have hLp : (1 : ℝ) ≤ L ^ d_T := one_le_pow₀ hL1
    have h0 : 0 ≤ 2 * C_T * C_L ^ d_T := by positivity
    have hAT_ub : (A_T : ℝ) ≤ (2 * C_T * C_L ^ d_T + 2) * L ^ d_T := by
      change ((max 1 ⌈2 * C_T * (C_L * L) ^ d_T⌉₊ : ℕ) : ℝ) ≤ _
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by nlinarith) (by nlinarith)
    have hB : 2 * C_T * C_L ^ d_T + 2 ≤ B_T :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))
    exact hAT_ub.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  · have h0_ct : 0 ≤ 2 * C_T * C_L ^ d_T := by positivity
    have hceil : (⌈2 * C_T * (C_L * L) ^ d_T⌉₊ : ℝ) ≤ 2 * C_T * C_L ^ d_T * L ^ d_T + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ 2 * C_T * (C_L * L) ^ d_T by positivity)).le.trans_eq (by ring)
    have hLp : (1 : ℝ) ≤ L ^ d_T := one_le_pow₀ hL1
    have hAT_ub : (A_T : ℝ) + 2 ≤ (2 * C_T * C_L ^ d_T + 4) * L ^ d_T := by
      have hm : (A_T : ℝ) ≤ (2 * C_T * C_L ^ d_T + 2) * L ^ d_T := by
        change ((max 1 ⌈2 * C_T * (C_L * L) ^ d_T⌉₊ : ℕ) : ℝ) ≤ _
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (by nlinarith) (by nlinarith)
      nlinarith
    have hB : Real.logb 2 (2 * C_T * C_L ^ d_T + 4) + (d_T : ℝ) + 2 ≤ B_T :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))
    have hlog_nn : 0 ≤ Real.logb 2 (2 * C_T * C_L ^ d_T + 4) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hlogL : Real.logb 2 L ≤ 2 * L := by
      have hc1 : L ≤ (2 : ℝ) ^ (L + 1) := calc
        L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
        _ ≤ (2 : ℝ) ^ ⌈L⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈L⌉₊)).le
        _ = (2 : ℝ) ^ ((⌈L⌉₊ : ℝ)) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (L + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one (by linarith)).le
      calc Real.logb 2 L ≤ Real.logb 2 ((2 : ℝ) ^ (L + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hc1
        _ = L + 1 := Real.logb_rpow (by norm_num) (by norm_num)
        _ ≤ 2 * L := by linarith
    calc (Nat.log 2 A_T : ℝ) ≤ Real.logb 2 ((A_T : ℝ) + 2) := natLog_le_logb_add_two A_T
      _ ≤ Real.logb 2 ((2 * C_T * C_L ^ d_T + 4) * L ^ d_T) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hAT_ub
      _ = Real.logb 2 (2 * C_T * C_L ^ d_T + 4) + (d_T : ℝ) * Real.logb 2 L := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      _ ≤ (Real.logb 2 (2 * C_T * C_L ^ d_T + 4) + 2 * (d_T : ℝ)) * L := by
          have : Real.logb 2 (2 * C_T * C_L ^ d_T + 4) ≤
              Real.logb 2 (2 * C_T * C_L ^ d_T + 4) * L := le_mul_of_one_le_right hlog_nn hL1
          have : (d_T : ℝ) * Real.logb 2 L ≤ 2 * (d_T : ℝ) * L := by
            have := Nat.cast_nonneg (α := ℝ) d_T; nlinarith
          linarith
      _ ≤ 2 * B_T * L := by
          have : Real.logb 2 (2 * C_T * C_L ^ d_T + 4) + 2 * (d_T : ℝ) ≤ 2 * B_T := by
            have := Nat.cast_nonneg (α := ℝ) d_T; linarith
          nlinarith

/-- **Theorem 4.3 (`\label{thm:ed}`, `main.tex:342-400`).**
1. Adaptive deterministic `ED` (`S = Õ(1)`, `T = Õ(n)`) implies deterministic `SetCollision` in
   `S' = Õ(1)` and `T' = Õ(n^(3 / 2))` over any polynomial-size domain `|D| ≤ C_D · (n + 2)^d_D`.
2. Oblivious deterministic `ED` (`S = Õ(1)`, `T = Õ(n)`) implies deterministic `SetCollision` in
   `S' = Õ(S)` and `T' = Õ(√(n³ / S))` for every `1 ≤ S ≤ n`. -/
theorem thm_ed {C_D : ℝ} {d_D : ℕ} (hCD : 0 < C_D) :
    (HasPolylogDetED false →
      ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
        ∀ (n : ℕ) (D : Type) [Fintype D] [DecidableEq D],
          1 ≤ n → (Fintype.card D : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
          ∃ (S' T' : ℕ)
            (Q : LayeredBranchingProgram (Fin n ⊕ Fin n) D (Fin n × Fin n × D)),
            Q.HasTimeSpace S' T' ∧
            ComputesSetCollision Q ∧
            (S' : ℝ) ≤ C_S' * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
            (T' : ℝ) ≤ C_T' * (n : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T') ∧
    (HasPolylogDetED true →
      ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
        ∀ (n S : ℕ) (D : Type) [Fintype D] [DecidableEq D],
          1 ≤ n → 1 ≤ S → S ≤ n → (Fintype.card D : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
          ∃ (S' T' : ℕ)
            (Q : LayeredBranchingProgram (Fin n ⊕ Fin n) D (Fin n × Fin n × D)),
            Q.HasTimeSpace S' T' ∧
            ComputesSetCollision Q ∧
            (S' : ℝ) ≤ C_S' * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
            (T' : ℝ) ≤ C_T' * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T') := by
  obtain ⟨C_L, hCL1, hlogD⟩ := logb_subinstance_le (d_D := d_D) hCD
  constructor
  -- Part 1: General deterministic `ED` -> `SetCollision` in `S' = Õ(1)`, `T' = Õ(n^(3/2))`.
  · rintro ⟨C_S, C_T, d_S, d_T, hCS, hCT, hED⟩
    obtain ⟨B_S, B_T, e_S, e_T, _, hBT1, hbud⟩ :=
      uniform_level_budgets (d_S := d_S) (d_T := d_T) hCS hCT hCD
    let d_S' : ℕ := max 1 e_S
    let d_T' : ℕ := e_T + 1
    let C_S' : ℝ := 3 * B_T + C_L + 20
    let C_T' : ℝ := 96 * B_T + 2
    refine ⟨C_S', C_T', d_S', d_T', by positivity, by positivity,
      fun n D _ _ hn hD ↦ ?_⟩
    let K : ℕ := Nat.log 2 n + 1
    let N : ℕ := 2 ^ K
    have hN_le_2n : N ≤ 2 * n := by
      dsimp [N, K]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    let E := PadDomain N D
    have hcardE : Fintype.card E = Fintype.card D + 2 * N := card_padDomain N D
    have hcardE_le : Fintype.card E ≤ Fintype.card D + 8 * n := by omega
    let L : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hL1 : (1 : ℝ) ≤ L := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hKL : (K : ℝ) ≤ 2 * L := by
      have := natLog_le_logb_add_two n; dsimp [K, L]; push_cast; linarith
    obtain ⟨hS_ok, hT_ok, hS0_ub, hAT_ub, hlogA_ub⟩ :=
      hbud n (Fintype.card D) (Fintype.card E) hn hcardE_le hD
    set S₀ := ⌈C_S * (B_S * L) ^ d_S⌉₊
    set A_T := max 1 ⌈2 * C_T * (B_S * L) ^ d_T⌉₊
    -- Select a converted `ED` program `P h` for each dyadic level `1 ≤ h ≤ K`!
    have hexP : ∀ h : ℕ, ∃ Ph : DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E,
        (1 ≤ h → h ≤ K →
          Ph.HasTimeSpace S₀ (A_T * 2 ^ h) ∧
          ∀ (A' B' : Fin (2 ^ h) → E), Function.Injective A' → Function.Injective B' →
            Ph.eval (Sum.elim A' B') = listDistinctness (Sum.elim A' B')) := by
      intro h
      by_cases hh : 1 ≤ h ∧ h ≤ K
      · rcases hh with ⟨h1, h2⟩
        have h2h : 2 ^ h ≤ 2 * n :=
          (Nat.pow_le_pow_right (by norm_num) h2).trans hN_le_2n
        have h2h_pos : 1 ≤ 2 * 2 ^ h := by have := Nat.two_pow_pos h; omega
        have h2h_4n : 2 * 2 ^ h ≤ 4 * n := by omega
        obtain ⟨Sh, Th, P0, hP0TS, _, hP0c, hSh, hTh⟩ := hED (2 * 2 ^ h) E h2h_pos
        have hSh_le : Sh ≤ S₀ :=
          Nat.cast_le (α := ℝ).mp (hSh.trans (hS_ok (2 * 2 ^ h) h2h_pos h2h_4n))
        have hTh_le : Th ≤ A_T * 2 ^ h :=
          Nat.cast_le (α := ℝ).mp (hTh.trans (hT_ok h h1 h2h))
        refine ⟨listDistinctnessOfElementDistinctness P0, fun _ _ ↦
          ⟨hasTimeSpace_listDistinctnessOfED (hP0TS.mono hSh_le hTh_le),
           fun _ _ hA' hB' ↦ eval_listDistinctnessOfED hP0c hA' hB'⟩⟩
      · exact ⟨TerminalBranchingProgram.const false, fun h1 h2 ↦ (hh ⟨h1, h2⟩).elim⟩
    choose P hP using hexP
    obtain ⟨σ, hfin, M, hσ, hrun⟩ :=
      exists_kListCollision_machine_adaptive (k := n) hn hn (le_max_left 1 _) P
        (fun h h1 h2 ↦ (hP h h1 h2).1)
    let instFinσ : Fintype σ := hfin
    let S' : ℕ := S₀ + 6 * K + Nat.log 2 (Fintype.card D + 2 * N + 1) + Nat.log 2 A_T + 8
    let T' : ℕ := ⌈32 * ((K : ℝ) + 1) * (A_T : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)⌉₊
    let Q := M.toLayeredBP T' (Sum.inl ⟨0, hn⟩)
    refine ⟨S', T', Q, M.hasTimeSpace_toLayeredBP _ hσ le_rfl, ?_, ?_, ?_⟩
    · intro A B hA hB
      have hsub_ok : ∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ N) (hs' : s' + 2 ^ h ≤ N),
          1 ≤ h → h ≤ K →
          (P h).eval (subSliceInput (Sum.elim (padListLeft A) (padListRight B))
            (2 ^ h) s s' hs hs') =
          listDistinctness (subSliceInput (Sum.elim (padListLeft A) (padListRight B))
            (2 ^ h) s s' hs hs') := by
        intro h s s' hs hs' h1 h2
        let subA : Fin (2 ^ h) → E := fun i ↦ padListLeft A ⟨s + i.val, by omega⟩
        let subB : Fin (2 ^ h) → E := fun j ↦ padListRight B ⟨s' + j.val, by omega⟩
        have hseq : subSliceInput (Sum.elim (padListLeft A) (padListRight B))
            (2 ^ h) s s' hs hs' = Sum.elim subA subB := by
          funext z; cases z <;> rfl
        rw [hseq]
        exact (hP h h1 h2).2 subA subB
          (fun _ _ he ↦ Fin.ext (by
            have hv := congrArg Fin.val (padListLeft_injective hA he); dsimp at hv; omega))
          (fun _ _ he ↦ Fin.ext (by
            have hv := congrArg Fin.val (padListRight_injective hB he); dsimp at hv; omega))
      obtain ⟨t, sf, out, hr, hh, _, _, hspec, ht⟩ := hrun A B hsub_ok
      have hcard_le : (setCollision A B).card ≤ n := card_setCollision_le hB
      rw [max_eq_right (Nat.cast_le.mpr (min_le_left n _))] at ht
      have ht_le : t ≤ T' := Nat.cast_le (α := ℝ).mp (ht.trans (Nat.le_ceil _))
      rw [M.pathOutputs_toLayeredBP, M.runSteps_eq_of_halted_le _ _ ht_le (by rw [hr]; exact hh),
        hr]
      exact Finset.eq_of_subset_of_card_le hspec.1
        (by rw [hspec.2, min_eq_right hcard_le])
    · clear Q hrun M hσ instFinσ hfin σ hP P
      have hlogE : (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) ≤ C_L * L := by
        calc (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ)
            ≤ Real.logb 2 (((1 : ℕ) : ℝ) + ((Fintype.card D + 2 * N : ℕ) : ℝ) + 2) := by
              refine (natLog_le_logb_add_two _).trans
                (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_)
              push_cast; linarith
          _ ≤ C_L * L :=
              hlogD (m := 1) (cardD := Fintype.card D) (cardE := Fintype.card D + 2 * N)
                hn (by omega) (by omega) hD
      have hp1 : L ≤ L ^ d_S' := by
        simpa using pow_le_pow_right₀ hL1 (le_max_left 1 e_S)
      have hp2 : L ^ e_S ≤ L ^ d_S' := pow_le_pow_right₀ hL1 (le_max_right 1 e_S)
      have hSc : (S' : ℝ) = (S₀ : ℝ) + 6 * (K : ℝ) +
          (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) + (Nat.log 2 A_T : ℝ) + 8 := by
        dsimp [S']; push_cast; ring
      rw [hSc]
      have h1 : (S₀ : ℝ) ≤ B_T * L ^ d_S' :=
        hS0_ub.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
      have h2 : 6 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
          (Nat.log 2 A_T : ℝ) + 8 ≤ (12 + C_L + 2 * B_T + 8) * L ^ d_S' := by
        have : 6 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
            (Nat.log 2 A_T : ℝ) + 8 ≤ (12 + C_L + 2 * B_T + 8) * L := by linarith
        exact this.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      dsimp [C_S']; linarith
    · clear Q hrun M hσ instFinσ hfin σ hP P
      have hn32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
        congr 1; norm_num
      have hn32_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have hLd : (1 : ℝ) ≤ L ^ d_T' := one_le_pow₀ hL1
      have hK1 : (K : ℝ) + 1 ≤ 3 * L := by linarith
      have hmain : 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) ≤
          96 * B_T * (n : ℝ) ^ ((3 : ℝ) / 2) * L ^ d_T' := by
        calc 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)
            = 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [mul_assoc _ (n : ℝ), hn32]
          _ ≤ 32 * (3 * L) * (B_T * L ^ e_T) * (n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
          _ = 96 * B_T * (n : ℝ) ^ ((3 : ℝ) / 2) * L ^ d_T' := by
              dsimp [d_T']; rw [pow_succ]; ring
      have hceil : (T' : ℝ) ≤ 32 * ((K : ℝ) + 1) * (A_T : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * L ^ d_T' :=
        one_le_mul_of_one_le_of_one_le hn32_ge1 hLd
      dsimp [C_T']; linarith
  -- Part 2: Oblivious deterministic `ED` -> `SetCollision` in `S' = Õ(S)`, `T' = Õ(√(n³ / S))`.
  · rintro ⟨C_S, C_T, d_S, d_T, hCS, hCT, hED⟩
    obtain ⟨B_S, B_T, e_S, e_T, _, hBT1, hbud⟩ :=
      uniform_level_budgets (d_S := d_S) (d_T := d_T) hCS hCT hCD
    let d_S' : ℕ := max 2 e_S
    let d_T' : ℕ := e_T + 2
    let C_S' : ℝ := 3 * B_T + C_L + 100
    let C_T' : ℝ := 2048 * 9 * B_T + 2
    refine ⟨C_S', C_T', d_S', d_T', by positivity, by positivity,
      fun n S D _ _ hn hS hSn hD ↦ ?_⟩
    let K : ℕ := Nat.log 2 n + 1
    let N : ℕ := 2 ^ K
    have hN_le_2n : N ≤ 2 * n := by
      dsimp [N, K]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    let E := PadDomain N D
    have hcardE : Fintype.card E = Fintype.card D + 2 * N := card_padDomain N D
    let L : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hL1 : (1 : ℝ) ≤ L := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hKL : (K : ℝ) ≤ 2 * L := by
      have := natLog_le_logb_add_two n; dsimp [K, L]; push_cast; linarith
    obtain ⟨hS_ok, hT_ok, hS0_ub, hAT_ub, hlogA_ub⟩ :=
      hbud n (Fintype.card D) (Fintype.card E) hn (by omega) hD
    set S₀ := ⌈C_S * (B_S * L) ^ d_S⌉₊
    set A_T := max 1 ⌈2 * C_T * (B_S * L) ^ d_T⌉₊
    have hexP : ∀ h : ℕ, ∃ Ph : DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E,
        (1 ≤ h → h ≤ K →
          Ph.HasTimeSpace S₀ (A_T * 2 ^ h) ∧ Ph.IsOblivious ∧
          ∀ (A' B' : Fin (2 ^ h) → E), Function.Injective A' → Function.Injective B' →
            Ph.eval (Sum.elim A' B') = listDistinctness (Sum.elim A' B')) := by
      intro h
      by_cases hh : 1 ≤ h ∧ h ≤ K
      · rcases hh with ⟨h1, h2⟩
        have h2h : 2 ^ h ≤ 2 * n := (Nat.pow_le_pow_right (by norm_num) h2).trans hN_le_2n
        have h2h_pos : 1 ≤ 2 * 2 ^ h := by have := Nat.two_pow_pos h; omega
        have h2h_4n : 2 * 2 ^ h ≤ 4 * n := by omega
        obtain ⟨Sh, Th, P0, hP0TS, hP0obl, hP0c, hSh, hTh⟩ := hED (2 * 2 ^ h) E h2h_pos
        have hSh_le : Sh ≤ S₀ :=
          Nat.cast_le (α := ℝ).mp (hSh.trans (hS_ok (2 * 2 ^ h) h2h_pos h2h_4n))
        have hTh_le : Th ≤ A_T * 2 ^ h :=
          Nat.cast_le (α := ℝ).mp (hTh.trans (hT_ok h h1 h2h))
        refine ⟨listDistinctnessOfElementDistinctness P0, fun _ _ ↦
          ⟨hasTimeSpace_listDistinctnessOfED (hP0TS.mono hSh_le hTh_le),
           isOblivious_listDistinctnessOfED (hP0obl rfl),
           fun _ _ hA' hB' ↦ eval_listDistinctnessOfED hP0c hA' hB'⟩⟩
      · exact ⟨TerminalBranchingProgram.const false, fun h1 h2 ↦ (hh ⟨h1, h2⟩).elim⟩
    choose P hP using hexP
    obtain ⟨σ, hfin, M, hσ, hrun⟩ :=
      exists_kListCollision_machine_oblivious (k := n) hn hn hS hSn (le_max_left 1 _) P
        (fun h h1 h2 ↦ (hP h h1 h2).1) (fun h h1 h2 ↦ (hP h h1 h2).2.1)
    let instFinσ : Fintype σ := hfin
    let S' : ℕ := S * (S₀ + 16 * K * K) + 10 * K +
      Nat.log 2 (Fintype.card D + 2 * N + 1) + Nat.log 2 A_T + 16
    let T' : ℕ :=
      ⌈2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))⌉₊
    let Q := M.toLayeredBP T' (Sum.inl ⟨0, hn⟩)
    refine ⟨S', T', Q, M.hasTimeSpace_toLayeredBP _ hσ le_rfl, ?_, ?_, ?_⟩
    · intro A B hA hB
      obtain ⟨t, sf, out, hr, hh, _, _, hspec, ht⟩ := hrun A B fun h s s' hs hs' h1 h2 ↦ by
        let subA : Fin (2 ^ h) → E := fun i ↦
          padListLeft A ⟨s + i.val, by have := i.isLt; dsimp [N, K] at hs ⊢; omega⟩
        let subB : Fin (2 ^ h) → E := fun j ↦
          padListRight B ⟨s' + j.val, by have := j.isLt; dsimp [N, K] at hs' ⊢; omega⟩
        have hseq : subSliceInput (Sum.elim (padListLeft A) (padListRight B))
            (2 ^ h) s s' hs hs' = Sum.elim subA subB := by funext z; cases z <;> rfl
        rw [hseq]
        exact (hP h h1 h2).2.2 subA subB
          (fun _ _ he ↦ Fin.ext (by
            have hv := congrArg Fin.val (padListLeft_injective hA he); dsimp at hv; omega))
          (fun _ _ he ↦ Fin.ext (by
            have hv := congrArg Fin.val (padListRight_injective hB he); dsimp at hv; omega))
      rw [max_eq_right (Nat.cast_le.mpr (min_le_left n _))] at ht
      have ht_le : t ≤ T' := Nat.cast_le (α := ℝ).mp (ht.trans (Nat.le_ceil _))
      rw [M.pathOutputs_toLayeredBP, M.runSteps_eq_of_halted_le _ _ ht_le (by rw [hr]; exact hh),
        hr]
      exact Finset.eq_of_subset_of_card_le hspec.1
        (by rw [hspec.2, min_eq_right (card_setCollision_le hB)])
    · clear Q hrun M hσ instFinσ hfin σ hP P
      have hlogE : (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) ≤ C_L * L := by
        refine ((natLog_le_logb_add_two _).trans
          (Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (show ((Fintype.card D + 2 * N + 1 : ℕ) : ℝ) + 2 ≤
              ((1 : ℕ) : ℝ) + ((Fintype.card D + 2 * N : ℕ) : ℝ) + 2 by push_cast; linarith))).trans
          (hlogD (m := 1) (cardD := Fintype.card D) (cardE := Fintype.card D + 2 * N)
            hn (by omega) (by omega) hD)
      have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hp2 : L ^ 2 ≤ L ^ d_S' := pow_le_pow_right₀ hL1 (le_max_left 2 e_S)
      have hp1 : L ≤ L ^ d_S' := (le_self_pow₀ hL1 (by norm_num)).trans hp2
      have hpe : L ^ e_S ≤ L ^ d_S' := pow_le_pow_right₀ hL1 (le_max_right 2 e_S)
      have hK2 : 16 * (K : ℝ) * (K : ℝ) ≤ 64 * L ^ d_S' := by
        have hkk : (K : ℝ) * (K : ℝ) ≤ 4 * L ^ 2 :=
          (mul_self_le_mul_self (Nat.cast_nonneg K) hKL).trans_eq (by ring)
        linarith
      have hS0' : (S₀ : ℝ) ≤ B_T * L ^ d_S' :=
        hS0_ub.trans (mul_le_mul_of_nonneg_left hpe (by positivity))
      have htail : 10 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
          (Nat.log 2 A_T : ℝ) + 16 ≤ (C_L + 2 * B_T + 36) * (S : ℝ) * L ^ d_S' := by
        have h1 : 10 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
            (Nat.log 2 A_T : ℝ) + 16 ≤ (C_L + 2 * B_T + 36) * L ^ d_S' := by
          have : 10 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
              (Nat.log 2 A_T : ℝ) + 16 ≤ (C_L + 2 * B_T + 36) * L := by linarith
          exact this.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
        calc _ ≤ (C_L + 2 * B_T + 36) * 1 * L ^ d_S' := by linarith
          _ ≤ (C_L + 2 * B_T + 36) * (S : ℝ) * L ^ d_S' := by gcongr
      have hhead : (S : ℝ) * ((S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ)) ≤
          (B_T + 64) * (S : ℝ) * L ^ d_S' :=
        (mul_le_mul_of_nonneg_left
          (show (S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ) ≤ (B_T + 64) * L ^ d_S' by linarith)
          (Nat.cast_nonneg S)).trans_eq (by ring)
      have hSc : (S' : ℝ) = (S : ℝ) * ((S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ)) +
          (10 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 2 * N + 1) : ℝ) +
            (Nat.log 2 A_T : ℝ) + 16) := by dsimp [S']; push_cast; ring
      rw [hSc]; dsimp [C_S']; linarith
    · clear Q hrun M hσ instFinσ hfin σ hP P
      have hsq_eq : (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ)) =
          Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        calc (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (S : ℝ)) := by
              rw [Real.sqrt_sq (Nat.cast_nonneg n)]
          _ = Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
              rw [← Real.sqrt_mul (sq_nonneg (n : ℝ))]; congr 1; ring
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [one_pow, le_div_iff₀ (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
        calc 1 * (S : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
              mul_le_mul hn1 (by exact_mod_cast hSn) (Nat.cast_nonneg S) (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
      have hK1 : ((K : ℝ) + 1) ^ 2 ≤ 9 * L ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : (K : ℝ) + 1 ≤ 3 * L) 2).trans_eq (by ring)
      have hmain : 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (n : ℝ) *
          Real.sqrt ((n : ℝ) / (S : ℝ)) ≤
          2048 * 9 * B_T * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by
        calc 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))
            = 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
              rw [mul_assoc _ (n : ℝ), hsq_eq]
          _ ≤ 2048 * (9 * L ^ 2) * (B_T * L ^ e_T) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
              gcongr
          _ = 2048 * 9 * B_T * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by
              dsimp [d_T']; rw [pow_add]; ring
      have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) *
        (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ)) by positivity)).le
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' :=
        one_le_mul_of_one_le_of_one_le hsq1 (one_le_pow₀ hL1)
      dsimp [C_T']; linarith

/-! ### Theorem 4.4: List Distinctness and `n`-Collision -/

/-- Polylogarithmic upper-bound predicate for deterministic `ListDistinctness` branching programs
(Definition 8, `main.tex:406-408, 418-420`): space `Õ(1)` and time `Õ(m)`. -/
@[expose]
def HasPolylogDetLD (oblivious : Bool) : Prop :=
  ∃ (C_S C_T : ℝ) (d_S d_T : ℕ), 0 < C_S ∧ 0 < C_T ∧
    ∀ (m : ℕ) (E : Type) [Fintype E] [DecidableEq E], 1 ≤ m →
      ∃ (S₀ T₀ : ℕ) (P : DecisionBranchingProgram (Fin m ⊕ Fin m) E),
        P.HasTimeSpace S₀ T₀ ∧
        (oblivious = true → P.IsOblivious) ∧
        P.Computes (listDistinctness (n := m) (D := E)) ∧
        (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_S ∧
        (T₀ : ℝ) ≤ C_T * (m : ℝ) * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_T

/-- One directed bipartite block `(leftStart, rightStart, sz)` in the dyadic partition of
`{(i, j) : Fin n × Fin n | i ≠ j}` (`main.tex:424`). -/
structure BipBlock where
  /-- Dyadic tree level `t ∈ {1, ..., K}`. -/
  t : ℕ
  /-- Starting index of the left interval `[leftStart, leftStart + sz)`. -/
  leftStart : ℕ
  /-- Starting index of the right interval `[rightStart, rightStart + sz)`. -/
  rightStart : ℕ
  /-- Common dyadic interval length `2 ^ (K - t)`. -/
  sz : ℕ

/-- Enumerate all directed dyadic bipartite blocks covering `{(i, j) : Fin n × Fin n | i ≠ j}` for
`n ≤ 2 ^ K`: at each level `t ∈ {1, ..., K}` (`sz = 2 ^ (K - t)`), there are `2 ^ (t - 1)` prefixes
and `2` orientations (`2 ^ t` blocks of size `2 ^ (K - t)`). -/
def dyadicBipBlocks (K : ℕ) : List BipBlock :=
  ((List.range K).map (· + 1)).flatMap fun t ↦
    let sz := 2 ^ (K - t)
    (List.range (2 ^ (t - 1))).flatMap fun pref ↦
      let a := 2 * pref * sz
      let b := (2 * pref + 1) * sz
      [{ t := t, leftStart := a, rightStart := b, sz := sz },
       { t := t, leftStart := b, rightStart := a, sz := sz }]

/-- Self-collisions of `a : Fin n → D` falling inside `blk : BipBlock`. -/
def blockSelfCollisions {n : ℕ} {D : Type*} [DecidableEq D]
    (a : Fin n → D) (blk : BipBlock) : Finset (Fin n × Fin n × D) :=
  (allSelfCollisions a).filter fun tr ↦
    blk.leftStart ≤ tr.1.val ∧ tr.1.val < blk.leftStart + blk.sz ∧
    blk.rightStart ≤ tr.2.1.val ∧ tr.2.1.val < blk.rightStart + blk.sz

theorem mem_blockSelfCollisions_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {a : Fin n → D} {blk : BipBlock} {tr : Fin n × Fin n × D} :
    tr ∈ blockSelfCollisions a blk ↔
      tr ∈ allSelfCollisions a ∧
      blk.leftStart ≤ tr.1.val ∧ tr.1.val < blk.leftStart + blk.sz ∧
      blk.rightStart ≤ tr.2.1.val ∧ tr.2.1.val < blk.rightStart + blk.sz :=
  Finset.mem_filter

/-- Every distinct pair `(i, j)` in `Fin n` (`n ≤ 2 ^ K`) belongs to a **unique** block of
`dyadicBipBlocks K`! -/
theorem dyadicBipBlocks_partition {n K : ℕ} (hN : n ≤ 2 ^ K) :
    (∀ b ∈ dyadicBipBlocks K, 1 ≤ b.t ∧ b.t ≤ K ∧ b.sz = 2 ^ (K - b.t) ∧
      Disjoint (Finset.Ico b.leftStart (b.leftStart + b.sz))
               (Finset.Ico b.rightStart (b.rightStart + b.sz))) ∧
    (dyadicBipBlocks K).length ≤ 2 * 2 ^ K ∧
    (∀ t ∈ Finset.Icc 1 K,
      ((dyadicBipBlocks K).filter fun b ↦ b.t = t).length = 2 ^ t) ∧
    (∀ (i j : Fin n), i ≠ j →
      ∃ b ∈ dyadicBipBlocks K,
        i.val ∈ Finset.Ico b.leftStart (b.leftStart + b.sz) ∧
        j.val ∈ Finset.Ico b.rightStart (b.rightStart + b.sz)) ∧
    (dyadicBipBlocks K).Pairwise fun b₁ b₂ ↦
      ∀ x y : ℕ,
        ¬(x ∈ Finset.Ico b₁.leftStart (b₁.leftStart + b₁.sz) ∧
          y ∈ Finset.Ico b₁.rightStart (b₁.rightStart + b₁.sz) ∧
          x ∈ Finset.Ico b₂.leftStart (b₂.leftStart + b₂.sz) ∧
          y ∈ Finset.Ico b₂.rightStart (b₂.rightStart + b₂.sz)) := by
  have hmem_iff : ∀ b : BipBlock, b ∈ dyadicBipBlocks K ↔
      ∃ t, 1 ≤ t ∧ t ≤ K ∧ ∃ pref < 2 ^ (t - 1),
        let sz := 2 ^ (K - t)
        b = { t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz } ∨
        b = { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz :=
          sz } := by
    intro b
    simp only [dyadicBipBlocks, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t, ⟨r, hr, rfl⟩, pref, hp, hb⟩
      exact ⟨r + 1, by omega, by omega, pref, hp, hb⟩
    · rintro ⟨t, ht1, htK, pref, hp, hb⟩
      exact ⟨t, ⟨t - 1, by omega, by omega⟩, pref, hp, hb⟩
  have hinner_len : ∀ t : ℕ,
      ((List.range (2 ^ (t - 1))).flatMap fun pref ↦
        let sz := 2 ^ (K - t)
        ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
          { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz := sz }] :
          List BipBlock)).length = 2 * 2 ^ (t - 1) := by
    intro t
    generalize 2 ^ (t - 1) = m
    have : ∀ l : List ℕ, (l.flatMap fun pref ↦
        let sz := 2 ^ (K - t)
        ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
          { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz := sz }] :
          List BipBlock)).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
    rw [this, List.length_range]
  -- Key characterization: `(x, y)` lies in block `(t, pref, dir)` iff `x / 2^(K-t) = 2*pref + dir`
  -- and `y / 2^(K-t) = 2*pref + (1 - dir)` (so `t` is uniquely the FIRST level where
  -- `x / 2^(K-t) ≠ y / 2^(K-t)`!).
  have hcoord : ∀ {t pref sz x y : ℕ}, t ≤ K → sz = 2 ^ (K - t) →
      x ∈ Finset.Ico (2 * pref * sz) (2 * pref * sz + sz) →
      y ∈ Finset.Ico ((2 * pref + 1) * sz) ((2 * pref + 1) * sz + sz) →
      x / sz = 2 * pref ∧ y / sz = 2 * pref + 1 ∧
      ∀ s < t, x / 2 ^ (K - s) = y / 2 ^ (K - s) := by
    intro t pref sz x y htK hsz hx hy
    have hpos : 0 < sz := hsz ▸ Nat.two_pow_pos _
    rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
    have hdx : x / sz = 2 * pref := by
      have : x = sz * (2 * pref) + (x - 2 * pref * sz) := by
        rw [mul_comm sz]; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
    have hdy : y / sz = 2 * pref + 1 := by
      have : y = sz * (2 * pref + 1) + (y - (2 * pref + 1) * sz) := by
        rw [mul_comm sz]; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
    refine ⟨hdx, hdy, fun s hs ↦ ?_⟩
    have hsplit : 2 ^ (K - s) = sz * (2 * 2 ^ (t - 1 - s)) := by
      rw [hsz, ← pow_succ', ← pow_add]
      congr 1; omega
    have hx_s : x / 2 ^ (K - s) = pref / 2 ^ (t - 1 - s) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, hdx, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have hy_s : y / 2 ^ (K - s) = pref / 2 ^ (t - 1 - s) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, hdy, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    exact hx_s.trans hy_s.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht1, htK, pref, _, hdir⟩ := (hmem_iff b).mp hb
    have hsz_pos : 0 < 2 ^ (K - t) := Nat.two_pow_pos _
    rcases hdir with rfl | rfl <;>
      refine ⟨ht1, htK, rfl, Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩ <;>
      (simp only [Finset.mem_Ico, add_mul, one_mul] at h1 h2; omega)
  · -- Total length `= ∑_{t=1}^K 2 ^ t ≤ 2 * 2 ^ K`.
    have hsum : ∀ m : ℕ,
        (((List.range m).map (· + 1)).flatMap fun t ↦
          let sz := 2 ^ (K - t)
          (List.range (2 ^ (t - 1))).flatMap fun pref ↦
            ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
              { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz := sz }] :
              List BipBlock)).length ≤ 2 * 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append,
          List.map_singleton, List.flatMap_singleton, hinner_len (m + 1), Nat.add_sub_cancel,
          pow_succ']
        omega
    exact hsum K
  · -- Per-level count `= 2 ^ t` for `1 ≤ t ≤ K`.
    intro t₀ ht₀
    rcases Finset.mem_Icc.mp ht₀ with ⟨ht1, htK⟩
    have hfilt_flat : ∀ (l : List ℕ),
        ((l.flatMap fun t ↦
          let sz := 2 ^ (K - t)
          (List.range (2 ^ (t - 1))).flatMap fun pref ↦
            ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
              { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz := sz }] :
              List BipBlock)).filter fun b ↦ b.t = t₀).length =
          (l.filter (· = t₀)).length * 2 ^ t₀ := by
      intro l; induction l with
      | nil => simp
      | cons t rest ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
        by_cases he : t = t₀
        · subst he
          have hall : ∀ b ∈ ((List.range (2 ^ (t - 1))).flatMap fun pref ↦
              let sz := 2 ^ (K - t)
              ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
                { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz :=
                  sz }] :
                List BipBlock)), decide (b.t = t) = true := by
            intro b hb
            simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with ⟨_, _, rfl | rfl⟩ <;> simp
          rw [List.filter_eq_self.mpr hall, hinner_len t]
          have h2t : 2 * 2 ^ (t - 1) = 2 ^ t := by
            conv_rhs => rw [show t = (t - 1) + 1 by omega]; rw [pow_succ']
          simp only [decide_true, ↓reduceIte, List.length_cons, h2t, add_mul, one_mul, add_comm]
        · have hemp : (((List.range (2 ^ (t - 1))).flatMap fun pref ↦
              let sz := 2 ^ (K - t)
              ([{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
                { t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz :=
                  sz }] :
                List BipBlock)).filter fun b : BipBlock ↦ b.t = t₀) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb ↦ by
              simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with ⟨_, _, rfl | rfl⟩ <;> simp [he]
          simp [he, hemp]
    dsimp only [dyadicBipBlocks]
    rw [hfilt_flat]
    have hcnt1 : (((List.range K).map (· + 1)).filter (· = t₀)).length = 1 := by
      have hnd : ((List.range K).map (· + 1)).Nodup :=
        List.nodup_range.map fun a b h ↦ by omega
      have hmem : t₀ ∈ (List.range K).map (· + 1) :=
        List.mem_map.mpr ⟨t₀ - 1, List.mem_range.mpr (by omega), by omega⟩
      have hsub1 : (((List.range K).map (· + 1)).filter (· = t₀)).Nodup := hnd.filter _
      rcases hfeq : (((List.range K).map (· + 1)).filter (· = t₀)) with _ | ⟨a, _ | ⟨b, _⟩⟩
      · have : t₀ ∈ ([] : List ℕ) := hfeq ▸ List.mem_filter.mpr ⟨hmem, by simp⟩
        cases this
      · rfl
      · rw [hfeq] at hsub1
        have ha : a = t₀ := by
          have : a ∈ ((List.range K).map (· + 1)).filter (· = t₀) := by rw [hfeq]; simp
          simpa using (List.mem_filter.mp this).2
        have hb : b = t₀ := by
          have : b ∈ ((List.range K).map (· + 1)).filter (· = t₀) := by rw [hfeq]; simp
          simpa using (List.mem_filter.mp this).2
        subst ha; subst hb; simp at hsub1
    rw [hcnt1, one_mul]
  · -- Coverage of every `i ≠ j` in `Fin n`!
    intro i j hne
    let diffs : Finset ℕ :=
      (Finset.Icc 1 K).filter fun t ↦ i.val / 2 ^ (K - t) ≠ j.val / 2 ^ (K - t)
    have hne_d : diffs.Nonempty := by
      have hK_pos : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        have hn1 : n ≤ 1 := by rw [hK0] at hN; exact hN
        have hi := i.isLt; have hj := j.isLt
        exact hne (Fin.ext (by omega))
      refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK_pos, le_rfl⟩, ?_⟩⟩
      simp only [Nat.sub_self, pow_zero, Nat.div_one]
      exact fun e ↦ hne (Fin.ext e)
    let t := diffs.min' hne_d
    rcases Finset.mem_filter.mp (Finset.min'_mem diffs hne_d) with ⟨htI, hdiv_ne⟩
    rcases Finset.mem_Icc.mp htI with ⟨ht1, htK⟩
    have hprev_eq : i.val / 2 ^ (K - (t - 1)) = j.val / 2 ^ (K - (t - 1)) := by
      by_cases ht_one : t = 1
      · rw [ht_one, Nat.sub_self, Nat.sub_zero,
          Nat.div_eq_of_lt (i.isLt.trans_le hN), Nat.div_eq_of_lt (j.isLt.trans_le hN)]
      · by_contra hne'
        have hmem : t - 1 ∈ diffs :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne'⟩
        exact absurd (Finset.min'_le diffs (t - 1) hmem) (by omega)
    let sz := 2 ^ (K - t)
    have hpow2 : 2 ^ (K - (t - 1)) = sz * 2 := by
      dsimp [sz]; rw [← pow_succ]; congr 1; omega
    let pref := i.val / (sz * 2)
    have hpref_lt : pref < 2 ^ (t - 1) := by
      refine (Nat.div_lt_iff_lt_mul (by dsimp [sz]; positivity)).mpr ?_
      have heq : 2 ^ (t - 1) * (sz * 2) = 2 ^ K := by
        rw [← hpow2, ← pow_add]; congr 1; omega
      rw [heq]; exact i.isLt.trans_le hN
    have hi_half : (i.val / sz) / 2 = pref := Nat.div_div_eq_div_mul i.val sz 2
    have hj_half : (j.val / sz) / 2 = pref := by
      rw [Nat.div_div_eq_div_mul, ← hpow2, ← hprev_eq, hpow2]
    have hq_i := Nat.div_add_mod (i.val / sz) 2
    have hr_i := Nat.mod_lt (i.val / sz) (by norm_num : 0 < 2)
    have hq_j := Nat.div_add_mod (j.val / sz) 2
    have hr_j := Nat.mod_lt (j.val / sz) (by norm_num : 0 < 2)
    rw [hi_half] at hq_i
    rw [hj_half] at hq_j
    have hdm_i := Nat.div_add_mod i.val sz
    have hmi := Nat.mod_lt i.val (show 0 < sz from Nat.two_pow_pos _)
    have hdm_j := Nat.div_add_mod j.val sz
    have hmj := Nat.mod_lt j.val (show 0 < sz from Nat.two_pow_pos _)
    change i.val / sz ≠ j.val / sz at hdiv_ne
    rcases lt_or_gt_of_ne hdiv_ne with hlt | hlt
    · have hiq : i.val / sz = 2 * pref := by omega
      have hjq : j.val / sz = 2 * pref + 1 := by omega
      refine ⟨{ t := t, leftStart := 2 * pref * sz, rightStart := (2 * pref + 1) * sz, sz := sz },
        (hmem_iff _).mpr ⟨t, ht1, htK, pref, hpref_lt, Or.inl rfl⟩, ?_, ?_⟩
      · dsimp only; rw [Finset.mem_Ico]
        rw [hiq, mul_comm sz] at hdm_i; omega
      · dsimp only; rw [Finset.mem_Ico]
        rw [hjq, mul_comm sz] at hdm_j; omega
    · have hjq : j.val / sz = 2 * pref := by omega
      have hiq : i.val / sz = 2 * pref + 1 := by omega
      refine ⟨{ t := t, leftStart := (2 * pref + 1) * sz, rightStart := 2 * pref * sz, sz := sz },
        (hmem_iff _).mpr ⟨t, ht1, htK, pref, hpref_lt, Or.inr rfl⟩, ?_, ?_⟩
      · dsimp only; rw [Finset.mem_Ico]
        rw [hiq, mul_comm sz] at hdm_i; omega
      · dsimp only; rw [Finset.mem_Ico]
        rw [hjq, mul_comm sz] at hdm_j; omega
  · -- Pairwise disjointness across ALL blocks in `dyadicBipBlocks K`!
    have hnd_all : (dyadicBipBlocks K).Nodup := by
      dsimp only [dyadicBipBlocks]
      have hnd_t : ((List.range K).map (· + 1)).Nodup := List.nodup_range.map fun _ _ h ↦ by omega
      rw [List.nodup_flatMap]
      refine ⟨fun t _ ↦ ?_, hnd_t.pairwise_of_forall_ne fun t₁ _ t₂ _ hne ↦
        List.disjoint_left.mpr fun b h1 h2 ↦ hne ?_⟩
      · rw [List.nodup_flatMap]
        have hpos : 0 < 2 ^ (K - t) := Nat.two_pow_pos _
        refine ⟨fun pref _ ↦ by
            simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true]
            intro h
            have hl := congrArg BipBlock.leftStart h
            dsimp at hl; rw [add_mul, one_mul] at hl; omega,
          List.nodup_range.pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦
            List.disjoint_left.mpr fun b h1 h2 ↦ hne ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
          { have hl := congrArg BipBlock.leftStart he
            dsimp at hl
            have := Nat.eq_of_mul_eq_mul_right hpos hl
            omega }
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with ⟨_, _, rfl | rfl⟩ <;> rcases h2 with ⟨_, _, he | he⟩ <;>
          exact congrArg BipBlock.t he
    refine hnd_all.pairwise_of_forall_ne fun b₁ hb₁ b₂ hb₂ hne x y ⟨hx1, hy1, hx2, hy2⟩ ↦ hne ?_
    obtain ⟨t₁, _, ht₁K, p₁, _, hd₁⟩ := (hmem_iff b₁).mp hb₁
    obtain ⟨t₂, _, ht₂K, p₂, _, hd₂⟩ := (hmem_iff b₂).mp hb₂
    have hinfo : ∀ (b : BipBlock) (t pref : ℕ), t ≤ K →
        (b = { t := t, leftStart := 2 * pref * 2 ^ (K - t),
               rightStart := (2 * pref + 1) * 2 ^ (K - t), sz := 2 ^ (K - t) } ∨
         b = { t := t, leftStart := (2 * pref + 1) * 2 ^ (K - t),
               rightStart := 2 * pref * 2 ^ (K - t), sz := 2 ^ (K - t) }) →
        x ∈ Finset.Ico b.leftStart (b.leftStart + b.sz) →
        y ∈ Finset.Ico b.rightStart (b.rightStart + b.sz) →
        x / 2 ^ (K - t) ≠ y / 2 ^ (K - t) ∧
        (∀ s < t, x / 2 ^ (K - s) = y / 2 ^ (K - s)) ∧
        pref = (x / 2 ^ (K - t)) / 2 ∧
        (b = { t := t, leftStart := 2 * pref * 2 ^ (K - t),
               rightStart := (2 * pref + 1) * 2 ^ (K - t), sz := 2 ^ (K - t) } ↔
          x / 2 ^ (K - t) < y / 2 ^ (K - t)) := by
      intro b t pref htK hd hx hy
      rcases hd with rfl | rfl
      · obtain ⟨ex, ey, es⟩ := hcoord htK rfl hx hy
        refine ⟨by omega, es, by omega, by simp [ex, ey]⟩
      · obtain ⟨ey, ex, es⟩ := hcoord htK rfl hy hx
        refine ⟨fun e ↦ by omega, fun s hs ↦ (es s hs).symm, by omega, ?_⟩
        simp only [BipBlock.mk.injEq, true_and, and_true, ex, ey]
        have hpos : 0 < 2 ^ (K - t) := Nat.two_pow_pos _
        constructor
        · rintro ⟨h1, _⟩; rw [add_mul, one_mul] at h1; omega
        · omega
    obtain ⟨n1, s1, ep1, d1⟩ := hinfo b₁ t₁ p₁ ht₁K hd₁ hx1 hy1
    obtain ⟨n2, s2, ep2, d2⟩ := hinfo b₂ t₂ p₂ ht₂K hd₂ hx2 hy2
    have hteq : t₁ = t₂ := by
      by_contra htn
      rcases lt_or_gt_of_ne htn with hlt | hlt
      · exact n1 (s2 t₁ hlt)
      · exact n2 (s1 t₂ hlt)
    subst hteq
    have hpeq : p₁ = p₂ := ep1.trans ep2.symm
    subst hpeq
    rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2
    · exact h1.trans h2.symm
    · have hlt := d1.mp h1; rw [← d2] at hlt; exact h1.trans hlt.symm
    · have hlt := d2.mp h2; rw [← d1] at hlt; exact hlt.trans h2.symm
    · exact h1.trans h2.symm

end Papers.arxiv_2306_15817
