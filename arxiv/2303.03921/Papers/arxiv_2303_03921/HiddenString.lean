module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03921.AnchoredHiddenString
public import Papers.arxiv_2303_03921.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_03921.RobustPoly

/-!
# Approximate Degree and Quantum Query Lower Bounds for Hidden String (`HS`)

This module formalizes Claim `clm:ahs-hs`, Corollary `cor:hs-lb`, Corollary `cor:hs-ue-lb`, and the
Hidden String theorems from the Introduction of Mark Bun and Nadezhda Voronova, "Approximate degree
lower bounds for oracle identification problems" (arXiv:2303.03921), unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Claim `clm:ahs-hs`** (`anchoredHiddenString_le_two_mul_hiddenString`,
  `anchoredHiddenString_le_two_mul_hiddenString_floor`): full self-contained formalization of the
  Cleve–Iwama–Le Gall–Nishimura (2012) degree-doubling reduction from `AHS` to `HS`.
- **Corollary `cor:hs-lb`** (`hiddenString_partialApproxDegree_lb`) and constant-error corollary
  (`hiddenString_partialApproxDegreeStd_lb`):
  `adeg_{1/2 - γ}(HS_N) + log₂(1 / γ) ≥ c * n / (log₂ n)^2`.
- **Corollary `cor:hs-ue-lb`** (`hiddenString_quantum_query_lb`): every quantum query algorithm
  computing `HS_{2^{n+1}-1}` with error `≤ 1 / 2 - γ` requires
  `T + log₂(1 / γ) ≥ c * n / (log₂ n)^2`.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Claim `clm:ahs-hs`: Cleve–Iwama–Le Gall–Nishimura Reduction from `AHS` to `HS` -/

section CleveReduction

/-- Block length `L(n) = 2 * Nat.clog 2 n + 5` for the self-synchronizing Cleve et al. encoding. -/
private def cleveBlockLen (n : ℕ) : ℕ :=
  2 * Nat.clog 2 n + 5

/-- Core length `P(n) = n * cleveBlockLen n`. -/
private def cleveCoreLen (n : ℕ) : ℕ :=
  n * cleveBlockLen n

/-- Bit at offset `u < L` of block `B(j, b) = 00 · enc(bin_k(j)) · 1 · b · 1` (MSB-first binary,
with `enc(0) = 10` and `enc(1) = 11`). -/
private def cleveBlockBit (k j : ℕ) (b : Bool) (u : ℕ) : Bool :=
  if u < 2 then false
  else if u < 2 * k + 2 then
    if (u - 2) % 2 = 0 then true
    else Nat.testBit j (k - 1 - (u - 2) / 2)
  else if u = 2 * k + 2 then true
  else if u = 2 * k + 3 then b
  else true

/-- Bit `p` of the core encoding `E_core(x) = B(0, x_0) · … · B(n-1, x_{n-1})`. -/
private def cleveCoreBit {n : ℕ} (x : BitString n) (p : ℕ) : Bool :=
  if h : p / cleveBlockLen n < n then
    cleveBlockBit (Nat.clog 2 n) (p / cleveBlockLen n)
      (x ⟨p / cleveBlockLen n, h⟩) (p % cleveBlockLen n)
  else true

/-- Full Cleve et al. encoding `E(x) : BitString n'` for any `n' ≥ 3 * cleveCoreLen n + 12`:
`E_core(x) · 0001 · E_core(0^n) · 0001 · E_core(1^n) · 0001 · 1^*`. -/
private def cleveEncode {n n' : ℕ} (x : BitString n) : BitString n' :=
  fun pos =>
    let p := pos.1
    if p < cleveCoreLen n then cleveCoreBit x p
    else if p < cleveCoreLen n + 3 then false
    else if p = cleveCoreLen n + 3 then true
    else if p < 2 * cleveCoreLen n + 4 then
      cleveCoreBit (fun _ : Fin n => false) (p - (cleveCoreLen n + 4))
    else if p < 2 * cleveCoreLen n + 7 then false
    else if p = 2 * cleveCoreLen n + 7 then true
    else if p < 3 * cleveCoreLen n + 8 then
      cleveCoreBit (fun _ : Fin n => true) (p - (2 * cleveCoreLen n + 8))
    else if p < 3 * cleveCoreLen n + 11 then false
    else true

/-- Two consecutive zeros occur in `cleveCoreBit x` at `(p, p + 1)` (with `p + 1 < P`) iff
`p % L = 0`. -/
private lemma cleveCoreBit_zero_zero_iff {n : ℕ} (x : BitString n) {p : ℕ}
    (hp : p + 1 < cleveCoreLen n) :
    (cleveCoreBit x p = false ∧ cleveCoreBit x (p + 1) = false) ↔ p % cleveBlockLen n = 0 := by
  have hL5 : 5 ≤ cleveBlockLen n := by simp only [cleveBlockLen]; omega
  have hLpos : 0 < cleveBlockLen n := by omega
  have hp_mul : p + 1 < n * cleveBlockLen n := hp
  have hdiv1 : p / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
  have hdiv2 : (p + 1) / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr hp_mul
  have hu : p % cleveBlockLen n < cleveBlockLen n := Nat.mod_lt p hLpos
  simp only [cleveCoreBit, hdiv1, hdiv2, ↓reduceDIte]
  by_cases hu0 : p % cleveBlockLen n = 0
  · have hmod1 : (p + 1) % cleveBlockLen n = 1 := by
      rw [Nat.add_mod, hu0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < cleveBlockLen n),
        Nat.mod_eq_of_lt (by omega : 1 < cleveBlockLen n)]
    simp only [hu0, hmod1, cleveBlockBit, iff_true]
    constructor <;> simp
  · simp only [hu0, iff_false, not_and]
    intro h0 h1
    by_cases huL : p % cleveBlockLen n + 1 < cleveBlockLen n
    · have hmod1 : (p + 1) % cleveBlockLen n = p % cleveBlockLen n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < cleveBlockLen n),
          Nat.mod_eq_of_lt huL]
      rw [hmod1] at h1
      simp only [cleveBlockBit] at h0 h1
      by_cases hu1 : p % cleveBlockLen n = 1
      · rw [hu1] at h1
        have hnot2 : ¬(1 + 1 < 2) := by omega
        simp only [hnot2, ↓reduceIte] at h1
        by_cases h2k : 1 + 1 < 2 * Nat.clog 2 n + 2
        · simp only [h2k, ↓reduceIte] at h1
          exact Bool.false_ne_true h1.symm
        · simp only [show 1 + 1 = 2 * Nat.clog 2 n + 2 by omega, lt_irrefl, ↓reduceIte] at h1
          exact Bool.false_ne_true h1.symm
      · have hge2 : ¬(p % cleveBlockLen n < 2) := by omega
        have hge2' : ¬(p % cleveBlockLen n + 1 < 2) := by omega
        simp only [hge2, hge2', ↓reduceIte] at h0 h1
        by_cases hlt2k : p % cleveBlockLen n < 2 * Nat.clog 2 n + 2
        · simp only [hlt2k, ↓reduceIte] at h0
          by_cases heven : (p % cleveBlockLen n - 2) % 2 = 0
          · simp [heven] at h0
          · have heven1 : (p % cleveBlockLen n + 1 - 2) % 2 = 0 := by omega
            by_cases hlt2k1 : p % cleveBlockLen n + 1 < 2 * Nat.clog 2 n + 2
            · simp only [hlt2k1, heven1, ↓reduceIte] at h1
              exact Bool.false_ne_true h1.symm
            · have heq2k2 : p % cleveBlockLen n + 1 = 2 * Nat.clog 2 n + 2 := by omega
              simp only [heq2k2, lt_irrefl, ↓reduceIte] at h1
              exact Bool.false_ne_true h1.symm
        · by_cases heq2k2 : p % cleveBlockLen n = 2 * Nat.clog 2 n + 2
          · simp only [heq2k2, lt_irrefl, ↓reduceIte] at h0
            exact Bool.false_ne_true h0.symm
          · have hLdef : cleveBlockLen n = 2 * Nat.clog 2 n + 5 := rfl
            have hnot_lt : ¬(p % cleveBlockLen n + 1 < 2 * Nat.clog 2 n + 2) := by omega
            have hne2 : p % cleveBlockLen n + 1 ≠ 2 * Nat.clog 2 n + 2 := by omega
            have hne3 : p % cleveBlockLen n + 1 ≠ 2 * Nat.clog 2 n + 3 := by omega
            simp only [hnot_lt, hne2, hne3, ↓reduceIte] at h1
            exact Bool.false_ne_true h1.symm
    · have hLdef : cleveBlockLen n = 2 * Nat.clog 2 n + 5 := rfl
      have hu_last : p % cleveBlockLen n = 2 * Nat.clog 2 n + 4 := by omega
      simp only [cleveBlockBit, hu_last, show ¬(2 * Nat.clog 2 n + 4 < 2) by omega,
        show ¬(2 * Nat.clog 2 n + 4 < 2 * Nat.clog 2 n + 2) by omega,
        show 2 * Nat.clog 2 n + 4 ≠ 2 * Nat.clog 2 n + 2 by omega,
        show 2 * Nat.clog 2 n + 4 ≠ 2 * Nat.clog 2 n + 3 by omega, ↓reduceIte] at h0
      exact Bool.false_ne_true h0.symm

/-- `000` never occurs inside `cleveCoreBit x`. -/
private lemma cleveCoreBit_no_three_zeros {n : ℕ} (x : BitString n) {p : ℕ}
    (hp : p + 2 < cleveCoreLen n) :
    ¬(cleveCoreBit x p = false ∧ cleveCoreBit x (p + 1) = false ∧
      cleveCoreBit x (p + 2) = false) := by
  rintro ⟨h0, h1, h2⟩
  have hm0 : p % cleveBlockLen n = 0 :=
    (cleveCoreBit_zero_zero_iff x (by omega)).mp ⟨h0, h1⟩
  have hm1 : (p + 1) % cleveBlockLen n = 0 :=
    (cleveCoreBit_zero_zero_iff x (by omega)).mp ⟨h1, h2⟩
  have hL5 : 5 ≤ cleveBlockLen n := by simp only [cleveBlockLen]; omega
  rw [Nat.add_mod, hm0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < cleveBlockLen n),
    Nat.mod_eq_of_lt (by omega : 1 < cleveBlockLen n)] at hm1
  omega

/-- Key uniqueness lemma: if two positions `p₁, p₂` wholly inside `E_core` produce identical
length-`m` windows with `m ≥ L + 1` (even for possibly DIFFERENT `x₁, x₂ : BitString n`!), then
`p₁ = p₂`! -/
private lemma cleveCoreBit_window_unique {n m : ℕ} (hm : cleveBlockLen n + 1 ≤ m)
    {x₁ x₂ : BitString n} {p₁ p₂ : ℕ}
    (hp₁ : p₁ + m ≤ cleveCoreLen n) (hp₂ : p₂ + m ≤ cleveCoreLen n)
    (heq : ∀ d : ℕ, d < m → cleveCoreBit x₁ (p₁ + d) = cleveCoreBit x₂ (p₂ + d)) :
    p₁ = p₂ := by
  set k := Nat.clog 2 n
  set L := cleveBlockLen n
  have hL_def : L = 2 * k + 5 := rfl
  have hLpos : 0 < L := by omega
  have hmod_eq : p₁ % L = p₂ % L := by
    by_cases h0 : p₁ % L = 0
    · have hz1 : cleveCoreBit x₁ (p₁ + 0) = false ∧ cleveCoreBit x₁ (p₁ + 1) = false :=
        (cleveCoreBit_zero_zero_iff x₁ (by omega)).mpr h0
      have hz2 : cleveCoreBit x₂ (p₂ + 0) = false ∧ cleveCoreBit x₂ (p₂ + 1) = false := by
        rw [← heq 0 (by omega), ← heq 1 (by omega)]; exact hz1
      exact h0.trans ((cleveCoreBit_zero_zero_iff x₂ (by omega)).mp hz2).symm
    · set δ := L - p₁ % L
      have hp1lt : p₁ % L < L := Nat.mod_lt p₁ hLpos
      have hδpos : 0 < δ := by omega
      have hδlt : δ < L := by
        have : 0 < p₁ % L := Nat.pos_of_ne_zero h0
        omega
      have hδ1 : δ + 1 < m := by omega
      have hm1 : (p₁ + δ) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hδlt,
          show p₁ % L + δ = L by omega, Nat.mod_self]
      have hz1 : cleveCoreBit x₁ (p₁ + δ) = false ∧ cleveCoreBit x₁ (p₁ + δ + 1) = false :=
        (cleveCoreBit_zero_zero_iff x₁ (by omega)).mpr hm1
      have hz2 : cleveCoreBit x₂ (p₂ + δ) = false ∧ cleveCoreBit x₂ (p₂ + δ + 1) = false := by
        rw [← heq δ (by omega), show p₂ + δ + 1 = p₂ + (δ + 1) by omega,
          ← heq (δ + 1) hδ1, show p₁ + (δ + 1) = p₁ + δ + 1 by omega]
        exact hz1
      have hm2 : (p₂ + δ) % L = 0 := (cleveCoreBit_zero_zero_iff x₂ (by omega)).mp hz2
      have hp2lt : p₂ % L < L := Nat.mod_lt p₂ hLpos
      rw [Nat.add_mod, Nat.mod_eq_of_lt hδlt] at hm2
      by_cases hsum : p₂ % L + δ < L
      · rw [Nat.mod_eq_of_lt hsum] at hm2; omega
      · have hsub : (p₂ % L + δ) % L = p₂ % L + δ - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hm2; omega
  set u := p₁ % L
  have hu : u < L := Nat.mod_lt p₁ hLpos
  set j₁ := p₁ / L
  set j₂ := p₂ / L
  have hp1_eq : p₁ = j₁ * L + u := by
    have := (Nat.div_add_mod p₁ L).symm; rwa [mul_comm L] at this
  have hp2_eq : p₂ = j₂ * L + u := by
    have := (Nat.div_add_mod p₂ L).symm; rwa [mul_comm L, ← hmod_eq] at this
  suffices hj : j₁ = j₂ by rw [hp1_eq, hp2_eq, hj]
  have hPL : cleveCoreLen n = n * L := rfl
  have hm_pos : 0 < m := by
    have : L + 1 ≤ m := hm; omega
  have hj1_lt : j₁ < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hPL]; omega)
  have hj2_lt : j₂ < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hPL]; omega)
  have hj1_2k : j₁ < 2 ^ k := lt_of_lt_of_le hj1_lt (Nat.le_pow_clog (by decide) n)
  have hj2_2k : j₂ < 2 ^ k := lt_of_lt_of_le hj2_lt (Nat.le_pow_clog (by decide) n)
  -- Helper: reading bit `r < k` of block `j` at position `j * L + (2 * r + 3)`
  have hbit_read {x : BitString n} {j r : ℕ} (hj : j < n) (hr : r < k) :
      cleveCoreBit x (j * L + (2 * r + 3)) = Nat.testBit j (k - 1 - r) := by
    have hdiv : (j * L + (2 * r + 3)) / cleveBlockLen n = j := by
      change (j * L + (2 * r + 3)) / L = j
      rw [mul_comm j L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (j * L + (2 * r + 3)) % cleveBlockLen n = 2 * r + 3 := by
      change (j * L + (2 * r + 3)) % L = 2 * r + 3
      rw [mul_comm j L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [cleveCoreBit, hdiv, hj, ↓reduceDIte, hmod, cleveBlockBit]
    have h1 : ¬(2 * r + 3 < 2) := by omega
    have h2 : 2 * r + 3 < 2 * Nat.clog 2 n + 2 := by omega
    have h3 : (2 * r + 3 - 2) % 2 ≠ 0 := by omega
    have h4 : (2 * r + 3 - 2) / 2 = r := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    rfl
  by_cases hu2 : u ≤ 3
  · -- All `k` bits of `j₁` and `j₂` lie inside `[u, L)`!
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < k
    · set r := k - 1 - i
      have hr : r < k := by omega
      have hd : 2 * r + 3 - u < m := by omega
      have hpos1 : p₁ + (2 * r + 3 - u) = j₁ * L + (2 * r + 3) := by omega
      have hpos2 : p₂ + (2 * r + 3 - u) = j₂ * L + (2 * r + 3) := by omega
      have h := heq (2 * r + 3 - u) hd
      rw [hpos1, hpos2, hbit_read hj1_lt hr, hbit_read hj2_lt hr,
        show k - 1 - r = i by omega] at h
      exact h
    · rw [Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hj1_2k (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hj2_2k (Nat.pow_le_pow_right (by decide) (by omega)))]
  · -- Here `u ≥ 4`, so `p₁ + m ≤ n * L` forces `j₁ + 1 < n` and `j₂ + 1 < n`!
    have hj1_succ : j₁ + 1 < n := by
      have : (j₁ + 1) * L < n * L := by
        simp only [cleveCoreLen] at hp₁; nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have hj2_succ : j₂ + 1 < n := by
      have : (j₂ + 1) * L < n * L := by
        simp only [cleveCoreLen] at hp₂; nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    -- Define the split bit index `t ≤ k` such that:
    -- • for all `i < t` (`r = k - 1 - i`), `2 * r + 3 ≥ u` (so bit `i` of `j` is in `[p, p + m)`),
    -- • for all `i ≥ t` (`r = k - 1 - i < k - t`), `L + 2 * r + 3 ≤ u + L < u + m` (so bit `i` of
    -- `j + 1` is in `[p, p + m)`).
    let rSplit := min k ((u - 2) / 2)
    let t := k - rSplit
    have hlow : j₁ % 2 ^ t = j₂ % 2 ^ t := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < t
      · simp only [hi, decide_true, Bool.true_and]
        set r := k - 1 - i
        have hr : r < k := by omega
        have hge_u : u ≤ 2 * r + 3 := by omega
        have hd : 2 * r + 3 - u < m := by omega
        have hpos1 : p₁ + (2 * r + 3 - u) = j₁ * L + (2 * r + 3) := by omega
        have hpos2 : p₂ + (2 * r + 3 - u) = j₂ * L + (2 * r + 3) := by omega
        have h := heq (2 * r + 3 - u) hd
        rw [hpos1, hpos2, hbit_read hj1_lt hr, hbit_read hj2_lt hr,
          show k - 1 - r = i by omega] at h
        exact h
      · simp [hi]
    have hhigh : (j₁ + 1) / 2 ^ t = (j₂ + 1) / 2 ^ t := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : t + i < k
      · set r := k - 1 - (t + i)
        have hr : r < k := by omega
        have hle_u : 2 * r + 3 ≤ u := by omega
        have hd : L + (2 * r + 3) - u < m := by omega
        have hpos1 : p₁ + (L + (2 * r + 3) - u) = (j₁ + 1) * L + (2 * r + 3) := by
          rw [add_mul, one_mul]; omega
        have hpos2 : p₂ + (L + (2 * r + 3) - u) = (j₂ + 1) * L + (2 * r + 3) := by
          rw [add_mul, one_mul]; omega
        have h := heq (L + (2 * r + 3) - u) hd
        rw [hpos1, hpos2, hbit_read hj1_succ hr, hbit_read hj2_succ hr,
          show k - 1 - r = i + t by omega] at h
        exact h
      · have hj1_s2k : j₁ + 1 < 2 ^ (i + t) :=
          lt_of_lt_of_le (lt_of_lt_of_le hj1_succ (Nat.le_pow_clog (by decide) n))
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hj2_s2k : j₂ + 1 < 2 ^ (i + t) :=
          lt_of_lt_of_le (lt_of_lt_of_le hj2_succ (Nat.le_pow_clog (by decide) n))
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_eq_false_of_lt hj1_s2k, Nat.testBit_eq_false_of_lt hj2_s2k]
    -- 3-line carry uniqueness!
    have hmod_succ : (j₁ + 1) % 2 ^ t = (j₂ + 1) % 2 ^ t := by
      rw [Nat.add_mod, hlow, ← Nat.add_mod]
    have h1 := Nat.div_add_mod (j₁ + 1) (2 ^ t)
    have h2 := Nat.div_add_mod (j₂ + 1) (2 ^ t)
    rw [hhigh, hmod_succ] at h1
    omega

/-- Any substring of length `≤ L` inside `E_core(x)` already occurs in `E_core(0^n)` or
`E_core(1^n)`, hence inside the fixed suffix `[P, n')` of `E(x)`! -/
private lemma cleveCore_short_in_suffix {n n' m : ℕ} (hn' : 3 * cleveCoreLen n + 12 ≤ n')
    (hm : m ≤ cleveBlockLen n) (x : BitString n) {p : ℕ} (hp : p + m ≤ cleveCoreLen n) :
    ∃ (p' : ℕ) (_ : cleveCoreLen n ≤ p') (hp'n' : p' + m ≤ n'),
      ∀ d : ℕ, (hd : d < m) →
        cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p' + d, by omega⟩ =
          cleveCoreBit x (p + d) := by
  have hLpos : 0 < cleveBlockLen n := by simp only [cleveBlockLen]; omega
  have hPL : cleveCoreLen n = n * cleveBlockLen n := rfl
  -- At most one data bit `j * L + (2 * k + 3)` falls in `[p, p + m)`!
  by_cases hex : ∃ j : Fin n,
      p ≤ j.1 * cleveBlockLen n + (2 * Nat.clog 2 n + 3) ∧
      j.1 * cleveBlockLen n + (2 * Nat.clog 2 n + 3) < p + m
  · obtain ⟨j₀, hj0_lo, hj0_hi⟩ := hex
    have huniq : ∀ j : Fin n,
        p ≤ j.1 * cleveBlockLen n + (2 * Nat.clog 2 n + 3) →
        j.1 * cleveBlockLen n + (2 * Nat.clog 2 n + 3) < p + m → j = j₀ := by
      intro j hlo hhi
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j.1 + 1) * cleveBlockLen n ≤ j₀.1 * cleveBlockLen n :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (j₀.1 + 1) * cleveBlockLen n ≤ j.1 * cleveBlockLen n :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    cases hxj : x j₀
    · -- Matches `E_core(0^n)` at `p' = P + 4 + p`!
      refine ⟨cleveCoreLen n + 4 + p, by omega, by omega, fun d hd => ?_⟩
      simp only [cleveEncode, show ¬(cleveCoreLen n + 4 + p + d < cleveCoreLen n) by omega,
        show ¬(cleveCoreLen n + 4 + p + d < cleveCoreLen n + 3) by omega,
        show cleveCoreLen n + 4 + p + d ≠ cleveCoreLen n + 3 by omega,
        show cleveCoreLen n + 4 + p + d < 2 * cleveCoreLen n + 4 by omega, ↓reduceIte,
        show cleveCoreLen n + 4 + p + d - (cleveCoreLen n + 4) = p + d by omega]
      have hdiv : (p + d) / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
      simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit]
      split_ifs with h1 h2 h3 h4 h5
      · rfl
      · rfl
      · rfl
      · rfl
      · have hj_eq : (⟨(p + d) / cleveBlockLen n, hdiv⟩ : Fin n) = j₀ := by
          refine huniq ⟨(p + d) / cleveBlockLen n, hdiv⟩ ?_ ?_
          · have hdm := Nat.div_add_mod (p + d) (cleveBlockLen n)
            rw [mul_comm] at hdm; dsimp only; omega
          · have hdm := Nat.div_add_mod (p + d) (cleveBlockLen n)
            rw [mul_comm] at hdm; dsimp only; omega
        rw [hj_eq, hxj]
      · rfl
    · -- Matches `E_core(1^n)` at `p' = 2 * P + 8 + p`!
      refine ⟨2 * cleveCoreLen n + 8 + p, by omega, by omega, fun d hd => ?_⟩
      simp only [cleveEncode, show ¬(2 * cleveCoreLen n + 8 + p + d < cleveCoreLen n) by omega,
        show ¬(2 * cleveCoreLen n + 8 + p + d < cleveCoreLen n + 3) by omega,
        show 2 * cleveCoreLen n + 8 + p + d ≠ cleveCoreLen n + 3 by omega,
        show ¬(2 * cleveCoreLen n + 8 + p + d < 2 * cleveCoreLen n + 4) by omega,
        show ¬(2 * cleveCoreLen n + 8 + p + d < 2 * cleveCoreLen n + 7) by omega,
        show 2 * cleveCoreLen n + 8 + p + d ≠ 2 * cleveCoreLen n + 7 by omega,
        show 2 * cleveCoreLen n + 8 + p + d < 3 * cleveCoreLen n + 8 by omega, ↓reduceIte,
        show 2 * cleveCoreLen n + 8 + p + d - (2 * cleveCoreLen n + 8) = p + d by omega]
      have hdiv : (p + d) / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
      simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit]
      split_ifs with h1 h2 h3 h4 h5
      · rfl
      · rfl
      · rfl
      · rfl
      · have hj_eq : (⟨(p + d) / cleveBlockLen n, hdiv⟩ : Fin n) = j₀ := by
          refine huniq ⟨(p + d) / cleveBlockLen n, hdiv⟩ ?_ ?_
          · have hdm := Nat.div_add_mod (p + d) (cleveBlockLen n)
            rw [mul_comm] at hdm; dsimp only; omega
          · have hdm := Nat.div_add_mod (p + d) (cleveBlockLen n)
            rw [mul_comm] at hdm; dsimp only; omega
        rw [hj_eq, hxj]
      · rfl
  · -- No data bit in `[p, p + m)`: agrees with `E_core(0^n)` at `p' = P + 4 + p`!
    push Not at hex
    refine ⟨cleveCoreLen n + 4 + p, by omega, by omega, fun d hd => ?_⟩
    simp only [cleveEncode, show ¬(cleveCoreLen n + 4 + p + d < cleveCoreLen n) by omega,
      show ¬(cleveCoreLen n + 4 + p + d < cleveCoreLen n + 3) by omega,
      show cleveCoreLen n + 4 + p + d ≠ cleveCoreLen n + 3 by omega,
      show cleveCoreLen n + 4 + p + d < 2 * cleveCoreLen n + 4 by omega, ↓reduceIte,
      show cleveCoreLen n + 4 + p + d - (cleveCoreLen n + 4) = p + d by omega]
    have hdiv : (p + d) / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
    simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit]
    split_ifs with h1 h2 h3 h4 h5
    · rfl
    · rfl
    · rfl
    · rfl
    · exfalso
      have hdm := Nat.div_add_mod (p + d) (cleveBlockLen n)
      rw [mul_comm] at hdm
      have hle := hex ⟨(p + d) / cleveBlockLen n, hdiv⟩ (by dsimp only; omega)
      dsimp only at hle; omega
    · rfl

/-- Matching `cleveEncode x` at a fixed starting position `p` against a fixed query `s` is either
constant (`false` or `true`) or equals a single anchored substring query `isAnchoredSubstring q x`!
-/
private lemma cleveEncode_match_at_eq_anchored {n n' : ℕ} (s : SubstrQuery n') (p : ℕ)
    (hp : p + s.1.1 ≤ n') :
    ∃ (evalBit : BitString (2 ^ (n + 2) - n - 4) → Bool),
      (fun y => bitVal ℝ (evalBit y)) ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 1 ∧
      ∀ x : BitString n,
        decide (∀ d : Fin s.1.1, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d) =
          evalBit (ahsVector x) := by
  classical
  set L := cleveBlockLen n
  set P := cleveCoreLen n
  set k := Nat.clog 2 n
  have hLpos : 0 < L := by simp only [L, cleveBlockLen]; omega
  -- A coordinate `p + d` depends on `x` iff `p + d < P` and `(p + d) % L = 2 * k + 3`!
  let isDataPos (d : Fin s.1.1) : Prop := p + d.1 < P ∧ (p + d.1) % L = 2 * k + 3
  -- Check whether all non-data positions match `cleveEncode (fun _ => false)`.
  by_cases hfixed : ∀ d : Fin s.1.1, ¬isDataPos d →
      cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d.1, by omega⟩ = s.2 d
  · -- Collect the set of data indices `j : Fin n` touched by `[p, p + s.1.1)`.
    let touched : Finset (Fin n) := univ.filter fun j : Fin n =>
      p ≤ j.1 * L + (2 * k + 3) ∧ j.1 * L + (2 * k + 3) < p + s.1.1
    by_cases hne : touched.Nonempty
    · -- `touched` is a contiguous interval `[jMin, jMax]` in `Fin n`!
      let jMin : Fin n := touched.min' hne
      let jMax : Fin n := touched.max' hne
      have hjMin_le : jMin.1 ≤ jMax.1 := touched.min'_le jMax (touched.max'_mem hne)
      let len : ℕ := jMax.1 - jMin.1 + 1
      have hlen_le : len < n - jMin.1 + 1 := by have := jMax.2; omega
      have hmem_range : ∀ r : Fin len, p ≤ (jMin.1 + r.1) * L + (2 * k + 3) ∧
          (jMin.1 + r.1) * L + (2 * k + 3) < p + s.1.1 := by
        intro r
        have hlo : p ≤ jMin.1 * L + (2 * k + 3) := (mem_filter.mp (touched.min'_mem hne)).2.1
        have hhi : jMax.1 * L + (2 * k + 3) < p + s.1.1 :=
          (mem_filter.mp (touched.max'_mem hne)).2.2
        have hr_le : jMin.1 + r.1 ≤ jMax.1 := by have := r.2; omega
        have h1 : jMin.1 * L ≤ (jMin.1 + r.1) * L := Nat.mul_le_mul_right L (Nat.le_add_right _ _)
        have h2 : (jMin.1 + r.1) * L ≤ jMax.1 * L := Nat.mul_le_mul_right L hr_le
        constructor <;> omega
      let targetStr : BitString len := fun r =>
        s.2 ⟨(jMin.1 + r.1) * L + (2 * k + 3) - p, by have := hmem_range r; omega⟩
      let q : AnchoredQuery n := ⟨jMin, ⟨len, hlen_le⟩, targetStr⟩
      refine ⟨fun y => y (equivAnchoredFin n q), ?_, ?_⟩
      · exact bitVal_mem_lowDegree (R := ℝ) (equivAnchoredFin n q)
      · intro x
        dsimp only
        rw [ahsVector_equivAnchoredFin, isAnchoredSubstring_eq_decide]
        simp only [decide_eq_decide]
        constructor
        · intro hall r
          have hr := hmem_range r
          let d : Fin s.1.1 := ⟨(jMin.1 + r.1) * L + (2 * k + 3) - p, by omega⟩
          have hd := hall d
          have hpos : p + d.1 = (jMin.1 + r.1) * L + (2 * k + 3) := by dsimp [d]; omega
          have hltP : (jMin.1 + r.1) * L + (2 * k + 3) < cleveCoreLen n := by
            have hjlt : jMin.1 + r.1 < n := by have := jMax.2; omega
            have hLdef : L = 2 * k + 5 := rfl
            simp only [cleveCoreLen]
            have : (jMin.1 + r.1 + 1) * L ≤ n * L := Nat.mul_le_mul_right L hjlt
            nlinarith
          have hdiv : ((jMin.1 + r.1) * L + (2 * k + 3)) / cleveBlockLen n = jMin.1 + r.1 := by
            change ((jMin.1 + r.1) * L + (2 * k + 3)) / L = jMin.1 + r.1
            rw [mul_comm _ L, Nat.mul_add_div hLpos,
              Nat.div_eq_of_lt (by simp only [L, cleveBlockLen]; omega), add_zero]
          have hmod : ((jMin.1 + r.1) * L + (2 * k + 3)) % cleveBlockLen n =
              2 * Nat.clog 2 n + 3 := by
            change ((jMin.1 + r.1) * L + (2 * k + 3)) % L = 2 * k + 3
            rw [mul_comm _ L, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by simp only [L, cleveBlockLen]; omega)]
          have heval_x : cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ =
              x ⟨jMin.1 + r.1, by have := jMax.2; omega⟩ := by
            simp only [cleveEncode, hpos, hltP, ↓reduceIte, cleveCoreBit, hdiv,
              show jMin.1 + r.1 < n by have := jMax.2; omega, ↓reduceDIte, hmod, cleveBlockBit,
              show ¬(2 * Nat.clog 2 n + 3 < 2) by omega,
              show ¬(2 * Nat.clog 2 n + 3 < 2 * Nat.clog 2 n + 2) by omega,
              show 2 * Nat.clog 2 n + 3 ≠ 2 * Nat.clog 2 n + 2 by omega, ↓reduceIte]
          rw [heval_x] at hd
          exact hd
        · intro hanch d
          by_cases hdp : isDataPos d
          · have hdiv_lt : (p + d.1) / cleveBlockLen n < n :=
              (Nat.div_lt_iff_lt_mul hLpos).mpr hdp.1
            let j : Fin n := ⟨(p + d.1) / L, hdiv_lt⟩
            have hpos_eq : j.1 * L + (2 * k + 3) = p + d.1 := by
              have hdm := Nat.div_add_mod (p + d.1) L
              rw [mul_comm] at hdm
              dsimp only [j]; rw [hdp.2] at hdm; omega
            have hj_mem : j ∈ touched := mem_filter.mpr ⟨mem_univ j, by omega, by omega⟩
            have hj_ge : jMin.1 ≤ j.1 := touched.min'_le j hj_mem
            have hj_le : j.1 ≤ jMax.1 := touched.le_max' j hj_mem
            let r : Fin len := ⟨j.1 - jMin.1, by omega⟩
            have hr_eq := hanch r
            have hj_fin : (⟨jMin.1 + r.1, by omega⟩ : Fin n) = j := by ext; dsimp [r]; omega
            have hd_fin : (⟨(jMin.1 + r.1) * L + (2 * k + 3) - p, by
                have := hmem_range r; omega⟩ : Fin s.1.1) = d := by
              ext; dsimp [r]; rw [show jMin.1 + (j.1 - jMin.1) = j.1 by omega, hpos_eq]; omega
            have heval_x : cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = x j := by
              have hltP : p + d.1 < cleveCoreLen n := hdp.1
              have hmodP : (p + d.1) % cleveBlockLen n = 2 * Nat.clog 2 n + 3 := hdp.2
              simp only [cleveEncode, hltP, ↓reduceIte, cleveCoreBit, hdiv_lt, ↓reduceDIte,
                hmodP, cleveBlockBit, show ¬(2 * Nat.clog 2 n + 3 < 2) by omega,
                show ¬(2 * Nat.clog 2 n + 3 < 2 * Nat.clog 2 n + 2) by omega,
                show 2 * Nat.clog 2 n + 3 ≠ 2 * Nat.clog 2 n + 2 by omega]
              rfl
            rw [heval_x, ← hj_fin, hr_eq]
            exact congrArg s.2 hd_fin
          · have hsame : cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ =
                cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d.1, by omega⟩ := by
              simp only [cleveEncode]
              split_ifs with hltP
              · have hdiv : (p + d.1) / cleveBlockLen n < n :=
                  (Nat.div_lt_iff_lt_mul hLpos).mpr hltP
                have hne_mod : (p + d.1) % cleveBlockLen n ≠ 2 * Nat.clog 2 n + 3 :=
                  fun hm => hdp ⟨hltP, hm⟩
                simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit, hne_mod, ↓reduceIte]
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
            rw [hsame]
            exact hfixed d hdp
    · -- No data positions touched, and all fixed positions match -> constant `true`!
      refine ⟨fun _ => true, by simpa using const_mem_lowDegree (R := ℝ) (ι := Fin _) 1 (1 : ℝ),
        fun x => ?_⟩
      simp only [decide_eq_true_eq]
      intro d
      have hndp : ¬isDataPos d := by
        rintro ⟨hltP, hmod⟩
        have hdiv : (p + d.1) / L < n := (Nat.div_lt_iff_lt_mul hLpos).mpr hltP
        have hdm := Nat.div_add_mod (p + d.1) L
        rw [mul_comm] at hdm
        have hmem : (⟨(p + d.1) / L, hdiv⟩ : Fin n) ∈ touched :=
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
        exact hne ⟨_, hmem⟩
      have hsame : cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ =
          cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d.1, by omega⟩ := by
        simp only [cleveEncode]
        split_ifs with hltP
        · have hdiv : (p + d.1) / cleveBlockLen n < n :=
            (Nat.div_lt_iff_lt_mul hLpos).mpr hltP
          have hne_mod : (p + d.1) % cleveBlockLen n ≠ 2 * Nat.clog 2 n + 3 :=
            fun hm => hndp ⟨hltP, hm⟩
          simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit, hne_mod, ↓reduceIte]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      rw [hsame]
      exact hfixed d hndp
  · -- Some fixed position disagrees -> constant `false`!
    push Not at hfixed
    obtain ⟨d₀, hndp, hdiff⟩ := hfixed
    refine ⟨fun _ => false, by simpa using const_mem_lowDegree (R := ℝ) (ι := Fin _) 1 (0 : ℝ),
      fun x => ?_⟩
    simp only [decide_eq_false_iff_not]
    intro hall
    have hsame : cleveEncode (n' := n') x ⟨p + d₀.1, by omega⟩ =
        cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d₀.1, by omega⟩ := by
      simp only [cleveEncode]
      split_ifs with hltP
      · have hdiv : (p + d₀.1) / cleveBlockLen n < n :=
          (Nat.div_lt_iff_lt_mul hLpos).mpr hltP
        have hne_mod : (p + d₀.1) % cleveBlockLen n ≠ 2 * Nat.clog 2 n + 3 :=
          fun hm => hndp ⟨hltP, hm⟩
        simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit, hne_mod, ↓reduceIte]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact hdiff (hsame.symm.trans (hall d₀))

/-- For every query `s : SubstrQuery n'` (when `n' ≥ 3 * cleveCoreLen n + 12`), the substring
indicator `isSubstring s (cleveEncode x)` is the disjunction of at most TWO degree-`≤ 1`
Boolean functions of `ahsVector x`, hence a Boolean-valued function in `lowDegree ℝ _ 2`! -/
private lemma isSubstring_cleveEncode_mem_lowDegree_two {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 3 * cleveCoreLen n + 12 ≤ n') (s : SubstrQuery n') :
    ∃ (g : BitString (2 ^ (n + 2) - n - 4) → Bool),
      (fun y => bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 2 ∧
      ∀ x : BitString n, isSubstring s (cleveEncode (n' := n') x) = g (ahsVector x) := by
  classical
  set P := cleveCoreLen n
  set L := cleveBlockLen n
  set m := s.1.1
  have hLpos : 0 < L := by simp only [L, cleveBlockLen]; omega
  have hP_pos : 0 < P := Nat.mul_pos hn hLpos
  -- Case A: `s` already occurs in the fixed suffix `[P, n')`!
  by_cases hsuf : ∃ (p : ℕ) (_ : P ≤ p) (hpn' : p + m ≤ n'),
      ∀ d : Fin m, cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d.1, by omega⟩ = s.2 d
  · obtain ⟨p, hpP, hpn', hmatch⟩ := hsuf
    refine ⟨fun _ => true, by simpa using const_mem_lowDegree (R := ℝ) (ι := Fin _) 2 (1 : ℝ),
      fun x => ?_⟩
    rw [isSubstring_eq_true_iff]
    refine ⟨⟨p, by omega⟩, fun d => ?_⟩
    have hsame : cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ =
        cleveEncode (n' := n') (fun _ : Fin n => false) ⟨p + d.1, by omega⟩ := by
      have hnotlt : ¬(p + d.1 < cleveCoreLen n) := by omega
      simp only [cleveEncode, hnotlt, ↓reduceIte]
    rw [hsame]; exact hmatch d
  · -- Case B (`¬hsuf`):
    -- 1. At most one wholly-inside match position `p₁` (`p₁ + m ≤ P`):
    have hB1_uniq : ∀ (p₁ p₂ : ℕ) (x₁ x₂ : BitString n)
        (hp1 : p₁ + m ≤ P) (hp2 : p₂ + m ≤ P),
        (∀ d : Fin m, cleveEncode (n' := n') x₁ ⟨p₁ + d.1, by omega⟩ = s.2 d) →
        (∀ d : Fin m, cleveEncode (n' := n') x₂ ⟨p₂ + d.1, by omega⟩ = s.2 d) →
        p₁ = p₂ := by
      intro p₁ p₂ x₁ x₂ hp1 hp2 hm1 hm2
      have hm_ge : L + 1 ≤ m := by
        by_contra hlt
        obtain ⟨p', hp'P, hp'n', hshort⟩ := cleveCore_short_in_suffix hn' (by omega : m ≤ L) x₁ hp1
        apply hsuf
        refine ⟨p', hp'P, hp'n', fun d => ?_⟩
        rw [hshort d.1 d.2]
        have := hm1 d
        have hlt1 : p₁ + d.1 < cleveCoreLen n := by omega
        simpa only [cleveEncode, hlt1, ↓reduceIte] using this
      refine cleveCoreBit_window_unique hm_ge (x₁ := x₁) (x₂ := x₂) hp1 hp2 fun d hd => ?_
      have h1 := hm1 ⟨d, hd⟩
      have h2 := hm2 ⟨d, hd⟩
      have hlt1 : p₁ + d < cleveCoreLen n := by omega
      have hlt2 : p₂ + d < cleveCoreLen n := by omega
      simp only [cleveEncode, hlt1, hlt2, ↓reduceIte] at h1 h2
      exact h1.trans h2.symm
    -- 2. At most one boundary-straddling match position `p₂` (`p₂ < P < p₂ + m`):
    have hB2_uniq : ∀ (p₁ p₂ : ℕ) (x₁ x₂ : BitString n)
        (hp1_lt : p₁ < P) (hp1_gt : P < p₁ + m) (hp1_le : p₁ + m ≤ n')
        (hp2_lt : p₂ < P) (hp2_gt : P < p₂ + m) (hp2_le : p₂ + m ≤ n'),
        (∀ d : Fin m, cleveEncode (n' := n') x₁ ⟨p₁ + d.1, by omega⟩ = s.2 d) →
        (∀ d : Fin m, cleveEncode (n' := n') x₂ ⟨p₂ + d.1, by omega⟩ = s.2 d) →
        p₁ = p₂ := by
      intro p₁ p₂ x₁ x₂ hp1_lt hp1_gt hp1_le hp2_lt hp2_gt hp2_le hm1 hm2
      by_contra hne
      wlog hlt_p : p₁ < p₂ generalizing p₁ p₂ x₁ x₂
      · exact this p₂ p₁ x₂ x₁ hp2_lt hp2_gt hp2_le hp1_lt hp1_gt hp1_le hm2 hm1 (Ne.symm hne)
          (by omega)
      -- Helper: if `p < P` and `p + m ≥ P + 3`, then `P - p` is the unique minimal `000` in `s`
      -- before `P - p + 1`!
      have hno000 (p : ℕ) (x : BitString n) (hp_le : p + m ≤ n')
          (hm : ∀ d : Fin m, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d)
          {r : ℕ} (hr : p + r + 2 < P) (hrm : r + 2 < m) :
          ¬(s.2 ⟨r, by omega⟩ = false ∧ s.2 ⟨r + 1, by omega⟩ = false ∧
            s.2 ⟨r + 2, by omega⟩ = false) := by
        rw [← hm ⟨r, by omega⟩, ← hm ⟨r + 1, by omega⟩, ← hm ⟨r + 2, by omega⟩]
        simp only [cleveEncode, show p + r < cleveCoreLen n by omega,
          show p + (r + 1) < cleveCoreLen n by omega,
          show p + (r + 2) < cleveCoreLen n by omega, ↓reduceIte]
        simpa only [Nat.add_assoc] using cleveCoreBit_no_three_zeros x hr
      have hP_minus1 (x : BitString n) : cleveEncode (n' := n') x ⟨P - 1, by omega⟩ = true := by
        have hlt : P - 1 < cleveCoreLen n := by omega
        have hP_split : P - 1 = (n - 1) * L + (L - 1) := by
          have h1 : P = (n - 1) * L + L := by
            change n * L = (n - 1) * L + L
            rw [← add_one_mul, Nat.sub_add_cancel hn]
          omega
        have hdiv : (P - 1) / cleveBlockLen n = n - 1 := by
          change (P - 1) / L = n - 1
          rw [hP_split, mul_comm (n - 1) L, Nat.mul_add_div hLpos,
            Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (P - 1) % cleveBlockLen n = 2 * Nat.clog 2 n + 4 := by
          change (P - 1) % L = 2 * Nat.clog 2 n + 4
          rw [hP_split, mul_comm (n - 1) L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [L, cleveBlockLen]; omega
        simp only [cleveEncode, hlt, ↓reduceIte, cleveCoreBit, hdiv, show n - 1 < n by omega,
          ↓reduceDIte, hmod, cleveBlockBit, show ¬(2 * Nat.clog 2 n + 4 < 2) by omega,
          show ¬(2 * Nat.clog 2 n + 4 < 2 * Nat.clog 2 n + 2) by omega,
          show 2 * Nat.clog 2 n + 4 ≠ 2 * Nat.clog 2 n + 2 by omega,
          show 2 * Nat.clog 2 n + 4 ≠ 2 * Nat.clog 2 n + 3 by omega, ↓reduceIte]
      -- Now `p₁ < p₂ < P < p₁ + m < p₂ + m`.
      by_cases h3 : P + 3 ≤ p₂ + m
      · -- `s` has `000` at relative offset `r₂ = P - p₂` (which has `r₂ + 2 < m`)!
        set r₂ := P - p₂
        have hr2_0 : s.2 ⟨r₂, by omega⟩ = false := by
          rw [← hm2 ⟨r₂, by omega⟩]
          simp only [cleveEncode, show p₂ + r₂ = cleveCoreLen n by omega,
            show ¬(cleveCoreLen n < cleveCoreLen n) by omega,
            show cleveCoreLen n < cleveCoreLen n + 3 by omega, ↓reduceIte]
        have hr2_1 : s.2 ⟨r₂ + 1, by omega⟩ = false := by
          rw [← hm2 ⟨r₂ + 1, by omega⟩]
          simp only [cleveEncode, show p₂ + (r₂ + 1) = cleveCoreLen n + 1 by omega,
            show ¬(cleveCoreLen n + 1 < cleveCoreLen n) by omega,
            show cleveCoreLen n + 1 < cleveCoreLen n + 3 by omega, ↓reduceIte]
        have hr2_2 : s.2 ⟨r₂ + 2, by omega⟩ = false := by
          rw [← hm2 ⟨r₂ + 2, by omega⟩]
          simp only [cleveEncode, show p₂ + (r₂ + 2) = cleveCoreLen n + 2 by omega,
            show ¬(cleveCoreLen n + 2 < cleveCoreLen n) by omega,
            show cleveCoreLen n + 2 < cleveCoreLen n + 3 by omega, ↓reduceIte]
        -- Under `p₁`, offset `r₂` lands at `p₁ + r₂ ≤ P - 1`!
        -- Either `p₁ + r₂ + 2 < P` (impossible by `hno000`), OR `p₁ + r₂ + 1 = P - 1` or
        -- `p₁ + r₂ = P - 1` (in both cases `P - 1` is `true`, contradicting `hr2_1` or `hr2_0`!).
        by_cases hltP : p₁ + r₂ + 2 < P
        · exact hno000 p₁ x₁ hp1_le hm1 hltP (by omega) ⟨hr2_0, hr2_1, hr2_2⟩
        · by_cases heq1 : p₁ + r₂ + 1 = P - 1
          · have ht := hP_minus1 x₁
            have hf := hm1 ⟨r₂ + 1, by omega⟩
            have hfin : (⟨p₁ + (r₂ + 1), by omega⟩ : Fin n') = ⟨P - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin, ht, hr2_1] at hf
            exact Bool.false_ne_true hf.symm
          · have heq0 : p₁ + r₂ = P - 1 := by omega
            have ht := hP_minus1 x₁
            have hf := hm1 ⟨r₂, by omega⟩
            have hfin : (⟨p₁ + r₂, by omega⟩ : Fin n') = ⟨P - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin, ht, hr2_0] at hf
            exact Bool.false_ne_true hf.symm
      · -- Both `p₁ + m < P + 3` and `p₂ + m < P + 3`, with `P < p₁ + m < p₂ + m`,
        -- so `p₁ + m = P + 1` and `p₂ + m = P + 2`!
        have hp1_eq : p₁ + m = P + 1 := by omega
        have hp2_eq : p₂ + m = P + 2 := by omega
        -- Look at bit `m - 2` of `s`: under `p₁` it is `P - 1` (`true`), under `p₂` it is `P`
        -- (`false`)!
        have hm2_ge : 2 ≤ m := by omega
        have h1 := hm1 ⟨m - 2, by omega⟩
        have h2 := hm2 ⟨m - 2, by omega⟩
        have h1_val : cleveEncode (n' := n') x₁ ⟨p₁ + (m - 2), by omega⟩ = true := by
          have : (⟨p₁ + (m - 2), by omega⟩ : Fin n') = ⟨P - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [this]; exact hP_minus1 x₁
        have h2_val : cleveEncode (n' := n') x₂ ⟨p₂ + (m - 2), by omega⟩ = false := by
          simp only [cleveEncode, show p₂ + (m - 2) = cleveCoreLen n by omega,
            show ¬(cleveCoreLen n < cleveCoreLen n) by omega,
            show cleveCoreLen n < cleveCoreLen n + 3 by omega, ↓reduceIte]
        rw [h1_val] at h1; rw [h2_val] at h2
        exact Bool.false_ne_true (h2.trans h1.symm)
    -- Pick the unique candidate `p₁` (if any) for B1 and `p₂` (if any) for B2,
    -- and get their degree-`≤ 1` indicators `e₁, e₂ : BitString _ → Bool`!
    have hex1 : ∃ e₁ : BitString (2 ^ (n + 2) - n - 4) → Bool,
        (fun y => bitVal ℝ (e₁ y)) ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 1 ∧
        ∀ x : BitString n,
          e₁ (ahsVector x) = decide (∃ (p : ℕ) (hp : p + m ≤ P),
            ∀ d : Fin m, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d) := by
      by_cases h1 : ∃ (p : ℕ) (_ : p + m ≤ P) (x : BitString n),
          ∀ d : Fin m, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d
      · obtain ⟨p₁, hp1, x₁, hm1⟩ := h1
        obtain ⟨e₁, he1_deg, he1_eq⟩ := cleveEncode_match_at_eq_anchored (n := n) (n' := n')
          s p₁ (by omega)
        refine ⟨e₁, he1_deg, fun x => ?_⟩
        rw [← he1_eq x]
        simp only [decide_eq_decide]
        exact ⟨fun h => ⟨p₁, hp1, h⟩, fun ⟨p, hp, h⟩ => by
          have heqp : p = p₁ := hB1_uniq p p₁ x x₁ hp hp1 h hm1
          subst heqp; exact h⟩
      · refine ⟨fun _ => false, by simpa using const_mem_lowDegree (R := ℝ) (ι := Fin _) 1 (0 : ℝ),
          fun x => ?_⟩
        simp only [Bool.false_eq, decide_eq_false_iff_not]
        rintro ⟨p, hp, hm⟩; exact h1 ⟨p, hp, x, hm⟩
    have hex2 : ∃ e₂ : BitString (2 ^ (n + 2) - n - 4) → Bool,
        (fun y => bitVal ℝ (e₂ y)) ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 1 ∧
        ∀ x : BitString n,
          e₂ (ahsVector x) = decide (∃ (p : ℕ) (hp1 : p < P) (hp2 : P < p + m) (hp3 : p + m ≤ n'),
            ∀ d : Fin m, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d) := by
      by_cases h2 : ∃ (p : ℕ) (_ : p < P) (_ : P < p + m) (_ : p + m ≤ n') (x : BitString n),
          ∀ d : Fin m, cleveEncode (n' := n') x ⟨p + d.1, by omega⟩ = s.2 d
      · obtain ⟨p₂, hp2_lt, hp2_gt, hp2_le, x₂, hm2⟩ := h2
        obtain ⟨e₂, he2_deg, he2_eq⟩ := cleveEncode_match_at_eq_anchored (n := n) (n' := n')
          s p₂ hp2_le
        refine ⟨e₂, he2_deg, fun x => ?_⟩
        rw [← he2_eq x]
        simp only [decide_eq_decide]
        exact ⟨fun h => ⟨p₂, hp2_lt, hp2_gt, hp2_le, h⟩,
          fun ⟨p, hp_lt, hp_gt, hp_le, h⟩ => by
            have heqp : p = p₂ := hB2_uniq p p₂ x x₂ hp_lt hp_gt hp_le hp2_lt hp2_gt hp2_le h hm2
            subst heqp; exact h⟩
      · refine ⟨fun _ => false, by simpa using const_mem_lowDegree (R := ℝ) (ι := Fin _) 1 (0 : ℝ),
          fun x => ?_⟩
        simp only [Bool.false_eq, decide_eq_false_iff_not]
        rintro ⟨p, hp1, hp2, hp3, hm⟩; exact h2 ⟨p, hp1, hp2, hp3, x, hm⟩
    obtain ⟨e₁, he1_deg, he1_eq⟩ := hex1
    obtain ⟨e₂, he2_deg, he2_eq⟩ := hex2
    refine ⟨fun y => e₁ y || e₂ y, ?_, ?_⟩
    · have hor : (fun y => bitVal ℝ (e₁ y || e₂ y)) =
          (fun y => bitVal ℝ (e₁ y)) + (fun y => bitVal ℝ (e₂ y)) -
            (fun y => bitVal ℝ (e₁ y)) * (fun y => bitVal ℝ (e₂ y)) := by
        funext y; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
        cases e₁ y <;> cases e₂ y <;> simp
      rw [hor]
      have hmul : (fun y => bitVal ℝ (e₁ y)) * (fun y => bitVal ℝ (e₂ y)) ∈
          lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 2 := by
        simpa only [Nat.reduceAdd] using mul_mem_lowDegree he1_deg he2_deg
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (lowDegree_mono (by decide : 1 ≤ 2) he1_deg)
          (lowDegree_mono (by decide : 1 ≤ 2) he2_deg))
        hmul
    · intro x
      dsimp only
      have hbool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
      refine hbool _ _ ?_
      rw [he1_eq x, he2_eq x]
      simp only [isSubstring_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hiP : i.1 + m ≤ P
        · exact Or.inl ⟨i.1, hiP, hi⟩
        · by_cases hiltP : i.1 < P
          · exact Or.inr ⟨i.1, hiltP, by omega, by omega, hi⟩
          · exfalso
            apply hsuf
            refine ⟨i.1, by omega, by omega, fun d => ?_⟩
            have hsame : cleveEncode (n' := n') (fun _ : Fin n => false) ⟨i.1 + d.1, by omega⟩ =
                cleveEncode (n' := n') x ⟨i.1 + d.1, by omega⟩ := by
              have hnotlt : ¬(i.1 + d.1 < cleveCoreLen n) := by omega
              simp only [cleveEncode, hnotlt, ↓reduceIte]
            rw [hsame]; exact hi d
      · rintro (⟨p, hp, hm⟩ | ⟨p, _, _, hp3, hm⟩)
        · exact ⟨⟨p, by omega⟩, hm⟩
        · exact ⟨⟨p, by omega⟩, hm⟩

/-- Parity of `cleveEncode x` equals `parity n x` XOR a fixed constant independent of `x`. -/
private lemma parity_cleveEncode {n n' : ℕ} (hn' : 3 * cleveCoreLen n + 12 ≤ n') (x : BitString n) :
    parity n' (cleveEncode (n' := n') x) =
      (parity n x ^^ parity n' (cleveEncode (n' := n') (fun _ : Fin n => false))) := by
  set L := cleveBlockLen n
  set P := cleveCoreLen n
  set k := Nat.clog 2 n
  have hLpos : 0 < L := by simp only [L, cleveBlockLen]; omega
  simp only [parity, parityOn_eq_sum, ← Bool.add_eq_xor]
  -- Move `parity(E(0^n))` to LHS: in `Bool`, `a = b + c ↔ a + c = b`!
  have hdiff : ∑ pos : Fin n', (cleveEncode (n' := n') x pos +
      cleveEncode (n' := n') (fun _ : Fin n => false) pos) = ∑ j : Fin n, x j := by
    let emb (j : Fin n) : Fin n' := ⟨j.1 * L + (2 * k + 3), by
      have hLdef : L = 2 * k + 5 := rfl
      have : (j.1 + 1) * L ≤ P := Nat.mul_le_mul_right L j.2
      nlinarith⟩
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have h := congrArg Fin.val hab
      dsimp only [emb] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hLpos (by omega))
    have hzero_out : ∀ pos : Fin n', pos ∉ (univ : Finset (Fin n)).image emb →
        cleveEncode (n' := n') x pos + cleveEncode (n' :=
          n') (fun _ : Fin n => false) pos = false := by
      intro pos hnot
      have hsame : cleveEncode (n' := n') x pos =
          cleveEncode (n' := n') (fun _ : Fin n => false) pos := by
        simp only [cleveEncode]
        split_ifs with hltP
        · have hdiv : pos.1 / cleveBlockLen n < n := (Nat.div_lt_iff_lt_mul hLpos).mpr hltP
          have hne_mod : pos.1 % cleveBlockLen n ≠ 2 * Nat.clog 2 n + 3 := by
            intro hm
            apply hnot
            refine mem_image.mpr ⟨⟨pos.1 / L, hdiv⟩, mem_univ _, ?_⟩
            ext; dsimp only [emb]
            have hdm := Nat.div_add_mod pos.1 L; rw [mul_comm] at hdm
            change pos.1 % L = 2 * k + 3 at hm
            rw [hm] at hdm; omega
          simp only [cleveCoreBit, hdiv, ↓reduceDIte, cleveBlockBit, hne_mod, ↓reduceIte]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      rw [hsame]; cases cleveEncode (n' := n') (fun _ : Fin n => false) pos <;> rfl
    rw [← Finset.sum_subset (subset_univ _) (fun pos _ hnot => hzero_out pos hnot),
      Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hltP : (emb j).1 < cleveCoreLen n := by
      dsimp only [emb]
      have hLdef : L = 2 * k + 5 := rfl
      have : (j.1 + 1) * L ≤ cleveCoreLen n := Nat.mul_le_mul_right L j.2
      nlinarith
    have hdiv : (emb j).1 / cleveBlockLen n = j.1 := by
      change (j.1 * L + (2 * k + 3)) / L = j.1
      rw [mul_comm j.1 L, Nat.mul_add_div hLpos,
        Nat.div_eq_of_lt (by simp only [L, cleveBlockLen]; omega), add_zero]
    have hmod : (emb j).1 % cleveBlockLen n = 2 * Nat.clog 2 n + 3 := by
      change (j.1 * L + (2 * k + 3)) % L = 2 * k + 3
      rw [mul_comm j.1 L, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by simp only [L, cleveBlockLen]; omega)]
    have h1 : cleveEncode (n' := n') x (emb j) = x j := by
      simp only [cleveEncode, hltP, ↓reduceIte, cleveCoreBit, hdiv, j.2, ↓reduceDIte, hmod,
        cleveBlockBit, show ¬(2 * Nat.clog 2 n + 3 < 2) by omega,
        show ¬(2 * Nat.clog 2 n + 3 < 2 * Nat.clog 2 n + 2) by omega,
        show 2 * Nat.clog 2 n + 3 ≠ 2 * Nat.clog 2 n + 2 by omega, ↓reduceIte]
    have h2 : cleveEncode (n' := n') (fun _ : Fin n => false) (emb j) = false := by
      simp only [cleveEncode, hltP, ↓reduceIte, cleveCoreBit, hdiv, j.2, ↓reduceDIte, hmod,
        cleveBlockBit, show ¬(2 * Nat.clog 2 n + 3 < 2) by omega,
        show ¬(2 * Nat.clog 2 n + 3 < 2 * Nat.clog 2 n + 2) by omega,
        show 2 * Nat.clog 2 n + 3 ≠ 2 * Nat.clog 2 n + 2 by omega, ↓reduceIte]
    rw [h1, h2]; cases x j <;> rfl
  rw [Finset.sum_add_distrib] at hdiff
  cases ha : (∑ i : Fin n', cleveEncode (n' := n') x i) <;>
    cases hb : (∑ i : Fin n', cleveEncode (n' := n') (fun _ : Fin n => false) i) <;>
    rw [ha, hb] at hdiff <;> rw [← hdiff] <;> decide

/-- **Claim `clm:ahs-hs` (Section 4.3, general length form; Cleve et al. 2012)**:
For every `n ≥ 1`, every `n' ≥ 3 * n * (2 * Nat.clog 2 n + 5) + 12`, and every error `ε ≥ 0`,
`partialApproxDegree ε (anchoredHiddenStringDomain n) (anchoredHiddenString n) ≤
  2 * partialApproxDegree ε (hiddenStringDomain n') (hiddenString n')`. -/
theorem anchoredHiddenString_le_two_mul_hiddenString {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 3 * n * (2 * Nat.clog 2 n + 5) + 12 ≤ n') {ε : ℝ} (hε : 0 ≤ ε) :
    partialApproxDegree ε (anchoredHiddenStringDomain n) (anchoredHiddenString n) ≤
      2 * partialApproxDegree ε (hiddenStringDomain n') (hiddenString n') := by
  classical
  have hn'_core : 3 * cleveCoreLen n + 12 ≤ n' := by
    simpa [cleveCoreLen, cleveBlockLen, mul_assoc] using hn'
  let d' := partialApproxDegree ε (hiddenStringDomain n') (hiddenString n')
  obtain ⟨f, hf_deg, hf_dom, hf_bd⟩ := exists_mem_lowDegree_partialApproxDegree hε
    (hiddenStringDomain n') (hiddenString n')
  -- For each `idx : Fin (2 ^ (n' + 1) - 1)`, pick the degree-`≤ 2` Boolean map `g idx`.
  have hchoice : ∀ idx : Fin (2 ^ (n' + 1) - 1),
      ∃ g : BitString (2 ^ (n + 2) - n - 4) → Bool,
        (fun y => bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) 2 ∧
        ∀ x : BitString n, hsVector (cleveEncode (n' := n') x) idx = g (ahsVector x) := by
    intro idx
    obtain ⟨g, hg_deg, hg_eq⟩ := isSubstring_cleveEncode_mem_lowDegree_two hn hn'_core
      ((equivSubstrFin n').symm idx)
    exact ⟨g, hg_deg, fun x => by simpa [hsVector_apply] using hg_eq x⟩
  choose g hg_deg hg_eq using hchoice
  let compFn : BitString (2 ^ (n + 2) - n - 4) → ℝ :=
    fun y => f (fun idx => g idx y)
  -- `compFn ∈ lowDegree ℝ _ (2 * d')` via monomial span of `f`!
  have hcomp_deg : compFn ∈ lowDegree ℝ (Fin (2 ^ (n + 2) - n - 4)) (2 * d') := by
    have hspan_all : ∀ h ∈ lowDegree ℝ (Fin (2 ^ (n' + 1) - 1)) d',
        ∃ P : MvPolynomial (Fin (2 ^ (n' + 1) - 1)) ℝ, P.totalDegree ≤ d' ∧
          ∀ z : BitString (2 ^ (n' + 1) - 1), MvPolynomial.eval (fun i => bitVal ℝ (z i)) P =
            h z := by
      intro h hh_mem
      induction hh_mem using Submodule.span_induction with
      | mem h hh =>
        obtain ⟨S, hS, rfl⟩ := hh
        refine ⟨∏ i ∈ S, MvPolynomial.X i, ?_, fun z => ?_⟩
        · exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
            (Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
              (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)).trans (by simpa using hS)
        · rw [map_prod]
          simp only [MvPolynomial.eval_X, monomial_apply]
          by_cases hall : ∀ i ∈ S, z i = true
          · simp only [eq_true hall, ↓reduceIte]
            exact Finset.prod_eq_one fun i hi => by rw [hall i hi, bitVal_true]
          · simp only [hall, ↓reduceIte]
            push Not at hall
            obtain ⟨i, hiS, hzi⟩ := hall
            exact Finset.prod_eq_zero hiS (by rw [Bool.eq_false_iff.mpr hzi, bitVal_false])
      | zero => exact ⟨0, by simp, fun _ => by simp⟩
      | add h₁ h₂ _ _ ih₁ ih₂ =>
        obtain ⟨P₁, hP₁, heq₁⟩ := ih₁
        obtain ⟨P₂, hP₂, heq₂⟩ := ih₂
        exact ⟨P₁ + P₂, (MvPolynomial.totalDegree_add _ _).trans (max_le hP₁ hP₂),
          fun z => by simp [heq₁ z, heq₂ z]⟩
      | smul c h _ ih =>
        obtain ⟨P, hP, heq⟩ := ih
        exact ⟨MvPolynomial.C c * P, (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, hP]), fun z => by simp [heq z]⟩
    obtain ⟨P, hPdeg, hPeq⟩ := hspan_all f hf_deg
    have heq_fn : compFn = fun y => MvPolynomial.eval (fun idx => bitVal ℝ (g idx y)) P := by
      funext y; exact (hPeq (fun idx => g idx y)).symm
    rw [heq_fn, mul_comm 2 d']
    exact eval_comp_mem_lowDegree hPdeg hg_deg
  -- Check bounded approximation on `anchoredHiddenStringDomain n` up to constant XOR `c₀`!
  let c₀ : Bool := parity n' (cleveEncode (n' := n') (fun _ : Fin n => false))
  have hcomp_approx :
      IsBoundedApproxPoly (anchoredHiddenStringDomain n)
        (fun y => anchoredHiddenString n y ^^ c₀) ε compFn := by
    refine ⟨?_, fun y => hf_bd (fun idx => g idx y)⟩
    rintro _ ⟨x, rfl⟩
    have hvec : (fun idx => g idx (ahsVector x)) = hsVector (cleveEncode (n' := n') x) :=
      funext fun idx => (hg_eq idx x).symm
    have h1 := hf_dom (hsVector (cleveEncode (n' := n') x)) ⟨cleveEncode (n' := n') x, rfl⟩
    rw [hiddenString_hsVector, parity_cleveEncode hn'_core x] at h1
    simpa only [compFn, hvec, anchoredHiddenString_ahsVector] using h1
  have hle_xor := partialApproxDegree_le_of_mem_lowDegree hcomp_deg hcomp_approx
  cases hc₀ : c₀
  · simpa only [hc₀, Bool.xor_false] using hle_xor
  · have hnot : (fun y => anchoredHiddenString n y ^^ true) = fun y => !anchoredHiddenString n y :=
      funext fun y => Bool.xor_true _
    rw [hc₀, hnot, partialApproxDegree_not hε] at hle_xor
    exact hle_xor

/-- **Claim `clm:ahs-hs` (Section 4.3, `n' = ⌊10 n log₂ n⌋` form)**:
For every `n ≥ 64` and `ε ≥ 0`, setting `n' = ⌊10 * n * log₂ n⌋₊`,
`adeg_ε(AHS_{2^{n+2} - n - 4}) ≤ 2 * adeg_ε(HS_{2^{n'+1} - 1})`. -/
theorem anchoredHiddenString_le_two_mul_hiddenString_floor {n : ℕ} (hn : 64 ≤ n) {ε : ℝ}
    (hε : 0 ≤ ε) :
    let n' := Nat.floor (10 * (n : ℝ) * Real.logb 2 (n : ℝ))
    partialApproxDegree ε (anchoredHiddenStringDomain n) (anchoredHiddenString n) ≤
      2 * partialApproxDegree ε (hiddenStringDomain n') (hiddenString n') := by
  intro n'
  refine anchoredHiddenString_le_two_mul_hiddenString (by omega) ?_ hε
  have hlog6 : (6 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num; linarith
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have h1 : 1 ≤ Nat.clog 2 n := by
      have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
    have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < n := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    have hlog := (Real.lt_logb_iff_rpow_lt (b := 2) (x := ((Nat.clog 2 n - 1 : ℕ) : ℝ))
      (by norm_num) (by positivity : (0 : ℝ) < n)).mpr (by rwa [Real.rpow_natCast])
    rw [Nat.cast_sub h1, Nat.cast_one] at hlog; linarith
  have hbound : ((3 * n * (2 * Nat.clog 2 n + 5) + 12 : ℕ) : ℝ) ≤
      10 * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    push_cast
    have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact Nat.le_floor hbound

end CleveReduction

/-! ### Corollary `cor:hs-lb` and Corollary `cor:hs-ue-lb` -/

/-- **Corollary `cor:hs-lb` & Intro Theorem* (Hidden String Approximate Degree Lower Bound)**:
There exist absolute constants `c > 0` and `n₀ : ℕ` such that for all `n' ≥ n₀` and all
`γ ∈ (0, 1 / 2)`,
`c * (n' / (log₂ n')^2) ≤ adeg_{1 / 2 - γ}(HS_{2^{n'+1} - 1}) + log₂(1 / γ)`. -/
theorem hiddenString_partialApproxDegree_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n' ≥ n₀, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      c * ((n' : ℝ) / (Real.logb 2 (n' : ℝ)) ^ 2) ≤
        (partialApproxDegree (1 / 2 - γ) (hiddenStringDomain n') (hiddenString n') : ℝ) +
          Real.logb 2 (1 / γ) := by
  obtain ⟨c_ahs, n_ahs, hc_ahs, hahs⟩ := anchoredHiddenString_partialApproxDegree_lb
  -- Choose `n₀` large enough that `n = ⌊n' / (10 * log₂ n')⌋₊ ≥ max n_ahs 64` for all `n' ≥ n₀`.
  let M_target : ℕ := max n_ahs 64
  let n₀ : ℕ := max 100000 (Nat.ceil ((40 * ((M_target : ℝ) + 1)) ^ 2) + 1)
  refine ⟨c_ahs / 40, n₀, by linarith, ?_⟩
  intro n' hn' γ hγ0 hγhalf
  have hn'100k : 100000 ≤ n' := le_trans (le_max_left _ _) hn'
  have hn'_pos : (0 : ℝ) < n' := by positivity
  have hlogn'_ge10 : (10 : ℝ) ≤ Real.logb 2 (n' : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn'_pos]
    have : (1024 : ℝ) ≤ n' := by exact_mod_cast (by omega : 1024 ≤ n')
    norm_num; linarith
  have hlogn'_pos : 0 < Real.logb 2 (n' : ℝ) := by linarith
  let n : ℕ := Nat.floor ((n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)))
  -- Lower bound `n ≥ M_target = max n_ahs 64`
  have hlogb_sqrt : Real.logb 2 (n' : ℝ) ≤ 4 * (n' : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn'_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hn'_pos] at h
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using this
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg hn'_pos.le (1 / 2 : ℝ)]
  have hn_ge_M : M_target ≤ n := by
    refine Nat.le_floor ?_
    have hsqrt_ge : 40 * ((M_target : ℝ) + 1) ≤ (n' : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((40 * ((M_target : ℝ) + 1)) ^ 2 : ℝ) ≤ (n' : ℝ) := by
        have h1 : (Nat.ceil ((40 * ((M_target : ℝ) + 1)) ^ 2) : ℝ) ≤ n' := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn')
        exact (Nat.le_ceil _).trans h1
      have hr := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hl : (((40 * ((M_target : ℝ) + 1)) ^ (2 : ℕ)) : ℝ) ^ (1 / 2 : ℝ) =
          40 * ((M_target : ℝ) + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hmul : (n' : ℝ) ^ (1 / 2 : ℝ) * (n' : ℝ) ^ (1 / 2 : ℝ) = (n' : ℝ) := by
      rw [← Real.rpow_add hn'_pos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have h1 : (M_target : ℝ) * (10 * Real.logb 2 (n' : ℝ)) ≤
        (M_target : ℝ) * (40 * (n' : ℝ) ^ (1 / 2 : ℝ)) := by nlinarith
    have h2 : (M_target : ℝ) * (40 * (n' : ℝ) ^ (1 / 2 : ℝ)) ≤
        (n' : ℝ) ^ (1 / 2 : ℝ) * (n' : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg hn'_pos.le (1 / 2 : ℝ)]
    linarith
  have hn_ahs : n_ahs ≤ n := le_trans (le_max_left _ _) hn_ge_M
  have hn_64 : 64 ≤ n := le_trans (le_max_right _ _) hn_ge_M
  have hn_le_n' : n ≤ n' := by
    have h1 : (n : ℝ) ≤ (n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)) := Nat.floor_le (by positivity)
    have h2 : (n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)) ≤ n' :=
      div_le_self hn'_pos.le (by linarith)
    exact_mod_cast h1.trans h2
  -- Show `3 * n * (2 * clog 2 n + 5) + 12 ≤ n'`
  have hcleve_len : 3 * n * (2 * Nat.clog 2 n + 5) + 12 ≤ n' := by
    have hlogn_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (n' : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_le_n')
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      have h1 : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
      have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < n := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
      have hlog := (Real.lt_logb_iff_rpow_lt (b := 2) (x := ((Nat.clog 2 n - 1 : ℕ) : ℝ))
        (by norm_num) (by positivity : (0 : ℝ) < n)).mpr (by rwa [Real.rpow_natCast])
      rw [Nat.cast_sub h1, Nat.cast_one] at hlog; linarith
    have hlog6 : (6 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have : (64 : ℝ) ≤ n := by exact_mod_cast hn_64
      norm_num; linarith
    have h1 : ((3 * n * (2 * Nat.clog 2 n + 5) + 12 : ℕ) : ℝ) ≤
        10 * (n : ℝ) * Real.logb 2 (n' : ℝ) := by
      push_cast
      have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn_64
      nlinarith
    have h2 : (n : ℝ) * (10 * Real.logb 2 (n' : ℝ)) ≤ n' :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    have hleR : ((3 * n * (2 * Nat.clog 2 n + 5) + 12 : ℕ) : ℝ) ≤ (n' : ℝ) := by linarith
    exact_mod_cast hleR
  -- Apply `thm:ahs-lb` + `clm:ahs-hs`!
  have hred := anchoredHiddenString_le_two_mul_hiddenString (by omega : 1 ≤ n) hcleve_len
    (by linarith : (0 : ℝ) ≤ 1 / 2 - γ)
  have hredR : (partialApproxDegree (1 / 2 - γ) (anchoredHiddenStringDomain n)
      (anchoredHiddenString n) : ℝ) ≤
      2 * (partialApproxDegree (1 / 2 - γ) (hiddenStringDomain n') (hiddenString n') : ℝ) := by
    exact_mod_cast hred
  have hlb_n := hahs n hn_ahs γ hγ0 hγhalf
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (n' : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_le_n')
  have hn_lower : (n' : ℝ) / (20 * Real.logb 2 (n' : ℝ)) ≤ (n : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)))
    have hge : (n : ℝ) ≤ (n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)) := Nat.floor_le (by positivity)
    have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn_64
    have h2eq : (n' : ℝ) / (10 * Real.logb 2 (n' : ℝ)) =
      2 * ((n' : ℝ) / (20 * Real.logb 2 (n' : ℝ))) := by
      field_simp [hlogn'_pos.ne']; ring
    linarith
  have hratio_ge : (n' : ℝ) / (20 * (Real.logb 2 (n' : ℝ)) ^ 2) ≤
      (n : ℝ) / Real.logb 2 (n : ℝ) := by
    calc (n' : ℝ) / (20 * (Real.logb 2 (n' : ℝ)) ^ 2)
        = ((n' : ℝ) / (20 * Real.logb 2 (n' : ℝ))) / Real.logb 2 (n' : ℝ) := by
          field_simp [hlogn'_pos.ne']
      _ ≤ (n : ℝ) / Real.logb 2 (n' : ℝ) :=
          div_le_div_of_nonneg_right hn_lower hlogn'_pos.le
      _ ≤ (n : ℝ) / Real.logb 2 (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_le
  have hlogγ_nn : 0 ≤ Real.logb 2 (1 / γ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hγ0).mpr (by linarith))
  have hmul_c := mul_le_mul_of_nonneg_left hratio_ge hc_ahs.le
  have hsimp : (c_ahs / 40) * ((n' : ℝ) / (Real.logb 2 (n' : ℝ)) ^ 2) =
      (1 / 2) * (c_ahs * ((n' : ℝ) / (20 * (Real.logb 2 (n' : ℝ)) ^ 2))) := by
    field_simp [hlogn'_pos.ne']; ring
  linarith

/-- Constant-error (`ε = 1 / 3`) approximate degree lower bound for Hidden String:
`adeg_{1/3}(HS_{2^{n+1} - 1}) = Ω(n / (log₂ n)^2)`. -/
theorem hiddenString_partialApproxDegreeStd_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀,
      c * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤
        (partialApproxDegreeStd (hiddenStringDomain n) (hiddenString n) : ℝ) := by
  obtain ⟨c, n₀, hc, hlb⟩ := hiddenString_partialApproxDegree_lb
  let K : ℕ := max (max n₀ 4) (Nat.ceil ((64 * 6 / c) ^ 2) + 1)
  refine ⟨c / 2, K, by linarith, fun n hn => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1 := hlb n hn_n0 (1 / 6) (by norm_num) (by norm_num)
  have h2 : (1 / 2 - 1 / 6 : ℝ) = 1 / 3 := by norm_num
  have h3 : (1 / (1 / 6 : ℝ)) = 6 := by norm_num
  rw [h2, h3] at h1
  have hlog6 : Real.logb 2 6 ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using this
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
  have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (Real.logb 2 (n : ℝ)) ^ 2
        ≤ (8 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlogb_pos.le hlogb_le 2
      _ = 64 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 64 * (n : ℝ) ^ ((1 / 4 : ℝ) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = 64 * (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hratio : (n : ℝ) ^ (1 / 2 : ℝ) / 64 ≤ (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
  have hsqrt_ge : 64 * 6 / c ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hK_le : ((64 * 6 / c) ^ 2 : ℝ) ≤ (n : ℝ) := by
      have hle : (Nat.ceil ((64 * 6 / c) ^ 2) : ℝ) ≤ n := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans hle
    have hsq_r := Real.rpow_le_rpow (by positivity) hK_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : (((64 * 6 / c) ^ (2 : ℕ)) : ℝ) ^ (1 / 2 : ℝ) = 64 * 6 / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hge3 : (3 : ℝ) ≤ (c / 2) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
    have hsimp : (c / 128) * (64 * 6 / c) = 3 := by field_simp [hc.ne']; ring
    have hmul1 := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ c / 128)
    have hmul2 := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ c / 2)
    linarith
  linarith

/-- **Corollary `cor:hs-ue-lb` (Introduction)**: Every `T`-query quantum algorithm computing
`HS_{2^{n+1} - 1}` on `hiddenStringDomain n` with error at most `1 / 2 - γ` (`0 < γ < 1 / 2`)
satisfies `T + log₂(1 / γ) ≥ c * n / (log₂ n)^2`. -/
theorem hiddenString_quantum_query_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      ∀ {W : Type*} [Fintype W]
        (U : ℕ → Quantum.State (2 ^ (n + 1) - 1) W →ₗᵢ[ℂ] Quantum.State (2 ^ (n + 1) - 1) W)
        {ψ₀ : Quantum.State (2 ^ (n + 1) - 1) W} (_hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
        (S : Finset (Fin (2 ^ (n + 1) - 1) × Bool × W)),
        (∀ y ∈ hiddenStringDomain n,
          |Quantum.measureProb (Quantum.run U ψ₀ y T) S - bitVal ℝ (hiddenString n y)| ≤
            1 / 2 - γ) →
        c * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤ (T : ℝ) + Real.logb 2 (1 / γ) := by
  obtain ⟨c, n₀, hc, hlb⟩ := hiddenString_partialApproxDegree_lb
  refine ⟨c / 2, n₀, by linarith, fun n hn γ hγ0 hγhalf W _ U ψ₀ hψ₀ T S hacc => ?_⟩
  have hdeg := partialApproxDegree_le_two_mul_quantum (by linarith : (0 : ℝ) ≤ 1 / 2 - γ)
    U hψ₀ T S hacc
  have hdegR : (partialApproxDegree (1 / 2 - γ) (hiddenStringDomain n) (hiddenString n) : ℝ) ≤
      2 * (T : ℝ) := by exact_mod_cast hdeg
  have h1 := hlb n hn γ hγ0 hγhalf
  have hlog_pos : 0 ≤ Real.logb 2 (1 / γ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hγ0).mpr (by linarith))
  linarith

end Papers.arxiv_2303_03921
