module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Quadratic Products over Arithmetic Progressions: Size Bounds & Valuation Bounds

This file provides the core definitions and auxiliary estimates for Section 3.2 and Appendix A
of Kenison, Nosan, Shirmohammadi, and Worrell, *The Membership Problem for Hypergeometric
Sequences with Quadratic Parameters*:

- `intervalAP a b c d n` (`I(n) = {k ∈ ℕ : a n ≤ k ≤ b n} ∩ (c ℕ + d)`) and
  `quadProd β a b c d n` (`F_n = ∏_{k ∈ I(n)} (k^2 + β)`).
- A public counterexample `claim_sizefunnyQ_counterexample` to the literal statement of Claim 6
  (`claim:sizefunnyQ`, `main.tex:480-483`), together with its sharp repair
  `claim_sizefunnyQ_repaired` (`log |F_n| ≥ 2 A n log n - C_low n`).
- Prime-power root counting modulo `p^e` and Equation (`eq:BOUND`, `main.tex:515-518`).

## Main definitions

- `Papers.arxiv_2303_09204.intervalAP`
- `Papers.arxiv_2303_09204.quadProd`
- `Papers.arxiv_2303_09204.sizeLowConst`
- `Papers.arxiv_2303_09204.sizeLowStart`

## Main results

- `Papers.arxiv_2303_09204.claim_sizefunnyQ_counterexample`
- `Papers.arxiv_2303_09204.claim_sizefunnyQ_repaired`
- `Papers.arxiv_2303_09204.eq_BOUND`
-/

namespace Papers.arxiv_2303_09204

public section

/-! ### Definitions: `I(n)` and `F_n` -/

/-- The finite intersection `I(n) = {k ∈ ℕ : a n ≤ k ≤ b n} ∩ (c ℕ + d)` (`main.tex:440`). -/
def intervalAP (a b : ℚ) (c d n : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈a * (n : ℚ)⌉₊ ⌊b * (n : ℚ)⌋₊).filter (fun k ↦ d ≤ k ∧ (k - d) % c = 0)

/-- The quadratic product `F_n = ∏_{k ∈ I(n)} (k^2 + β)` (`main.tex:441`). -/
def quadProd (β : ℤ) (a b : ℚ) (c d n : ℕ) : ℤ :=
  ∏ k ∈ intervalAP a b c d n, ((k : ℤ) ^ 2 + β)

/-- Membership characterization for `intervalAP a b c d n`. -/
theorem mem_intervalAP_iff {a b : ℚ} (hb : 0 ≤ b) {c d n k : ℕ} :
    k ∈ intervalAP a b c d n ↔
      a * (n : ℚ) ≤ (k : ℚ) ∧ (k : ℚ) ≤ b * (n : ℚ) ∧ ∃ j : ℕ, k = c * j + d := by
  simp only [intervalAP, Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.ceil_le, Nat.le_floor_iff (mul_nonneg hb (Nat.cast_nonneg n))]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hdk, hmod⟩
    refine ⟨hlo, hhi, (k - d) / c, ?_⟩
    have hdvd : c ∣ k - d := Nat.dvd_of_mod_eq_zero hmod
    have hmul : c * ((k - d) / c) = k - d := Nat.mul_div_cancel' hdvd
    omega
  · rintro ⟨hlo, hhi, j, rfl⟩
    refine ⟨⟨hlo, hhi⟩, by omega, ?_⟩
    have : c * j + d - d = c * j := by omega
    rw [this, Nat.mul_mod_right]

/-- `quadProd β a b c d n` is nonzero whenever `-β` is not a perfect square. -/
theorem quadProd_ne_zero {β : ℤ} (hβ : ¬ IsSquare (-β)) (a b : ℚ) (c d n : ℕ) :
    quadProd β a b c d n ≠ 0 := by
  unfold quadProd
  rw [Finset.prod_ne_zero_iff]
  intro k _ h0
  exact hβ ⟨(k : ℤ), by linarith⟩

/-- Absolute value of `quadProd β a b c d n` equals the product of factor absolute values. -/
theorem quadProd_natAbs_eq_prod (β : ℤ) (a b : ℚ) (c d n : ℕ) :
    (quadProd β a b c d n).natAbs =
      ∏ k ∈ intervalAP a b c d n, ((k : ℤ) ^ 2 + β).natAbs := by
  unfold quadProd
  induction intervalAP a b c d n using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]

/-- Prime valuation of `quadProd β a b c d n` splits additively over `k ∈ intervalAP a b c d n`. -/
theorem quadProd_factorization_eq_sum {β : ℤ} (hβ : ¬ IsSquare (-β))
    (a b : ℚ) (c d n p : ℕ) :
    (quadProd β a b c d n).natAbs.factorization p =
      ∑ k ∈ intervalAP a b c d n, (((k : ℤ) ^ 2 + β).natAbs).factorization p := by
  rw [quadProd_natAbs_eq_prod]
  have hne : ∀ k ∈ intervalAP a b c d n, ((k : ℤ) ^ 2 + β).natAbs ≠ 0 := fun k _ ↦
    Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨(k : ℤ), by linarith⟩)
  rw [Nat.factorization_prod hne]
  induction intervalAP a b c d n using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Logarithmic prime factorization identity for `|quadProd β a b c d n|`. -/
theorem log_quadProd_eq_sum_factorization {β : ℤ} (hβ : ¬ IsSquare (-β))
    (a b : ℚ) (c d n : ℕ) :
    Real.log ((quadProd β a b c d n).natAbs : ℝ) =
      ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors,
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  set m : ℕ := (quadProd β a b c d n).natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr (quadProd_ne_zero hβ a b c d n)
  have hprod : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  conv_lhs => rw [hprod]
  rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hprime.ne_zero))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow, Real.log_pow]

/-! ### Claim 6: Counterexample to Literal Statement & Sharp Repair -/

/-- Counterexample to the literal Claim 6 (`claim:sizefunnyQ`, `main.tex:480-483`): with
`β = 1` (`-1` not a square), `a = 0`, `b = 1/100`, `c = 1`, `d = 0`, the literal bound
`log(F_n) ≥ 2 A (n log n - n)` fails for every `n ≥ 100`. -/
theorem claim_sizefunnyQ_counterexample :
    ¬ IsSquare (-(1 : ℤ)) ∧ (0 : ℚ) ≤ 0 ∧ (0 : ℚ) < (1 / 100 : ℚ) ∧ 1 ≤ (1 : ℕ) ∧
      ∀ n : ℕ, 100 ≤ n →
        Real.log (quadProd 1 0 (1 / 100) 1 0 n : ℝ) <
          2 * ((((1 / 100 : ℚ) - (0 : ℚ) : ℚ) : ℝ) / (1 : ℝ)) *
            ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) := by
  refine ⟨?_, le_rfl, by norm_num, le_rfl, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hI : intervalAP 0 (1 / 100) 1 0 n = Finset.Icc 0 (n / 100) := by
      ext k
      rw [mem_intervalAP_iff (by norm_num), Finset.mem_Icc]
      constructor
      · rintro ⟨_, hhi, _⟩
        refine ⟨Nat.zero_le k, ?_⟩
        have hmul : (100 : ℚ) * (k : ℚ) ≤ (n : ℚ) := by linarith
        have hnat : 100 * k ≤ n := by exact_mod_cast hmul
        omega
      · rintro ⟨_, hle⟩
        refine ⟨by simp, ?_, k, by omega⟩
        have hnat : 100 * k ≤ n := by omega
        have hq : (100 : ℚ) * (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnat
        linarith
    have hprod_eq : (quadProd 1 0 (1 / 100) 1 0 n : ℝ) =
        ∏ k ∈ Finset.Icc 1 (n / 100), ((k : ℝ) ^ 2 + 1) := by
      rw [quadProd, hI]
      have h0 : Finset.Icc 0 (n / 100) = insert 0 (Finset.Icc 1 (n / 100)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.prod_insert (by simp)]
      push_cast; ring
    rw [hprod_eq, Real.log_prod (fun k _ ↦ by positivity)]
    have hterm_le : ∀ k ∈ Finset.Icc 1 (n / 100),
        Real.log ((k : ℝ) ^ 2 + 1) ≤ Real.log (2 * ((n : ℝ) / 100) ^ 2) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : k ≤ n / 100 := (Finset.mem_Icc.mp hk).2
      have hk_real : (k : ℝ) ≤ (n : ℝ) / 100 := by
        have hnat : 100 * k ≤ n := by omega
        have hr : (100 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      refine Real.log_le_log (by positivity) ?_
      have hsq : (k : ℝ) ^ 2 ≤ ((n : ℝ) / 100) ^ 2 := by nlinarith
      nlinarith
    have hsum_le : ∑ k ∈ Finset.Icc 1 (n / 100), Real.log ((k : ℝ) ^ 2 + 1) ≤
        ((n / 100 : ℕ) : ℝ) * Real.log (2 * ((n : ℝ) / 100) ^ 2) := by
      calc ∑ k ∈ Finset.Icc 1 (n / 100), Real.log ((k : ℝ) ^ 2 + 1)
          ≤ ∑ _k ∈ Finset.Icc 1 (n / 100), Real.log (2 * ((n : ℝ) / 100) ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc 1 (n / 100)).card : ℝ) * Real.log (2 * ((n : ℝ) / 100) ^ 2) := by
            simp [Finset.sum_const]
        _ = ((n / 100 : ℕ) : ℝ) * Real.log (2 * ((n : ℝ) / 100) ^ 2) := by
            simp [Nat.card_Icc]
    have hdiv_le : ((n / 100 : ℕ) : ℝ) ≤ (n : ℝ) / 100 := by
      have : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
      have h1 : (100 : ℝ) * ((n / 100 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * ((n : ℝ) / 100) ^ 2) := by
      apply Real.log_nonneg
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (1 : ℝ) ≤ (n : ℝ) / 100 := by linarith
      nlinarith
    have h1 : ((n / 100 : ℕ) : ℝ) * Real.log (2 * ((n : ℝ) / 100) ^ 2) ≤
        ((n : ℝ) / 100) * Real.log (2 * ((n : ℝ) / 100) ^ 2) :=
      mul_le_mul_of_nonneg_right hdiv_le hlog_nn
    have hlog_exp : Real.log (2 * ((n : ℝ) / 100) ^ 2) =
        2 * Real.log (n : ℝ) - Real.log 5000 := by
      have heq : 2 * ((n : ℝ) / 100) ^ 2 = (n : ℝ) ^ 2 / 5000 := by ring
      rw [heq, Real.log_div (by positivity) (by norm_num), Real.log_pow]
      norm_num
    have hlog5000 : (3 : ℝ) < Real.log 5000 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he3 : Real.exp 3 < 5000 := by
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
      rw [← Real.log_exp 3]
      exact Real.log_lt_log (Real.exp_pos 3) he3
    have hrhs : 2 * ((((1 / 100 : ℚ) - (0 : ℚ) : ℚ) : ℝ) / (1 : ℝ)) *
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) =
        ((n : ℝ) / 100) * (2 * Real.log (n : ℝ) - 2) := by norm_num; ring
    rw [hrhs]
    rw [hlog_exp] at h1 hsum_le
    have hstrict : ((n : ℝ) / 100) * (2 * Real.log (n : ℝ) - Real.log 5000) <
        ((n : ℝ) / 100) * (2 * Real.log (n : ℝ) - 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith

private lemma sum_Icc_log_lower_upper {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) ≤ ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ) ∧
    ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  constructor
  · have hpow := Real.pow_div_factorial_le_exp (M : ℝ) hMpos.le M
    have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hle : (M : ℝ) ^ M / Real.exp (M : ℝ) ≤ (M.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have := (div_le_iff₀ hfac_pos).mp hpow
      linarith
    have hlog := Real.log_le_log (div_pos (pow_pos hMpos M) (Real.exp_pos _)) hle
    rw [Real.log_div (pow_pos hMpos M).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
    have hfac_eq : Real.log (M.factorial : ℝ) = ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ) := by
      have hprod : (M.factorial : ℝ) = ∏ j ∈ Finset.Icc 1 M, (j : ℝ) := by
        have hnat : M.factorial = ∏ j ∈ Finset.Icc 1 M, j := by
          clear hpow hfac_pos hle hlog hMpos hM
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, mul_comm]
        rw [hnat, Nat.cast_prod]
      rw [hprod, Real.log_prod (fun j hj ↦
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega))]
    linarith
  · calc ∑ j ∈ Finset.Icc 1 M, Real.log (j : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 M, Real.log (M : ℝ) :=
          Finset.sum_le_sum fun j hj ↦
            Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hj).2)
      _ = (M : ℝ) * Real.log (M : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]

/-- Explicit linear-error constant `C_low` for the repaired Claim 6 lower bound. -/
def sizeLowConst (β : ℤ) (b : ℚ) (c d : ℕ) : ℕ :=
  let B := ⌈b⌉₊ + 1
  let K := 2 * β.natAbs + 2
  let invB := ⌈(b⁻¹ : ℚ)⌉₊ + 1
  2 * B * (2 * c * invB + B + 3) + 2 * (K + d + 2)

/-- Explicit starting threshold `n_0` for the repaired Claim 6 lower bound. -/
def sizeLowStart (β : ℤ) (a b : ℚ) (c d : ℕ) : ℕ :=
  let K := 2 * β.natAbs + 2
  let invB := ⌈(b⁻¹ : ℚ)⌉₊ + 1
  let invBA := ⌈((b - a)⁻¹ : ℚ)⌉₊ + 1
  max 4 (4 * c * (K + d + 4) * invBA + 4 * c * (d + 2) * invB + 4 * d + 10)

/-- Monotonicity upper bound on `sizeLowConst` in terms of integer upper bounds on `⌈b⌉₊` and
`⌈b⁻¹⌉₊`. -/
theorem sizeLowConst_le {β : ℤ} {b : ℚ} {c d cb cinvb : ℕ}
    (hb : ⌈b⌉₊ ≤ cb) (hinvb : ⌈(b⁻¹ : ℚ)⌉₊ ≤ cinvb) :
    sizeLowConst β b c d ≤
      2 * (cb + 1) * (2 * c * (cinvb + 1) + (cb + 1) + 3) + 2 * (2 * β.natAbs + 2 + d + 2) := by
  unfold sizeLowConst; dsimp only; gcongr

/-- Monotonicity upper bound on `sizeLowStart` in terms of integer upper bounds on `⌈b⁻¹⌉₊` and
`⌈(b - a)⁻¹⌉₊`. -/
theorem sizeLowStart_le {β : ℤ} {a b : ℚ} {c d cinvb cinvba : ℕ}
    (hinvb : ⌈(b⁻¹ : ℚ)⌉₊ ≤ cinvb) (hinvba : ⌈((b - a)⁻¹ : ℚ)⌉₊ ≤ cinvba) :
    sizeLowStart β a b c d ≤
      max 4 (4 * c * (2 * β.natAbs + 2 + d + 4) * (cinvba + 1) +
        4 * c * (d + 2) * (cinvb + 1) + 4 * d + 10) := by
  unfold sizeLowStart; dsimp only; gcongr

/-- **Repaired Claim 6 (`claim:sizefunnyQ`, `main.tex:480-483`)**: for all `n ≥ sizeLowStart`,
`log |F_n| ≥ 2 A n log n - C_low n` with `A = (b - a) / c` and `C_low = sizeLowConst`. -/
theorem claim_sizefunnyQ_repaired {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d : ℕ} (hc : 1 ≤ c) {n : ℕ}
    (hn : sizeLowStart β a b c d ≤ n) :
    2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) -
        (sizeLowConst β b c d : ℝ) * (n : ℝ) ≤
      Real.log ((quadProd β a b c d n).natAbs : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hc_q : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set K : ℕ := 2 * β.natAbs + 2
  set B : ℕ := ⌈b⌉₊ + 1
  set invB : ℕ := ⌈(b⁻¹ : ℚ)⌉₊ + 1
  set invBA : ℕ := ⌈((b - a)⁻¹ : ℚ)⌉₊ + 1
  have hB_ge : (b : ℝ) ≤ (B : ℝ) := by
    have : b ≤ (B : ℚ) := le_trans (Nat.le_ceil b) (by exact_mod_cast Nat.le_succ ⌈b⌉₊)
    exact_mod_cast this
  have hinvB_mul : (1 : ℚ) ≤ b * (invB : ℚ) := by
    have h1 : b⁻¹ ≤ (invB : ℚ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have := mul_le_mul_of_nonneg_left h1 hb_pos.le
    rwa [mul_inv_cancel₀ hb_pos.ne'] at this
  have hinvBA_mul : (1 : ℚ) ≤ (b - a) * (invBA : ℚ) := by
    have h1 : (b - a)⁻¹ ≤ (invBA : ℚ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have := mul_le_mul_of_nonneg_left h1 hba_pos.le
    rwa [mul_inv_cancel₀ hba_pos.ne'] at this
  have hn_big : 4 * c * (K + d + 4) * invBA + 4 * c * (d + 2) * invB + 4 * d + 10 ≤ n :=
    le_trans (le_max_right _ _) hn
  have hbn_ge : 2 * (d : ℚ) + 4 * (c : ℚ) ≤ b * (n : ℚ) := by
    have hn1 : (4 * c * (d + 2) * invB : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (by omega : 4 * c * (d + 2) * invB ≤ n)
    have hmul : b * (4 * (c : ℚ) * ((d : ℚ) + 2) * (invB : ℚ)) =
        4 * (c : ℚ) * ((d : ℚ) + 2) * (b * (invB : ℚ)) := by ring
    have hge1 : 4 * (c : ℚ) * ((d : ℚ) + 2) ≤ b * (n : ℚ) := by
      calc 4 * (c : ℚ) * ((d : ℚ) + 2)
          ≤ 4 * (c : ℚ) * ((d : ℚ) + 2) * (b * (invB : ℚ)) :=
            le_mul_of_one_le_right (by positivity) hinvB_mul
        _ = b * (4 * (c : ℚ) * ((d : ℚ) + 2) * (invB : ℚ)) := hmul.symm
        _ ≤ b * (n : ℚ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
    have h1c : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    nlinarith
  have hban_ge : (4 * c * (K + d + 4) : ℚ) ≤ (b - a) * (n : ℚ) := by
    have hn1 : (4 * c * (K + d + 4) * invBA : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (by omega : 4 * c * (K + d + 4) * invBA ≤ n)
    have hmul : (b - a) * (4 * (c : ℚ) * ((K : ℚ) + (d : ℚ) + 4) * (invBA : ℚ)) =
        4 * (c : ℚ) * ((K : ℚ) + (d : ℚ) + 4) * ((b - a) * (invBA : ℚ)) := by ring
    calc (4 * c * (K + d + 4) : ℚ)
        ≤ 4 * (c : ℚ) * ((K : ℚ) + (d : ℚ) + 4) * ((b - a) * (invBA : ℚ)) :=
          le_mul_of_one_le_right (by positivity) hinvBA_mul
      _ = (b - a) * (4 * (c : ℚ) * ((K : ℚ) + (d : ℚ) + 4) * (invBA : ℚ)) := hmul.symm
      _ ≤ (b - a) * (n : ℚ) := mul_le_mul_of_nonneg_left hn1 hba_pos.le
  set J1 : ℕ := ⌈(a * (n : ℚ) - (d : ℚ)) / (c : ℚ)⌉₊
  set J2 : ℕ := ⌊(b * (n : ℚ) - (d : ℚ)) / (c : ℚ)⌋₊
  set J1' : ℕ := max K J1
  have hJ2_ge_half : ((n : ℝ) / (2 * (c : ℝ) * (invB : ℝ))) ≤ (J2 : ℝ) := by
    have hfl : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - 1 < (J2 : ℚ) := by
      have := Nat.lt_floor_add_one ((b * (n : ℚ) - (d : ℚ)) / (c : ℚ))
      linarith
    have hq_half : (b / (2 * (c : ℚ))) * (n : ℚ) ≤ (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - 1 := by
      rw [div_mul_eq_mul_div, le_sub_iff_add_le]
      have h1 : b * (n : ℚ) / (2 * (c : ℚ)) + 1 =
          (b * (n : ℚ) + 2 * (c : ℚ)) / (2 * (c : ℚ)) := by field_simp [hc_q.ne']
      have h2 : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) =
          (2 * b * (n : ℚ) - 2 * (d : ℚ)) / (2 * (c : ℚ)) := by field_simp [hc_q.ne']
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hq_inv : (n : ℚ) / (2 * (c : ℚ) * (invB : ℚ)) ≤ (b / (2 * (c : ℚ))) * (n : ℚ) := by
      have hinvB_pos : (0 : ℚ) < (invB : ℚ) := by exact_mod_cast (by omega : 0 < invB)
      rw [div_le_iff₀ (by positivity)]
      have : (b / (2 * (c : ℚ))) * (n : ℚ) * (2 * (c : ℚ) * (invB : ℚ)) =
          (n : ℚ) * (b * (invB : ℚ)) := by field_simp [hc_q.ne']
      rw [this]
      exact le_mul_of_one_le_right (Nat.cast_nonneg n) hinvB_mul
    have hq_tot : (n : ℚ) / (2 * (c : ℚ) * (invB : ℚ)) ≤ (J2 : ℚ) :=
      le_trans hq_inv (le_trans hq_half hfl.le)
    have hcast : (((n : ℚ) / (2 * (c : ℚ) * (invB : ℚ)) : ℚ) : ℝ) ≤ ((J2 : ℚ) : ℝ) := by
      exact_mod_cast hq_tot
    simpa using hcast
  have hJ2_le : (J2 : ℝ) ≤ (B : ℝ) * (n : ℝ) := by
    have hq : (J2 : ℚ) ≤ (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) :=
      Nat.floor_le (div_nonneg (by linarith) hc_q.le)
    have h1 : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) ≤ b * (n : ℚ) := by
      rw [div_le_iff₀ hc_q]
      have h1c : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
      have hbn_nn : 0 ≤ b * (n : ℚ) := mul_nonneg hb_pos.le (Nat.cast_nonneg n)
      nlinarith [Nat.cast_nonneg (α := ℚ) d]
    have h2 : (J2 : ℝ) ≤ (b : ℝ) * (n : ℝ) := by exact_mod_cast le_trans hq h1
    nlinarith
  have hJ1_le_an : (J1 : ℚ) ≤ a * (n : ℚ) / (c : ℚ) + 1 := by
    by_cases hneg : (a * (n : ℚ) - (d : ℚ)) / (c : ℚ) ≤ 0
    · have hJ10 : J1 = 0 := Nat.ceil_eq_zero.mpr hneg
      rw [hJ10, Nat.cast_zero]; positivity
    · push Not at hneg
      have hlt := Nat.ceil_lt_add_one hneg.le
      have hsub : (a * (n : ℚ) - (d : ℚ)) / (c : ℚ) ≤ a * (n : ℚ) / (c : ℚ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℚ) d]) hc_q.le
      linarith
  have hJ1'_le_J2 : J1' ≤ J2 := by
    have hfl : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - 1 < (J2 : ℚ) := by
      have := Nat.lt_floor_add_one ((b * (n : ℚ) - (d : ℚ)) / (c : ℚ))
      linarith
    have hdiff : (K + 2 : ℚ) ≤ (J2 : ℚ) - (J1 : ℚ) := by
      have hba_div : (4 * (K + d + 4) : ℚ) ≤ (b - a) * (n : ℚ) / (c : ℚ) := by
        rw [le_div_iff₀ hc_q]; linarith
      have hd_div : (d : ℚ) / (c : ℚ) ≤ (d : ℚ) := by
        rw [div_le_iff₀ hc_q]
        have h1c : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
        nlinarith [Nat.cast_nonneg (α := ℚ) d]
      have hsplit : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - a * (n : ℚ) / (c : ℚ) =
          (b - a) * (n : ℚ) / (c : ℚ) - (d : ℚ) / (c : ℚ) := by ring
      linarith
    have hK_le : (K : ℚ) ≤ (J2 : ℚ) := by
      have h1 : (0 : ℚ) ≤ (J1 : ℚ) := Nat.cast_nonneg J1
      linarith
    have hJ1_le : (J1 : ℚ) ≤ (J2 : ℚ) := by linarith
    exact max_le (by exact_mod_cast hK_le) (by exact_mod_cast hJ1_le)
  have hJ1'_ge2 : 2 ≤ J1' := le_trans (by omega : 2 ≤ K) (le_max_left K J1)
  have hJ2_ge2 : 2 ≤ J2 := le_trans hJ1'_ge2 hJ1'_le_J2
  have hJ_sub : ∀ j ∈ Finset.Icc J1 J2, c * j + d ∈ intervalAP a b c d n := by
    intro j hj
    rw [mem_intervalAP_iff hb_pos.le]
    have hlo : (a * (n : ℚ) - (d : ℚ)) / (c : ℚ) ≤ (j : ℚ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
    have hhi : (j : ℚ) ≤ (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hj).2)
        (Nat.floor_le (div_nonneg (by linarith) hc_q.le))
    have h1 : a * (n : ℚ) - (d : ℚ) ≤ (c : ℚ) * (j : ℚ) := by
      have := (div_le_iff₀ hc_q).mp hlo; linarith
    have h2 : (c : ℚ) * (j : ℚ) ≤ b * (n : ℚ) - (d : ℚ) := by
      have := (le_div_iff₀ hc_q).mp hhi; linarith
    refine ⟨by push_cast; linarith, by push_cast; linarith, j, rfl⟩
  have hlog_eq : Real.log ((quadProd β a b c d n).natAbs : ℝ) =
      ∑ k ∈ intervalAP a b c d n, Real.log ((((k : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) := by
    rw [quadProd_natAbs_eq_prod, Nat.cast_prod, Real.log_prod]
    intro k _
    exact Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr fun h0 ↦ hβ ⟨k, by linarith⟩)
  rw [hlog_eq]
  have hinj : Set.InjOn (fun j : ℕ ↦ c * j + d) (Finset.Icc J1' J2 : Set ℕ) := by
    intro j₁ _ j₂ _ h
    have h1 : c * j₁ + d = c * j₂ + d := h
    exact Nat.eq_of_mul_eq_mul_left hc (by omega)
  have himg_sub : (Finset.Icc J1' J2).image (fun j ↦ c * j + d) ⊆ intervalAP a b c d n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact hJ_sub j (Finset.mem_Icc.mpr ⟨le_trans (le_max_right K J1) (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩)
  have hsum_restrict : ∑ j ∈ Finset.Icc J1' J2,
      Real.log (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) ≤
      ∑ k ∈ intervalAP a b c d n, Real.log ((((k : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ Real.log ((((k : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ))
      (fun j₁ h₁ j₂ h₂ h ↦ hinj h₁ h₂ h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦ ?_
    have hge1 : 1 ≤ ((k : ℤ) ^ 2 + β).natAbs := Int.natAbs_pos.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩)
    exact Real.log_nonneg (by exact_mod_cast hge1)
  have hterm_ge : ∀ j ∈ Finset.Icc J1' J2,
      2 * Real.log (j : ℝ) - 1 ≤
        Real.log (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) := by
    intro j hj
    have hjK : K ≤ j := le_trans (le_max_left K J1) (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hsq_ge : (j : ℝ) ^ 2 / 2 ≤ (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) := by
      have hkc : j ≤ c * j + d := by nlinarith
      have hkc_z : (j : ℤ) ≤ ((c * j + d : ℕ) : ℤ) := by exact_mod_cast hkc
      have h2b : (2 * β.natAbs : ℤ) ≤ (j : ℤ) := by
        exact_mod_cast (by omega : 2 * β.natAbs ≤ j)
      have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (by omega : 1 ≤ j)
      have hneg : -(β.natAbs : ℤ) ≤ β := by
        have := neg_abs_le β; rwa [← Int.natCast_natAbs] at this
      have hval_pos : 0 ≤ ((c * j + d : ℕ) : ℤ) ^ 2 + β := by nlinarith
      have habs_eq : (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℤ) =
          ((c * j + d : ℕ) : ℤ) ^ 2 + β := Int.natAbs_of_nonneg hval_pos
      have h2ge : (j : ℤ) ^ 2 ≤ 2 * (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℤ) := by
        rw [habs_eq]; nlinarith
      have h2r : (j : ℝ) ^ 2 ≤ 2 * (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) := by
        exact_mod_cast h2ge
      linarith
    have hlog := Real.log_le_log (by positivity) hsq_ge
    have hlog_lhs : Real.log ((j : ℝ) ^ 2 / 2) = 2 * Real.log (j : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  have hsum_j : ∑ j ∈ Finset.Icc J1' J2, (2 * Real.log (j : ℝ) - 1) ≤
      ∑ j ∈ Finset.Icc J1' J2,
        Real.log (((( (c * j + d : ℕ) : ℤ) ^ 2 + β).natAbs : ℕ) : ℝ) :=
    Finset.sum_le_sum hterm_ge
  set J0 : ℕ := J1' - 1
  have hJ0_ge1 : 1 ≤ J0 := by omega
  have hJ0_le_J2 : J0 ≤ J2 := by omega
  have hsplit_log : ∑ j ∈ Finset.Icc J1' J2, Real.log (j : ℝ) =
      (∑ j ∈ Finset.Icc 1 J2, Real.log (j : ℝ)) - ∑ j ∈ Finset.Icc 1 J0, Real.log (j : ℝ) := by
    have hunion : Finset.Icc 1 J2 = Finset.Icc 1 J0 ∪ Finset.Icc J1' J2 := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 J0) (Finset.Icc J1' J2) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hsum_sub : ∑ j ∈ Finset.Icc J1' J2, (2 * Real.log (j : ℝ) - 1) =
      2 * (∑ j ∈ Finset.Icc J1' J2, Real.log (j : ℝ)) - ((Finset.Icc J1' J2).card : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [Finset.sum_const]
  have hcard_le : ((Finset.Icc J1' J2).card : ℝ) ≤ (J2 : ℝ) := by
    have : (Finset.Icc J1' J2).card ≤ J2 := by simp [Nat.card_Icc]; omega
    exact_mod_cast this
  have hlog_J2_lb := (sum_Icc_log_lower_upper (by omega : 1 ≤ J2)).1
  have hlog_J0_ub := (sum_Icc_log_lower_upper hJ0_ge1).2
  have hlogJ2_ge : Real.log (n : ℝ) - 2 * (c : ℝ) * (invB : ℝ) ≤ Real.log (J2 : ℝ) := by
    have hden_pos : (0 : ℝ) < 2 * (c : ℝ) * (invB : ℝ) := by positivity
    have h1 := Real.log_le_log (div_pos hn_pos hden_pos) hJ2_ge_half
    rw [Real.log_div hn_pos.ne' hden_pos.ne'] at h1
    have h2 : Real.log (2 * (c : ℝ) * (invB : ℝ)) ≤ 2 * (c : ℝ) * (invB : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hden_pos]
    linarith
  have hlogJ0_le : Real.log (J0 : ℝ) ≤ Real.log (n : ℝ) + (B : ℝ) := by
    have hJ0_le_Bn : (J0 : ℝ) ≤ (B : ℝ) * (n : ℝ) :=
      le_trans (by exact_mod_cast hJ0_le_J2) hJ2_le
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hJ0_ge1) hJ0_le_Bn
    rw [Real.log_mul hB_pos.ne' hn_pos.ne'] at h1
    have h2 : Real.log (B : ℝ) ≤ (B : ℝ) := by linarith [Real.log_le_sub_one_of_pos hB_pos]
    linarith
  have hJdiff : ((b - a : ℚ) : ℝ) / (c : ℝ) * (n : ℝ) - ((K + d + 2 : ℕ) : ℝ) ≤
      (J2 : ℝ) - (J0 : ℝ) := by
    have hJ0_le : (J0 : ℚ) ≤ a * (n : ℚ) / (c : ℚ) + (K : ℚ) + 1 := by
      have h1 : J0 ≤ K + J1 := by omega
      have h2 : (J0 : ℚ) ≤ (K : ℚ) + (J1 : ℚ) := by exact_mod_cast h1
      linarith
    have hJ2_ge : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - 1 ≤ (J2 : ℚ) := by
      have := Nat.lt_floor_add_one ((b * (n : ℚ) - (d : ℚ)) / (c : ℚ))
      linarith
    have hd_div : (d : ℚ) / (c : ℚ) ≤ (d : ℚ) := by
      rw [div_le_iff₀ hc_q]
      have h1c : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
      nlinarith [Nat.cast_nonneg (α := ℚ) d]
    have hq : (b - a) / (c : ℚ) * (n : ℚ) - ((K + d + 2 : ℕ) : ℚ) ≤ (J2 : ℚ) - (J0 : ℚ) := by
      have hsplit : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - a * (n : ℚ) / (c : ℚ) =
          (b - a) / (c : ℚ) * (n : ℚ) - (d : ℚ) / (c : ℚ) := by ring
      push_cast; linarith
    exact_mod_cast hq
  have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hJ2_mul : (J2 : ℝ) * (Real.log (n : ℝ) - 2 * (c : ℝ) * (invB : ℝ)) ≤
      (J2 : ℝ) * Real.log (J2 : ℝ) :=
    mul_le_mul_of_nonneg_left hlogJ2_ge (Nat.cast_nonneg J2)
  have hJ0_mul : (J0 : ℝ) * Real.log (J0 : ℝ) ≤ (J0 : ℝ) * (Real.log (n : ℝ) + (B : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogJ0_le (Nat.cast_nonneg J0)
  have hJ0_le_Bn : (J0 : ℝ) ≤ (B : ℝ) * (n : ℝ) :=
    le_trans (by exact_mod_cast hJ0_le_J2) hJ2_le
  have hconst_eq : (sizeLowConst β b c d : ℝ) =
      2 * (B : ℝ) * (2 * (c : ℝ) * (invB : ℝ) + (B : ℝ) + 3) +
        2 * ((K + d + 2 : ℕ) : ℝ) := by
    simp only [sizeLowConst, B, K, invB]; push_cast; ring
  rw [hconst_eq]
  have hlin1 : (((b - a : ℚ) : ℝ) / (c : ℝ) * (n : ℝ) - ((K + d + 2 : ℕ) : ℝ)) * Real.log (n : ℝ) ≤
      ((J2 : ℝ) - (J0 : ℝ)) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hJdiff hlogn_nn
  have hlin2 : ((K + d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ ((K + d + 2 : ℕ) : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlogn_le_n (Nat.cast_nonneg _)
  have hlin3 : (J2 : ℝ) * (2 * (c : ℝ) * (invB : ℝ)) ≤
      (B : ℝ) * (n : ℝ) * (2 * (c : ℝ) * (invB : ℝ)) :=
    mul_le_mul_of_nonneg_right hJ2_le (by positivity)
  have hlin4 : (J0 : ℝ) * (B : ℝ) ≤ (B : ℝ) * (n : ℝ) * (B : ℝ) :=
    mul_le_mul_of_nonneg_right hJ0_le_Bn (Nat.cast_nonneg B)
  linarith

/-! ### Prime-Power Root Counting and Equation (`eq:BOUND`) -/

/-- For an odd prime `p ∤ β`, the congruence `x^2 + β ≡ 0 (mod p^e)` has at most `2` roots. -/
theorem card_sq_add_roots_zmod_prime_pow_le_two {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 ≤ e) {β : ℤ} (hβ : ¬ ((p : ℤ) ∣ β)) :
    ((Finset.univ : Finset (ZMod (p ^ e))).filter
      (fun x ↦ x ^ 2 + (β : ZMod (p ^ e)) = 0)).card ≤ 2 := by
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter (fun x ↦ x ^ 2 + (β : ZMod (p ^ e)) = 0)
  by_cases hemp : S = ∅
  · simp [hemp]
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hx₀_eq : x₀ ^ 2 + (β : ZMod (p ^ e)) = 0 := (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ ({x₀, -x₀} : Finset (ZMod (p ^ e))) := by
      intro x hx
      have hx_eq : x ^ 2 + (β : ZMod (p ^ e)) = 0 := (Finset.mem_filter.mp hx).2
      have hdiff0 : (x - x₀) * (x + x₀) = 0 := by linear_combination hx_eq - hx₀_eq
      have hndvd_x₀ : ¬ ((p : ℤ) ∣ (x₀.val : ℤ)) := by
        intro hd
        have hd_pe : ((p ^ e : ℕ) : ℤ) ∣ (x₀.val : ℤ) ^ 2 + β := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [ZMod.natCast_zmod_val] using hx₀_eq
        have hp_pe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
        have hp_sum : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 + β := dvd_trans hp_pe hd_pe
        have hp_sq : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 := dvd_pow hd (by decide)
        exact hβ ((dvd_add_right hp_sq).mp hp_sum)
      have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣
          ((x.val : ℤ) - (x₀.val : ℤ)) * ((x.val : ℤ) + (x₀.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ZMod.natCast_zmod_val] using hdiff0
      have hnot_both : ¬ ((p : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) ∧
          (p : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ)) := by
        rintro ⟨h1, h2⟩
        have h2x₀ : (p : ℤ) ∣ 2 * (x₀.val : ℤ) := by
          have : 2 * (x₀.val : ℤ) =
              ((x.val : ℤ) + (x₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd h2x₀ with h2d | hx0d
        · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp h2d)
          have := hp.two_le; omega
        · exact hndvd_x₀ hx0d
      have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hor : ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) ∨
          ((p ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ) := by
        by_cases h1 : (p : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ)
        · left
          have h2 : ¬ ((p : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ)) := fun h2 ↦ hnot_both ⟨h1, h2⟩
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((x.val : ℤ) + (x₀.val : ℤ)) := by
            rw [Nat.cast_pow]
            exact (hprime_int.coprime_iff_not_dvd.mpr h2).pow_left
          exact hcop.dvd_of_dvd_mul_right hpe_dvd
        · right
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((x.val : ℤ) - (x₀.val : ℤ)) := by
            rw [Nat.cast_pow]
            exact (hprime_int.coprime_iff_not_dvd.mpr h1).pow_left
          exact hcop.dvd_of_dvd_mul_left hpe_dvd
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with hd1 | hd2
      · left
        have hz : (((x.val : ℤ) - (x₀.val : ℤ) : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
        simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hz
        exact hz
      · right
        have hz : (((x.val : ℤ) + (x₀.val : ℤ) : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
        simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
          add_eq_zero_iff_eq_neg] at hz
        exact hz
    exact le_trans (Finset.card_le_card hsub) (by
      calc ({x₀, -x₀} : Finset (ZMod (p ^ e))).card ≤ ({-x₀} : Finset (ZMod (p ^ e))).card + 1 :=
            Finset.card_insert_le _ _
        _ = 2 := by simp)

/-- For odd `β`, the congruence `x^2 + β ≡ 0 (mod 2^e)` has at most `4` roots. -/
theorem card_sq_add_roots_zmod_two_pow_le_four {e : ℕ} (he : 1 ≤ e) {β : ℤ}
    (hβ : ¬ ((2 : ℤ) ∣ β)) :
    ((Finset.univ : Finset (ZMod (2 ^ e))).filter
      (fun x ↦ x ^ 2 + (β : ZMod (2 ^ e)) = 0)).card ≤ 4 := by
  by_cases he1 : e = 1
  · subst he1
    have hle := Finset.card_filter_le (Finset.univ : Finset (ZMod (2 ^ 1)))
      (fun x ↦ x ^ 2 + (β : ZMod (2 ^ 1)) = 0)
    have hcard : (Finset.univ : Finset (ZMod (2 ^ 1))).card = 2 := by simp [ZMod.card]
    omega
  · have he2 : 2 ≤ e := by omega
    set S := (Finset.univ : Finset (ZMod (2 ^ e))).filter (fun x ↦ x ^ 2 + (β : ZMod (2 ^ e)) = 0)
    by_cases hemp : S = ∅
    · simp [hemp]
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hx₀_eq : x₀ ^ 2 + (β : ZMod (2 ^ e)) = 0 := (Finset.mem_filter.mp hx₀).2
      have hodd_x₀ : ¬ ((2 : ℤ) ∣ (x₀.val : ℤ)) := by
        intro hd
        have hd_2e : ((2 ^ e : ℕ) : ℤ) ∣ (x₀.val : ℤ) ^ 2 + β := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [ZMod.natCast_zmod_val] using hx₀_eq
        have h2_2e : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)
        exact hβ ((dvd_add_right (dvd_pow hd (by decide))).mp (dvd_trans h2_2e hd_2e))
      set h : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
      have hsub : S ⊆ ({x₀, x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))) := by
        intro x hx
        have hx_eq : x ^ 2 + (β : ZMod (2 ^ e)) = 0 := (Finset.mem_filter.mp hx).2
        have hodd_x : ¬ ((2 : ℤ) ∣ (x.val : ℤ)) := by
          intro hd
          have hd_2e : ((2 ^ e : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 + β := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa [ZMod.natCast_zmod_val] using hx_eq
          have h2_2e : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)
          exact hβ ((dvd_add_right (dvd_pow hd (by decide))).mp (dvd_trans h2_2e hd_2e))
        have hdiff0 : (x - x₀) * (x + x₀) = 0 := by linear_combination hx_eq - hx₀_eq
        have h2e_dvd : ((2 ^ e : ℕ) : ℤ) ∣
            ((x.val : ℤ) - (x₀.val : ℤ)) * ((x.val : ℤ) + (x₀.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [ZMod.natCast_zmod_val] using hdiff0
        have heven_sub : (2 : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) := by omega
        have heven_add : (2 : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ) := by omega
        rcases heven_sub with ⟨u, hu⟩
        rcases heven_add with ⟨v, hv⟩
        have hnot_both2 : ¬ ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v) := by
          rintro ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩
          have : (x₀.val : ℤ) = 2 * (v' - u') := by linarith
          exact hodd_x₀ ⟨v' - u', this⟩
        have h2em2 : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ u * v := by
          have heq : ((2 ^ e : ℕ) : ℤ) = 4 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
            have : 2 ^ e = 4 * 2 ^ (e - 2) := by
              rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
            exact_mod_cast this
          rw [hu, hv, heq] at h2e_dvd
          have hmul : 2 * u * (2 * v) = 4 * (u * v) := by ring
          rw [hmul] at h2e_dvd
          exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp h2e_dvd
        have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
        have hor : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) ∨
            ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ) := by
          have heq1 : ((2 ^ (e - 1) : ℕ) : ℤ) = 2 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
            have : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
              rw [← pow_succ']; congr 1; omega
            exact_mod_cast this
          by_cases hu2 : (2 : ℤ) ∣ u
          · left
            have hv2 : ¬ ((2 : ℤ) ∣ v) := fun hv2 ↦ hnot_both2 ⟨hu2, hv2⟩
            have hcop : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) v := by
              rw [Nat.cast_pow]; exact (hprime2.coprime_iff_not_dvd.mpr hv2).pow_left
            rw [heq1, hu]
            exact mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_right h2em2)
          · right
            have hcop : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) u := by
              rw [Nat.cast_pow]; exact (hprime2.coprime_iff_not_dvd.mpr hu2).pow_left
            rw [heq1, hv]
            exact mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left h2em2)
        have hlift : ∀ a : ZMod (2 ^ e), ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (a.val : ℤ) →
            a = 0 ∨ a = h := by
          intro a ha
          rcases ha with ⟨q, hq⟩
          have h2h : 2 * h = 0 := by
            have hcast : ((2 * 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
              rw [← pow_succ', show e - 1 + 1 = e by omega, ZMod.natCast_self]
            simpa [h, Nat.cast_mul] using hcast
          have ha_eq : a = (q : ZMod (2 ^ e)) * h := by
            have hcast : ((a.val : ℤ) : ZMod (2 ^ e)) =
                ((((2 ^ (e - 1) : ℕ) : ℤ) * q : ℤ) : ZMod (2 ^ e)) := by rw [hq]
            simpa [ZMod.natCast_zmod_val, h, mul_comm] using hcast
          rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left; rw [ha_eq]; push_cast
            calc ((k : ZMod (2 ^ e)) + (k : ZMod (2 ^ e))) * h
                = (k : ZMod (2 ^ e)) * (2 * h) := by ring
              _ = 0 := by rw [h2h, mul_zero]
          · right; rw [ha_eq]; push_cast
            calc (2 * (k : ZMod (2 ^ e)) + 1) * h
                = (k : ZMod (2 ^ e)) * (2 * h) + h := by ring
              _ = h := by rw [h2h, mul_zero, zero_add]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with hd1 | hd2
        · have hd1' : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((x - x₀).val : ℤ) := by
            have hmod : (((x - x₀).val : ℤ) : ZMod (2 ^ e)) =
                ((x.val : ℤ) : ZMod (2 ^ e)) - ((x₀.val : ℤ) : ZMod (2 ^ e)) := by
              simp
            have h2e : ((2 ^ e : ℕ) : ℤ) ∣ ((x - x₀).val : ℤ) - ((x.val : ℤ) - (x₀.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, hmod, sub_self]
            have hdiv : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
              exact_mod_cast pow_dvd_pow 2 (Nat.sub_le e 1)
            have hsub_d := dvd_trans hdiv h2e
            have heq : ((x - x₀).val : ℤ) =
                (((x - x₀).val : ℤ) - ((x.val : ℤ) - (x₀.val : ℤ))) +
                  ((x.val : ℤ) - (x₀.val : ℤ)) := by ring
            rw [heq]; exact dvd_add hsub_d hd1
          rcases hlift (x - x₀) hd1' with h0 | hh
          · left; exact sub_eq_zero.mp h0
          · right; left; linear_combination hh
        · have hd2' : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((x + x₀).val : ℤ) := by
            have hmod : (((x + x₀).val : ℤ) : ZMod (2 ^ e)) =
                ((x.val : ℤ) : ZMod (2 ^ e)) + ((x₀.val : ℤ) : ZMod (2 ^ e)) := by
              simp
            have h2e : ((2 ^ e : ℕ) : ℤ) ∣ ((x + x₀).val : ℤ) - ((x.val : ℤ) + (x₀.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, hmod, sub_self]
            have hdiv : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
              exact_mod_cast pow_dvd_pow 2 (Nat.sub_le e 1)
            have hsub_d := dvd_trans hdiv h2e
            have heq : ((x + x₀).val : ℤ) =
                (((x + x₀).val : ℤ) - ((x.val : ℤ) + (x₀.val : ℤ))) +
                  ((x.val : ℤ) + (x₀.val : ℤ)) := by ring
            rw [heq]; exact dvd_add hsub_d hd2
          rcases hlift (x + x₀) hd2' with h0 | hh
          · right; right; left; linear_combination h0
          · right; right; right; linear_combination hh
      refine le_trans (Finset.card_le_card hsub) ?_
      have h1 := Finset.card_insert_le x₀ ({x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e)))
      have h2 := Finset.card_insert_le (x₀ + h) ({-x₀, -x₀ + h} : Finset (ZMod (2 ^ e)))
      have h3 := Finset.card_insert_le (-x₀) ({-x₀ + h} : Finset (ZMod (2 ^ e)))
      simp only [Finset.card_singleton] at h3
      omega

/-- Number of integers in `[L, R]` lying in a fixed residue class modulo `m ≥ 1`. -/
theorem card_Icc_mod_eq_le (L R m : ℕ) (hm : 1 ≤ m) (r : ZMod m) :
    ((Finset.Icc L R).filter (fun (j : ℕ) ↦ (j : ZMod m) = r)).card ≤ (R - L) / m + 1 := by
  have hmaps : Set.MapsTo (fun j : ℕ ↦ (j - L) / m)
      (((Finset.Icc L R).filter (fun (j : ℕ) ↦ (j : ZMod m) = r) : Finset ℕ) : Set ℕ)
      ((Finset.range ((R - L) / m + 1) : Finset ℕ) : Set ℕ) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn (fun j : ℕ ↦ (j - L) / m)
      (((Finset.Icc L R).filter (fun (j : ℕ) ↦ (j : ZMod m) = r) : Finset ℕ) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    have h1 := Finset.mem_filter.mp hj₁
    have h2 := Finset.mem_filter.mp hj₂
    have hL1 : L ≤ j₁ := (Finset.mem_Icc.mp h1.1).1
    have hL2 : L ≤ j₂ := (Finset.mem_Icc.mp h2.1).1
    have heq_zmod : ((j₁ - L : ℕ) : ZMod m) = ((j₂ - L : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hL1, Nat.cast_sub hL2, h1.2, h2.2]
    have hmod_eq : (j₁ - L) % m = (j₂ - L) % m := by
      have hm_ne : NeZero m := ⟨by omega⟩
      have h1v := congr_arg ZMod.val heq_zmod
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h1v
    have hsub_eq : j₁ - L = j₂ - L := by
      dsimp only at hdiv
      have hdm1 := Nat.div_add_mod (j₁ - L) m
      have hdm2 := Nat.div_add_mod (j₂ - L) m
      rw [hdiv, hmod_eq] at hdm1
      omega
    omega
  have hle := Finset.card_le_card_of_injOn (fun j ↦ (j - L) / m) hmaps hinj
  simpa using hle

private lemma card_Icc_sq_add_linear_dvd_le {p e c d L R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (hc : ¬ (p ∣ c)) {β : ℤ} (hβ : ¬ ((p : ℤ) ∣ β)) :
    ((Finset.Icc L R).filter
      (fun (j : ℕ) ↦ ((p ^ e : ℕ) : ℤ) ∣ ((c * j + d : ℕ) : ℤ) ^ 2 + β)).card ≤
      2 * ((R - L) / p ^ e + 1) := by
  have hpe_ne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set m : ℕ := p ^ e
  have hm1 : 1 ≤ m := Nat.one_le_pow e p hp.pos
  set roots := (Finset.univ : Finset (ZMod m)).filter (fun x ↦ x ^ 2 + (β : ZMod m) = 0)
  have hcop : Nat.Coprime c m := (hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e
  have hunit : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  have hsub : (Finset.Icc L R).filter
      (fun (j : ℕ) ↦ ((m : ℕ) : ℤ) ∣ ((c * j + d : ℕ) : ℤ) ^ 2 + β) ⊆
      roots.biUnion (fun r ↦
        (Finset.Icc L R).filter
          (fun (j : ℕ) ↦ (j : ZMod m) = (u⁻¹ : (ZMod m)ˣ) * (r - (d : ZMod m)))) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjI, hdvd⟩
    have hzero : (((c * j + d : ℕ) : ZMod m)) ^ 2 + (β : ZMod m) = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
      simpa using hz
    rw [Finset.mem_biUnion]
    refine ⟨((c * j + d : ℕ) : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩,
      Finset.mem_filter.mpr ⟨hjI, ?_⟩⟩
    push_cast
    rw [← hu]
    have : ((u : ZMod m) * (j : ZMod m) + (d : ZMod m) - (d : ZMod m)) =
        (u : ZMod m) * (j : ZMod m) := by ring
    rw [this, ← mul_assoc, Units.inv_mul, one_mul]
  calc ((Finset.Icc L R).filter
          (fun (j : ℕ) ↦ ((m : ℕ) : ℤ) ∣ ((c * j + d : ℕ) : ℤ) ^ 2 + β)).card
      ≤ (roots.biUnion (fun r ↦ (Finset.Icc L R).filter
          (fun (j : ℕ) ↦ (j : ZMod m) = (u⁻¹ : (ZMod m)ˣ) * (r - (d : ZMod m))))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ roots, ((Finset.Icc L R).filter
          (fun (j : ℕ) ↦ (j : ZMod m) = (u⁻¹ : (ZMod m)ˣ) * (r - (d : ZMod m)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ roots, ((R - L) / m + 1) :=
        Finset.sum_le_sum fun r _ ↦ card_Icc_mod_eq_le L R m hm1 _
    _ = roots.card * ((R - L) / m + 1) := by simp [Finset.sum_const]
    _ ≤ 2 * ((R - L) / m + 1) :=
        Nat.mul_le_mul_right _ (card_sq_add_roots_zmod_prime_pow_le_two hp hp2 he hβ)

/-- Summation by prime-power layers: `∑_{k ∈ S} v_p(g k) = ∑_{1 ≤ e ≤ E} #{k ∈ S : p^e ∣ g k}`. -/
theorem sum_factorization_eq_sum_card_pow_dvd (S : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ k ∈ S, g k ≠ 0) {p E : ℕ} (hp : p.Prime)
    (hE : ∀ k ∈ S, (g k).factorization p ≤ E) :
    ∑ k ∈ S, (g k).factorization p =
      ∑ e ∈ Finset.Icc 1 E, (S.filter (fun (k : ℕ) ↦ p ^ e ∣ g k)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt : (Finset.Icc 1 E).filter (fun e ↦ p ^ e ∣ g k) =
      Finset.Icc 1 ((g k).factorization p) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization (hg k hk)]
    have hle := hE k hk
    omega
  rw [← Finset.card_filter, hfilt, Nat.card_Icc]
  omega

/-- Geometric series bound `∑_{1 ≤ e ≤ E} 1 / p^e ≤ 1 / (p - 1)`. -/
theorem geom_sum_inv_prime_pow_le {p E : ℕ} (hp : p.Prime) :
    ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hsum : ∀ M : ℕ,
      ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) =
        (1 - 1 / ((p : ℝ) ^ M)) / ((p : ℝ) - 1) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, Nat.cast_pow]
      field_simp [hp1_pos.ne', (pow_pos hp_pos m).ne', hp_pos.ne']
      ring
  rw [hsum E]
  have hnn : 0 ≤ 1 / ((p : ℝ) ^ E) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hp1_pos.le

/-- **Equation (`eq:BOUND`, `main.tex:515-518`, Appendix A `main.tex:1179-1204`)**:
for every `n ≥ 2` and every prime `p < n` with `p ∤ 2 * β * c`,
`v_p(F_n) ≤ 2 A n / (p - 1) + ε₂ * log n / log p` with explicit constant
`ε₂ = 2 * ((⌈b⌉₊ + 1)^2 + |β| + 3) + 6`. -/
theorem eq_BOUND {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ} (ha : 0 ≤ a) (hab : a < b)
    {c d n p : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) (hp : p.Prime) (hpn : p < n)
    (hp2 : p ≠ 2) (hpβ : ¬ ((p : ℤ) ∣ β)) (hpc : ¬ (p ∣ c)) :
    (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) ≤
      2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) / ((p : ℝ) - 1) +
        ((2 * ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3) + 6 : ℕ) : ℝ) *
          Real.log (n : ℝ) / Real.log (p : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hc_q : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogn_ge_logp : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hp_pos (by exact_mod_cast hpn.le)
  have hratio_ge1 : 1 ≤ Real.log (n : ℝ) / Real.log (p : ℝ) :=
    (one_le_div hlogp_pos).mpr hlogn_ge_logp
  set Kpow : ℕ := (⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3
  set E : ℕ := ⌊(Kpow : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
  have hval_le_E : ∀ k ∈ intervalAP a b c d n,
      (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤ E := by
    intro k hk
    have hk_le : (k : ℚ) ≤ b * (n : ℚ) := ((mem_intervalAP_iff hb_pos.le).mp hk).2.1
    have hk_nat : k ≤ (⌈b⌉₊ + 1) * n := by
      have h1 : b ≤ (⌈b⌉₊ : ℚ) + 1 :=
        le_trans (Nat.le_ceil b) (by linarith)
      have h2 : (k : ℚ) ≤ (((⌈b⌉₊ + 1) * n : ℕ) : ℚ) := by
        push_cast; exact le_trans hk_le (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
      exact_mod_cast h2
    have hval_le : ((k : ℤ) ^ 2 + β).natAbs ≤ n ^ Kpow := by
      have h1 : ((k : ℤ) ^ 2 + β).natAbs ≤ k ^ 2 + β.natAbs := by
        have := Int.natAbs_add_le ((k : ℤ) ^ 2) β
        rwa [← Int.natCast_pow, Int.natAbs_natCast] at this
      have h2 : k ^ 2 + β.natAbs ≤ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * n ^ 2 := by
        have hk2 : k ^ 2 ≤ (⌈b⌉₊ + 1) ^ 2 * n ^ 2 := by nlinarith
        have hn2 : 1 ≤ n ^ 2 := by nlinarith
        have hβn : β.natAbs ≤ β.natAbs * n ^ 2 := Nat.le_mul_of_pos_right _ hn2
        nlinarith
      have hpow_le : (⌈b⌉₊ + 1) ^ 2 + β.natAbs ≤ n ^ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 1) := by
        have hlt := Nat.lt_pow_self (by omega : 1 < n) (n := (⌈b⌉₊ + 1) ^ 2 + β.natAbs + 1)
        omega
      calc ((k : ℤ) ^ 2 + β).natAbs ≤ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * n ^ 2 := le_trans h1 h2
        _ ≤ n ^ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 1) * n ^ 2 := Nat.mul_le_mul_right _ hpow_le
        _ = n ^ Kpow := by rw [← pow_add]
    have hne : ((k : ℤ) ^ 2 + β).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩)
    set e := (((k : ℤ) ^ 2 + β).natAbs).factorization p
    have hpe : p ^ e ≤ n ^ Kpow :=
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ p)) hval_le
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogp_pos]
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp.pos e))
      (by exact_mod_cast hpe : ((p ^ e : ℕ) : ℝ) ≤ ((n ^ Kpow : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
    exact hlog
  set L : ℕ := ⌈(a * (n : ℚ) - (d : ℚ)) / (c : ℚ)⌉₊
  set R : ℕ := ⌊(b * (n : ℚ) - (d : ℚ)) / (c : ℚ)⌋₊
  have hsub_img : intervalAP a b c d n ⊆ (Finset.Icc L R).image (fun j ↦ c * j + d) := by
    intro k hk
    rcases (mem_intervalAP_iff hb_pos.le).mp hk with ⟨hlo, hhi, j, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hc_q]; push_cast at hlo; linarith
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ hc_q]; push_cast at hhi; linarith
  have hfact_le : (quadProd β a b c d n).natAbs.factorization p ≤
      ∑ e ∈ Finset.Icc 1 E, 2 * ((R - L) / p ^ e + 1) := by
    rw [quadProd_factorization_eq_sum hβ, sum_factorization_eq_sum_card_pow_dvd _ _
      (fun k _ ↦ Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩)) hp hval_le_E]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hcard_map : ((intervalAP a b c d n).filter
        (fun (k : ℕ) ↦ p ^ e ∣ ((k : ℤ) ^ 2 + β).natAbs)).card ≤
        ((Finset.Icc L R).filter
          (fun (j : ℕ) ↦ ((p ^ e : ℕ) : ℤ) ∣ ((c * j + d : ℕ) : ℤ) ^ 2 + β)).card := by
      have hsub2 : (intervalAP a b c d n).filter
          (fun (k : ℕ) ↦ p ^ e ∣ ((k : ℤ) ^ 2 + β).natAbs) ⊆
          ((Finset.Icc L R).filter
            (fun (j : ℕ) ↦ ((p ^ e : ℕ) : ℤ) ∣ ((c * j + d : ℕ) : ℤ) ^ 2 + β)).image
            (fun j ↦ c * j + d) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hdvd⟩
        rcases Finset.mem_image.mp (hsub_img hkI) with ⟨j, hj, rfl⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, Int.natCast_dvd.mpr hdvd⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
    exact le_trans hcard_map (card_Icc_sq_add_linear_dvd_le hp hp2 he1 hpc hpβ)
  have hRL_le : ((R - L : ℕ) : ℝ) ≤ (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) + 1 := by
    by_cases hRL : R ≤ L
    · have : R - L = 0 := Nat.sub_eq_zero_of_le hRL
      rw [this, Nat.cast_zero]
      have : 0 ≤ (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) := by
        have : (0 : ℝ) < ((b - a : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
        positivity
      linarith
    · push Not at hRL
      have hR_le : (R : ℚ) ≤ (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) := by
        by_cases hbn : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) < 0
        · have : R = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        · push Not at hbn; exact Nat.floor_le hbn
      have hL_ge : (a * (n : ℚ) - (d : ℚ)) / (c : ℚ) ≤ (L : ℚ) := Nat.le_ceil _
      have hq : ((R - L : ℕ) : ℚ) ≤ (b - a) / (c : ℚ) * (n : ℚ) + 1 := by
        rw [Nat.cast_sub hRL.le]
        have hdiff : (b * (n : ℚ) - (d : ℚ)) / (c : ℚ) - (a * (n : ℚ) - (d : ℚ)) / (c : ℚ) =
            (b - a) / (c : ℚ) * (n : ℚ) := by ring
        linarith
      exact_mod_cast hq
  have hreal : (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) ≤
      ∑ e ∈ Finset.Icc 1 E, (2 * (((R - L : ℕ) : ℝ) / ((p ^ e : ℕ) : ℝ) + 1)) := by
    have h1 : (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) ≤
        ((∑ e ∈ Finset.Icc 1 E, 2 * ((R - L) / p ^ e + 1) : ℕ) : ℝ) := by exact_mod_cast hfact_le
    refine le_trans h1 ?_
    push_cast
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hdiv : (((R - L) / p ^ e : ℕ) : ℝ) ≤ ((R - L : ℕ) : ℝ) / ((p ^ e : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos e))]
      exact_mod_cast Nat.div_mul_le_self (R - L) (p ^ e)
    rw [Nat.cast_pow] at hdiv
    linarith
  have hsum_eval : ∑ e ∈ Finset.Icc 1 E, (2 * (((R - L : ℕ) : ℝ) / ((p ^ e : ℕ) : ℝ) + 1)) =
      2 * ((R - L : ℕ) : ℝ) * (∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) +
        2 * (E : ℝ) := by
    have h1 : ∀ e ∈ Finset.Icc 1 E,
        2 * (((R - L : ℕ) : ℝ) / ((p ^ e : ℕ) : ℝ) + 1) =
          2 * ((R - L : ℕ) : ℝ) * ((1 : ℝ) / ((p ^ e : ℕ) : ℝ)) + 2 := fun e _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Nat.card_Icc]; ring
  rw [hsum_eval] at hreal
  have hgeom := geom_sum_inv_prime_pow_le (E := E) hp
  have hE_le : (E : ℝ) ≤ (Kpow : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) :=
    Nat.floor_le (by positivity)
  have h2_div : 2 / ((p : ℝ) - 1) ≤ 6 * (Real.log (n : ℝ) / Real.log (p : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have h2 : 2 / ((p : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hp1_pos]; linarith
    linarith
  have hterm1 : 2 * ((R - L : ℕ) : ℝ) * (∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      2 * ((((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) + 1) * (1 / ((p : ℝ) - 1)) :=
    mul_le_mul (by linarith) hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hsimp1 : 2 * ((((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) + 1) * (1 / ((p : ℝ) - 1)) =
      2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) / ((p : ℝ) - 1) + 2 / ((p : ℝ) - 1) := by ring
  have hsimp2 : ((2 * Kpow + 6 : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) =
      2 * ((Kpow : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ)) +
        6 * (Real.log (n : ℝ) / Real.log (p : ℝ)) := by push_cast; ring
  rw [hsimp1] at hterm1
  rw [hsimp2]
  linarith

end

end Papers.arxiv_2303_09204
