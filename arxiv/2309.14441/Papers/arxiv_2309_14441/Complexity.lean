module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14441.PrimesAHU
public import Papers.arxiv_2309_14441.WidthBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of `PrimesAHU` (Proposition 3, Theorem 2) and Non-Vacuity Witnesses

This module formalizes Section 3.2(iii), Proposition 3 (`prop:complexity_primes_draft`,
`main.tex:543-546`), and Theorem 2 (`main.tex:561-563`) of Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`), together with
unconditional non-vacuity witnesses for all three algorithms (`IdealAHU`, `OriginalAHU`,
`PrimesAHU`) and Assumption 1:

- **Divide-and-conquer product tree (`main.tex:537-539`)**:
  - `ssMulCost`: Schönhage–Strassen multiplication cost `M(x) = x * logPos x * logPos (logPos x)`.
  - `dcProdCost`: exact balanced binary divide-and-conquer product recurrence
    `T(m) = T(⌊m/2⌋) + T(⌈m/2⌉) + M(⌈m/2⌉ * b)`.
  - `dcProdCost_ssMul_not_isBigO_ssMul`: disproves the Master Theorem Case 3 claim `O(M(m b))` on
    `main.tex:539` for Schönhage–Strassen `M`, proving `T(2^k) ≥ (⌊k/2⌋ / 8) * M(2^k * b)` for all
    `k ≥ 8` and `b ≥ 1` (Master Theorem Case 2 introduces an extra `Θ(log m)` factor).
  - `dcProdCost_ssMul_le`: sharp upper bound `dcProdCost ssMulCost b m ≤ 3 * logPos m * M(m * b)`.
  - `dcProdCost_rpow_le`: contrast theorem proving Master Theorem Case 3 *does* hold for
    superlinear power costs `M(x) = x ^ α` (`α > 1`, e.g., Karatsuba or schoolbook).
- **Proposition 3 (`prop:complexity_primes_draft`, `main.tex:543-546`)**:
  - `prop_complexity_primes_draft_counterexample`: on the star family `starRootedGraph (2 ^ k)`,
    `primesAHUOneTreeCost` exceeds any constant multiple of the literal Proposition 3 bound
    (`prop3ClaimedBound`) for sufficiently large `k`.
  - `prop_complexity_primes_repaired`: sharp repaired bound valid for every finite rooted tree,
    incorporating the missing `logPos (max 1 (deg T))` divide-and-conquer depth factor.
  - `prop_complexity_primes_of_linear_dc`: conditional recovery of literal Proposition 3 whenever
    an integer product primitive achieves `O(M(m b))`.
- **Theorem 2 (`main.tex:561-563`)**:
  - `thm_primesAHU_linear`: proves `PrimesAHU` still runs in linear time `O_W(n)` under
    Assumption 1 (`BoundedLogSize W`, `1 ≤ W`), with explicit polynomial-in-`W` bound
    `primesAHUPairCost ≤ 180000 * W ^ 3 * logPos W * n` (the extra `log deg(T) ≤ W` factor absorbs
    into the word-size constant).
- **Concrete Non-Vacuity Witnesses**:
  - `nonvacuity_fig1_algorithms`: verifies all three algorithms (`idealAHU`, `originalAHU`,
    `primesAHU`) return `true` on Figure 1's 10-vertex trees (`fig1Left`, `fig1Right`), and verifies
    Assumption 1 (`BoundedLogSize 3`) holds on `fig1Left`.
  - `nonvacuity_nonisomorphic_fin4`: exhibits two 4-vertex trees (`starRootedGraph 3` and the
    4-vertex path `pathTree4`) on which all three algorithms return `false`.

## Main definitions

- `Papers.arxiv_2309_14441.ssMulCost`: Schönhage–Strassen cost `x * logPos x * logPos (logPos x)`.
- `Papers.arxiv_2309_14441.dcProdCost`: binary divide-and-conquer product recurrence.
- `Papers.arxiv_2309_14441.primesAHUOneTreeCost`, `Papers.arxiv_2309_14441.primesAHUPairCost`:
  cost model of Algorithm 2 (`PrimesAHU`).
- `Papers.arxiv_2309_14441.prop3ClaimedBound`: literal Proposition 3 expression (`main.tex:545`).

## Main results

- `Papers.arxiv_2309_14441.dcProdCost_ssMul_not_isBigO_ssMul`,
  `Papers.arxiv_2309_14441.dcProdCost_ssMul_le`,
  `Papers.arxiv_2309_14441.dcProdCost_rpow_le`: Master Theorem Case 2 vs Case 3 analysis.
- `Papers.arxiv_2309_14441.prop_complexity_primes_draft_counterexample`,
  `Papers.arxiv_2309_14441.prop_complexity_primes_repaired`,
  `Papers.arxiv_2309_14441.prop_complexity_primes_of_linear_dc`: Proposition 3 disproof & repair.
- `Papers.arxiv_2309_14441.thm_primesAHU_linear`: Theorem 2 (`O(n)` under Assumption 1).
- `Papers.arxiv_2309_14441.nonvacuity_fig1_algorithms`,
  `Papers.arxiv_2309_14441.nonvacuity_nonisomorphic_fin4`: unconditional non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph

/-! ### 1. Schönhage–Strassen Cost & Divide-and-Conquer Product Tree (`main.tex:537-539`) -/

section DivideAndConquer

/-- Schönhage–Strassen integer multiplication cost `M(x) = x * logPos x * logPos (logPos x)`
(`main.tex:537`), using `logPos` so it is nonnegative and monotone on `[0, ∞)`. -/
noncomputable def ssMulCost (x : ℝ) : ℝ :=
  x * logPos x * logPos (logPos x)

/-- `ssMulCost` is nonnegative on `x ≥ 0`. -/
theorem ssMulCost_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ssMulCost x := by
  unfold ssMulCost
  exact mul_nonneg (mul_nonneg hx (logPos_pos _).le) (logPos_pos _).le

/-- `ssMulCost` is monotone on `0 ≤ x ≤ y`. -/
theorem ssMulCost_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ssMulCost x ≤ ssMulCost y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa [ssMulCost] using ssMulCost_nonneg hxy
  · unfold ssMulCost
    have hl : logPos x ≤ logPos y := logPos_le_logPos hx_pos hxy
    have hll : logPos (logPos x) ≤ logPos (logPos y) := logPos_le_logPos (logPos_pos _) hl
    exact mul_le_mul (mul_le_mul hxy hl (logPos_pos _).le (by linarith)) hll
      (logPos_pos _).le (mul_nonneg (by linarith) (logPos_pos _).le)

/-- Superadditivity of `ssMulCost`: `M(x) + M(y) ≤ M(x + y)` for `x, y ≥ 0`. -/
theorem ssMulCost_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ssMulCost x + ssMulCost y ≤ ssMulCost (x + y) := by
  have hx_term : ssMulCost x ≤ x * logPos (x + y) * logPos (logPos (x + y)) := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [ssMulCost]
    · unfold ssMulCost
      have hl : logPos x ≤ logPos (x + y) := logPos_le_logPos hx_pos (by linarith)
      have hll : logPos (logPos x) ≤ logPos (logPos (x + y)) :=
        logPos_le_logPos (logPos_pos _) hl
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl hx) hll
        (logPos_pos _).le (mul_nonneg hx (logPos_pos _).le)
  have hy_term : ssMulCost y ≤ y * logPos (x + y) * logPos (logPos (x + y)) := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [ssMulCost]
    · unfold ssMulCost
      have hl : logPos y ≤ logPos (x + y) := logPos_le_logPos hy_pos (by linarith)
      have hll : logPos (logPos y) ≤ logPos (logPos (x + y)) :=
        logPos_le_logPos (logPos_pos _) hl
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl hy) hll
        (logPos_pos _).le (mul_nonneg hy (logPos_pos _).le)
  calc ssMulCost x + ssMulCost y
      ≤ x * logPos (x + y) * logPos (logPos (x + y)) +
        y * logPos (x + y) * logPos (logPos (x + y)) := add_le_add hx_term hy_term
    _ = ssMulCost (x + y) := by unfold ssMulCost; ring

/-- Exact balanced binary divide-and-conquer product tree cost for multiplying `m` numbers of `b`
bits using a primitive `M` (`main.tex:539`): `0` for `m ≤ 1`, and for `m ≥ 2`, recursively
multiplying `⌊m / 2⌋` and `⌈m / 2⌉` numbers and combining the two `≤ ⌈m / 2⌉ * b`-bit products. -/
noncomputable def dcProdCost (M : ℝ → ℝ) (b : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    let n := m + 2
    let l := n / 2
    let r := n - l
    dcProdCost M b l + dcProdCost M b r + M ((r : ℝ) * (b : ℝ))
termination_by m => m

/-- `dcProdCost` is `0` at `m = 0`. -/
@[simp]
theorem dcProdCost_zero (M : ℝ → ℝ) (b : ℕ) : dcProdCost M b 0 = 0 := by
  simp [dcProdCost]

/-- `dcProdCost` is `0` at `m = 1`. -/
@[simp]
theorem dcProdCost_one (M : ℝ → ℝ) (b : ℕ) : dcProdCost M b 1 = 0 := by
  simp [dcProdCost]

/-- `dcProdCost M b m` is nonnegative whenever `M` is nonnegative on `[0, ∞)`. -/
theorem dcProdCost_nonneg {M : ℝ → ℝ} (hM : ∀ x ≥ 0, 0 ≤ M x) (b m : ℕ) :
    0 ≤ dcProdCost M b m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [dcProdCost]
      have hl := ih ((k + 2) / 2) (by omega)
      have hr := ih (k + 2 - (k + 2) / 2) (by omega)
      have hm := hM (((k + 2 - (k + 2) / 2 : ℕ) : ℝ) * (b : ℝ)) (by positivity)
      linarith

/-- Exact power-of-two recurrence: `T(2^{k+1}) = 2 * T(2^k) + M(2^k * b)`. -/
theorem dcProdCost_two_pow_succ (M : ℝ → ℝ) (b k : ℕ) :
    dcProdCost M b (2 ^ (k + 1)) =
      2 * dcProdCost M b (2 ^ k) + M (((2 : ℝ) ^ k) * (b : ℝ)) := by
  have hge2 : 2 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge2
  rw [hm, dcProdCost]
  have hdiv : (m + 2) / 2 = 2 ^ k := by rw [← hm, pow_succ]; omega
  have hsub : m + 2 - 2 ^ k = 2 ^ k := by rw [← hm, pow_succ]; omega
  rw [hdiv, hsub]
  push_cast
  ring

/-- Exact closed-form level sum at powers of two:
`dcProdCost M b (2 ^ k) = ∑ i ∈ range k, 2 ^ (k - 1 - i) * M (2 ^ i * b)`. -/
theorem dcProdCost_two_pow_eq_sum (M : ℝ → ℝ) (b k : ℕ) :
    dcProdCost M b (2 ^ k) =
      ∑ i ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - i) * M (((2 : ℝ) ^ i) * (b : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dcProdCost_two_pow_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    have htop : (2 : ℝ) ^ (k + 1 - 1 - k) * M (((2 : ℝ) ^ k) * (b : ℝ)) =
        M (((2 : ℝ) ^ k) * (b : ℝ)) := by simp
    rw [htop]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- **Sharp Upper Bound on `dcProdCost` for Schönhage–Strassen**:
for all `m, b : ℕ`, `dcProdCost ssMulCost b m ≤ (Nat.clog 2 m : ℝ) * ssMulCost (m * b)`. -/
theorem dcProdCost_ssMul_le_clog (b m : ℕ) :
    dcProdCost ssMulCost b m ≤ (Nat.clog 2 m : ℝ) * ssMulCost ((m : ℝ) * (b : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [dcProdCost]
      set n := k + 2
      set l := n / 2
      set r := n - l
      have hlr : l + r = n := by omega
      have hl_lt : l < n := by omega
      have hr_lt : r < n := by omega
      have hl_le_r : l ≤ r := by omega
      have hclog_lr : Nat.clog 2 l ≤ Nat.clog 2 r := Nat.clog_mono_right 2 hl_le_r
      have hclog_r : Nat.clog 2 r + 1 ≤ Nat.clog 2 n := by
        have hpos : 1 ≤ Nat.clog 2 n := by
          have : 1 < n := by omega
          exact Nat.clog_pos (by norm_num) this
        have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
        have hr_pow : r ≤ 2 ^ (Nat.clog 2 n - 1) := by
          have h2 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          omega
        have := Nat.clog_le_of_le_pow (b := 2) hr_pow
        omega
      have ihl := ih l hl_lt
      have ihr := ih r hr_lt
      have hadd := ssMulCost_add_le (x := (l : ℝ) * (b : ℝ)) (y := (r : ℝ) * (b : ℝ))
        (by positivity) (by positivity)
      have hsum_arg : (l : ℝ) * (b : ℝ) + (r : ℝ) * (b : ℝ) = (n : ℝ) * (b : ℝ) := by
        have hlrR : (l : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hlr
        rw [← add_mul, hlrR]
      rw [hsum_arg] at hadd
      have hr_mono : ssMulCost ((r : ℝ) * (b : ℝ)) ≤ ssMulCost ((n : ℝ) * (b : ℝ)) :=
        ssMulCost_mono (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ n)) (Nat.cast_nonneg b))
      have hcl_R : (Nat.clog 2 l : ℝ) ≤ (Nat.clog 2 r : ℝ) := by exact_mod_cast hclog_lr
      have hcr_R : (Nat.clog 2 r : ℝ) + 1 ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hclog_r
      have h1 : (Nat.clog 2 l : ℝ) * ssMulCost ((l : ℝ) * (b : ℝ)) ≤
          (Nat.clog 2 r : ℝ) * ssMulCost ((l : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_right hcl_R (ssMulCost_nonneg (by positivity))
      calc dcProdCost ssMulCost b l + dcProdCost ssMulCost b r + ssMulCost ((r : ℝ) * (b : ℝ))
          ≤ (Nat.clog 2 l : ℝ) * ssMulCost ((l : ℝ) * (b : ℝ)) +
            (Nat.clog 2 r : ℝ) * ssMulCost ((r : ℝ) * (b : ℝ)) +
            ssMulCost ((n : ℝ) * (b : ℝ)) := by linarith
        _ ≤ (Nat.clog 2 r : ℝ) * (ssMulCost ((l : ℝ) * (b : ℝ)) + ssMulCost ((r : ℝ) * (b : ℝ))) +
            ssMulCost ((n : ℝ) * (b : ℝ)) := by linarith
        _ ≤ (Nat.clog 2 r : ℝ) * ssMulCost ((n : ℝ) * (b : ℝ)) +
            ssMulCost ((n : ℝ) * (b : ℝ)) := by
            gcongr
        _ = ((Nat.clog 2 r : ℝ) + 1) * ssMulCost ((n : ℝ) * (b : ℝ)) := by ring
        _ ≤ (Nat.clog 2 n : ℝ) * ssMulCost ((n : ℝ) * (b : ℝ)) :=
            mul_le_mul_of_nonneg_right hcr_R (ssMulCost_nonneg (by positivity))

/-- Helper bound: `Nat.clog 2 m ≤ 3 * logPos m` for all `m : ℕ`. -/
theorem clog_two_le_three_mul_logPos (m : ℕ) : (Nat.clog 2 m : ℝ) ≤ 3 * logPos (m : ℝ) := by
  have hle : Nat.clog 2 m ≤ bitLen m := by
    rw [bitLen_eq]
    rcases lt_or_ge m 2 with hlt | hge
    · interval_cases m <;> simp
    · have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      exact Nat.clog_le_of_le_pow h1.le
  have h1 : (Nat.clog 2 m : ℝ) ≤ (bitLen m : ℝ) := by exact_mod_cast hle
  exact h1.trans (bitLen_le_three_mul_logPos m)

/-- **Sharp Upper Bound on `dcProdCost` for Schönhage–Strassen (in `logPos` form)**:
for all `m, b : ℕ`, `dcProdCost ssMulCost b m ≤ 3 * logPos m * ssMulCost (m * b)`. -/
theorem dcProdCost_ssMul_le (b m : ℕ) :
    dcProdCost ssMulCost b m ≤ 3 * logPos (m : ℝ) * ssMulCost ((m : ℝ) * (b : ℝ)) :=
  (dcProdCost_ssMul_le_clog b m).trans
    (mul_le_mul_of_nonneg_right (clog_two_le_three_mul_logPos m) (ssMulCost_nonneg (by positivity)))

/-- **Explicit Master Theorem Case 2 Lower Bound for Schönhage–Strassen (`main.tex:539`)**:
For every `k ≥ 8` and `b ≥ 1`, multiplying `2^k` `b`-bit integers via a balanced binary product
tree costs at least `((k / 2 : ℕ) / 8) * ssMulCost (2^k * b)`. -/
theorem dcProdCost_ssMul_two_pow_ge {k b : ℕ} (hk : 8 ≤ k) (hb : 1 ≤ b) :
    ((k / 2 : ℕ) : ℝ) / 8 * ssMulCost (((2 : ℝ) ^ k) * (b : ℝ)) ≤
      dcProdCost ssMulCost b (2 ^ k) := by
  rw [dcProdCost_two_pow_eq_sum]
  set X : ℝ := ((2 : ℝ) ^ k) * (b : ℝ)
  have hX_ge : (256 : ℝ) ≤ X := by
    have h2 : (256 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    dsimp only [X]
    nlinarith
  have hlogX_ge4 : (4 : ℝ) ≤ Real.log X := by
    have h1 : Real.log (256 : ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) hX_ge
    have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 := Real.log_two_gt_d9
    linarith
  have hlogPosX_eq : logPos X = Real.log X := by
    rw [logPos_eq_max, max_eq_right (by linarith)]
  have htop_sub : Finset.Ico ((k + 1) / 2) k ⊆ Finset.range k := by
    intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; exact hi.2
  have hsum_ge : ∑ i ∈ Finset.Ico ((k + 1) / 2) k,
        (2 : ℝ) ^ (k - 1 - i) * ssMulCost (((2 : ℝ) ^ i) * (b : ℝ)) ≤
      ∑ i ∈ Finset.range k,
        (2 : ℝ) ^ (k - 1 - i) * ssMulCost (((2 : ℝ) ^ i) * (b : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg htop_sub fun i _ _ ↦
      mul_nonneg (by positivity) (ssMulCost_nonneg (by positivity))
  have hterm : ∀ i ∈ Finset.Ico ((k + 1) / 2) k,
      (1 / 8 : ℝ) * ssMulCost X ≤
        (2 : ℝ) ^ (k - 1 - i) * ssMulCost (((2 : ℝ) ^ i) * (b : ℝ)) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    set Y : ℝ := ((2 : ℝ) ^ i) * (b : ℝ)
    have hY_pos : 0 < Y := by dsimp only [Y]; positivity
    have hY_sq : X ≤ Y ^ 2 := by
      have h2 : 2 ^ k ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2R : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ i) ^ 2 := by
        rw [← pow_mul, mul_comm i 2]
        exact_mod_cast h2
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      dsimp only [X, Y]
      rw [mul_pow]
      nlinarith [sq_nonneg ((2 : ℝ) ^ i)]
    have hlogY_ge : logPos X / 2 ≤ logPos Y := by
      have h1 := Real.log_le_log (by linarith) hY_sq
      rw [Real.log_pow] at h1
      norm_num at h1
      rw [hlogPosX_eq]
      exact le_trans (by linarith) (log_le_logPos Y)
    have hllY_ge : logPos (logPos X) / 2 ≤ logPos (logPos Y) := by
      have hhalf_sq : logPos X ≤ (logPos X / 2) ^ 2 := by
        rw [hlogPosX_eq]
        nlinarith
      have h1 := Real.log_le_log (logPos_pos X) hhalf_sq
      rw [Real.log_pow] at h1
      norm_num at h1
      have h2 : logPos (logPos X) / 2 ≤ logPos (logPos X / 2) := by
        rw [logPos_eq_max (logPos X), logPos_eq_max (logPos X / 2)]
        have hle1 : (1 : ℝ) / 2 ≤ 1 := by norm_num
        rcases le_total 1 (Real.log (logPos X)) with hge | hlt
        · rw [max_eq_right hge]
          exact le_trans (by linarith) (le_max_right _ _)
        · rw [max_eq_left hlt]
          exact le_trans hle1 (le_max_left _ _)
      exact h2.trans (logPos_le_logPos (by linarith [one_le_logPos X]) hlogY_ge)
    have hpow_mul : (2 : ℝ) ^ (k - 1 - i) * Y = X / 2 := by
      dsimp only [X, Y]
      have hadd : (k - 1 - i) + i + 1 = k := by omega
      calc (2 : ℝ) ^ (k - 1 - i) * ((2 : ℝ) ^ i * (b : ℝ))
          = ((2 : ℝ) ^ (k - 1 - i) * (2 : ℝ) ^ i) * (b : ℝ) := by ring
        _ = (2 : ℝ) ^ ((k - 1 - i) + i) * (b : ℝ) := by rw [← pow_add]
        _ = ((2 : ℝ) ^ k / 2) * (b : ℝ) := by
            have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1 - i) + i) * 2 := by
              rw [← pow_succ, hadd]
            have hdiv : (2 : ℝ) ^ ((k - 1 - i) + i) = (2 : ℝ) ^ k / 2 := by linarith
            rw [hdiv]
        _ = (2 : ℝ) ^ k * (b : ℝ) / 2 := by ring
    calc (1 / 8 : ℝ) * ssMulCost X
        = (X / 2) * (logPos X / 2) * (logPos (logPos X) / 2) := by unfold ssMulCost; ring
      _ ≤ (X / 2) * logPos Y * logPos (logPos Y) := by
          have h1 : (X / 2) * (logPos X / 2) ≤ (X / 2) * logPos Y :=
            mul_le_mul_of_nonneg_left hlogY_ge (by linarith)
          exact mul_le_mul h1 hllY_ge (div_nonneg (logPos_pos _).le (by norm_num))
            (mul_nonneg (by linarith) (logPos_pos _).le)
      _ = (2 : ℝ) ^ (k - 1 - i) * ssMulCost Y := by
          unfold ssMulCost
          rw [← hpow_mul]
          ring
  have hcard : (Finset.Ico ((k + 1) / 2) k).card = k / 2 := by
    rw [Nat.card_Ico]; omega
  calc ((k / 2 : ℕ) : ℝ) / 8 * ssMulCost X
      = ∑ _i ∈ Finset.Ico ((k + 1) / 2) k, ((1 / 8 : ℝ) * ssMulCost X) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ Finset.Ico ((k + 1) / 2) k,
          (2 : ℝ) ^ (k - 1 - i) * ssMulCost (((2 : ℝ) ^ i) * (b : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.range k,
          (2 : ℝ) ^ (k - 1 - i) * ssMulCost (((2 : ℝ) ^ i) * (b : ℝ)) := hsum_ge

/-- **Disproof of `main.tex:539` (`O(M(m b))` for Schönhage–Strassen)**:
For any fixed bit-width `b ≥ 1` and any constant `C : ℝ`, there exists `m = 2^k` such that
`C * ssMulCost (m * b) < dcProdCost ssMulCost b m`. -/
theorem dcProdCost_ssMul_not_isBigO_ssMul {b : ℕ} (hb : 1 ≤ b) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * ssMulCost ((m : ℝ) * (b : ℝ)) < dcProdCost ssMulCost b m := by
  set k := max 8 (2 * (Nat.ceil (8 * max C 1) + 1))
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by norm_num), ?_⟩
  have hk8 : 8 ≤ k := le_max_left _ _
  have hge := dcProdCost_ssMul_two_pow_ge hk8 hb
  have hpos : 0 < ssMulCost (((2 : ℝ) ^ k) * (b : ℝ)) := by
    unfold ssMulCost
    have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    exact mul_pos (mul_pos (by positivity) (logPos_pos _)) (logPos_pos _)
  have hC_lt : C < ((k / 2 : ℕ) : ℝ) / 8 := by
    have hkd : Nat.ceil (8 * max C 1) + 1 ≤ k / 2 := by
      have : 2 * (Nat.ceil (8 * max C 1) + 1) ≤ k := le_max_right _ _
      omega
    have h1 : 8 * max C 1 + 1 ≤ ((k / 2 : ℕ) : ℝ) := by
      have hceil : 8 * max C 1 ≤ (Nat.ceil (8 * max C 1) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (8 * max C 1) + 1 : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hkd
      push_cast at h2
      linarith
    have hmax : C ≤ max C 1 := le_max_left _ _
    linarith
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hcast]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hC_lt hpos) hge

/-- **Contrast Theorem (Master Theorem Case 3 for `M(x) = x ^ α`, `α > 1`)**:
When integer multiplication has strictly superlinear polynomial cost `M(x) = x ^ α` with `α > 1`
(e.g., schoolbook `α = 2` or Karatsuba `α ≈ 1.585`), the divide-and-conquer product of `2^k`
`b`-bit integers genuinely satisfies `dcProdCost ≤ (1 / (2^α - 2)) * (2^k * b)^α = O(M(m b))`. -/
theorem dcProdCost_rpow_le {α : ℝ} (hα : 1 < α) (b k : ℕ) :
    dcProdCost (fun x ↦ x ^ α) b (2 ^ k) ≤
      (1 / ((2 : ℝ) ^ α - 2)) * (((2 : ℝ) ^ k) * (b : ℝ)) ^ α := by
  rw [dcProdCost_two_pow_eq_sum]
  have h2α_gt : (2 : ℝ) < (2 : ℝ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 2 := by linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hzero : (0 : ℝ) ^ α = 0 := Real.zero_rpow (by linarith)
    simp [hzero]
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    set r : ℝ := (2 : ℝ) ^ (1 - α)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : r < 1 := by
      dsimp only [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ i ∈ Finset.range k,
        (2 : ℝ) ^ (k - 1 - i) * (((2 : ℝ) ^ i) * (b : ℝ)) ^ α =
          (((2 : ℝ) ^ k) * (b : ℝ)) ^ α * ((2 : ℝ) ^ α)⁻¹ * r ^ (k - 1 - i) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [Real.mul_rpow (by positivity) hb_pos.le, Real.mul_rpow (by positivity) hb_pos.le]
      have hpow2 : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ α = (2 : ℝ) ^ ((m : ℝ) * α) := fun m ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hpow2 i, hpow2 k]
      have hr_pow : r ^ (k - 1 - i) = (2 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) * (1 - α)) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [hr_pow, ← Real.rpow_natCast (2 : ℝ) (k - 1 - i), ← Real.rpow_neg (by norm_num)]
      have hcast_eq : ((k - 1 - i : ℕ) : ℝ) + (i : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (by omega : (k - 1 - i) + i + 1 = k)
      have hexp :
          ((k - 1 - i : ℕ) : ℝ) + (i : ℝ) * α =
            (k : ℝ) * α + (-α) + ((k - 1 - i : ℕ) : ℝ) * (1 - α) := by
        rw [← hcast_eq]; ring
      calc (2 : ℝ) ^ ((k - 1 - i : ℕ) : ℝ) * ((2 : ℝ) ^ ((i : ℝ) * α) * (b : ℝ) ^ α)
          = (2 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) + (i : ℝ) * α) * (b : ℝ) ^ α := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ ((k : ℝ) * α + (-α) + ((k - 1 - i : ℕ) : ℝ) * (1 - α)) * (b : ℝ) ^ α := by
            rw [hexp]
        _ = ((2 : ℝ) ^ ((k : ℝ) * α) * (b : ℝ) ^ α) * (2 : ℝ) ^ (-α) *
              (2 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) * (1 - α)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrev : ∑ i ∈ Finset.range k, r ^ (k - 1 - i) = ∑ j ∈ Finset.range k, r ^ j := by
      refine Finset.sum_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    have hgeom : ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt.ne]
      have h1 : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
      have h2 : 0 < 1 - r := by linarith
      rw [show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith) h2.le
    have hcoeff : ((2 : ℝ) ^ α)⁻¹ * (1 / (1 - r)) = 1 / ((2 : ℝ) ^ α - 2) := by
      have hr_mul : (2 : ℝ) ^ α * r = 2 := by
        dsimp only [r]
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have h1r : (2 : ℝ) ^ α * (1 - r) = (2 : ℝ) ^ α - 2 := by linarith
      rw [inv_eq_one_div, one_div_mul_one_div, h1r]
    calc (((2 : ℝ) ^ k) * (b : ℝ)) ^ α * ((2 : ℝ) ^ α)⁻¹ * ∑ j ∈ Finset.range k, r ^ j
        ≤ (((2 : ℝ) ^ k) * (b : ℝ)) ^ α * ((2 : ℝ) ^ α)⁻¹ * (1 / (1 - r)) := by
          gcongr
      _ = (1 / ((2 : ℝ) ^ α - 2)) * (((2 : ℝ) ^ k) * (b : ℝ)) ^ α := by
          rw [mul_assoc, hcoeff, mul_comm]

end DivideAndConquer

/-! ### 2. Proposition 3 (`prop:complexity_primes_draft`, `main.tex:543-546`) & Theorem 2 -/

section PrimesAHUComplexity

/-- Exact bit-operation cost model of Algorithm 2 (`PrimesAHU`) on a single tree `(T, o)`
(`main.tex:548-553`):
- segmented sieve up to `max 16 (2 * p_{W(T) + 1})` (the exact sieve bound proved in
  `primesAHURun_self_prime_bound`);
- at every level `d ∈ [0, D(T)]`, per-node balanced divide-and-conquer product of `deg(u)` primes
  of bit-length `bitLen (p_{W(T) + 1})` plus `O(1)` FKS perfect-hash lookup/insert, and
  `#T^d` level pigeonhole-sort comparison. -/
noncomputable def primesAHUOneTreeCost {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : ℝ :=
  sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) +
  ∑ d ∈ Finset.range (treeDepth hT o + 1),
    ((∑ u ∈ levelSet hT o d,
      (dcProdCost ssMulCost (bitLen (nthPrimeOne (treeWidth hT o + 1))) (nodeDeg hT o u) + 1)) +
     ((levelSet hT o d).card : ℝ))

/-- Exact two-tree bit-operation cost of Algorithm 2 (`PrimesAHU`, `main.tex:419-436`). -/
noncomputable def primesAHUPairCost {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : ℝ :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then
    (Fintype.card V₁ + Fintype.card V₂ : ℝ)
  else
    primesAHUOneTreeCost hT₁ o₁ + primesAHUOneTreeCost hT₂ o₂

/-- Literal expression claimed in Proposition 3 (`prop:complexity_primes_draft`, `main.tex:545`),
guarded via `logPos`. -/
noncomputable def prop3ClaimedBound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : ℝ :=
  let n : ℝ := (Fintype.card V : ℝ)
  let lp : ℝ := logPos (nthPrimeOne (treeWidth hT o) : ℝ)
  let d : ℝ := (treeDeg hT o : ℝ)
  n * lp * logPos (d * lp) * logPos (logPos (d * lp)) + n * logPos (logPos n)

/-- **Counterexample to Literal Proposition 3 (`prop:complexity_primes_draft`,
`main.tex:543-546`)**:
On the family of star trees `starRootedGraph (2 ^ k)` (`#T = 2^k + 1`, `deg(T) = 2^k`, `W(T) = 1`),
`primesAHUOneTreeCost` exceeds `C * prop3ClaimedBound` for every constant `C : ℝ` and sufficiently
large `k`, because the balanced divide-and-conquer product at the root costs `Θ(k * M(2^k))`
(Master Theorem Case 2), exceeding Proposition 3's claimed `O(M(2^k))` by a factor `Θ(k) → ∞`. -/
theorem prop_complexity_primes_draft_counterexample (C : ℝ) :
    ∃ k : ℕ,
      C * prop3ClaimedBound (isTree_starRootedGraph (2 ^ k)) none <
        primesAHUOneTreeCost (isTree_starRootedGraph (2 ^ k)) none := by
  set k := max 8 (2 * (Nat.ceil (32 * max C 1) + 1))
  refine ⟨k, ?_⟩
  have hk8 : 8 ≤ k := le_max_left _ _
  set hT := isTree_starRootedGraph (2 ^ k)
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hdeg : treeDeg hT none = 2 ^ k := treeDeg_starRootedGraph (2 ^ k)
  have hw : treeWidth hT none = 1 := treeWidth_starRootedGraph (2 ^ k)
  have hdep : treeDepth hT none = 1 := treeDepth_starRootedGraph h2k_pos
  have hcard : Fintype.card (Option (Fin (2 ^ k))) = 2 ^ k + 1 := by simp
  have hbit : bitLen (nthPrimeOne (treeWidth hT none + 1)) = 2 := by
    rw [hw, nthPrimeOne_two, bitLen_eq]
    have hlog : Nat.log 2 3 = 1 := by decide
    omega
  have hdeg_root : nodeDeg hT none none = 2 ^ k := by
    have hle := nodeDeg_le_treeDeg hT none none
    have hge : 2 ^ k ≤ nodeDeg hT none none := by
      rw [nodeDeg_eq_card_childrenFinset]
      have hsub : Finset.univ.image (Option.some : Fin (2 ^ k) → Option (Fin (2 ^ k))) ⊆
          childrenFinset hT none none := by
        intro v hv
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨i, rfl⟩
        rw [mem_childrenFinset_iff, isChild_starRootedGraph_none]
        exact Option.some_ne_none i
      calc 2 ^ k = (Finset.univ.image (Option.some : Fin (2 ^ k) → Option (Fin (2 ^ k)))).card := by
            rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_fin]
        _ ≤ (childrenFinset hT none none).card := Finset.card_le_card hsub
    omega
  -- Lower bound `primesAHUOneTreeCost` by the single divide-and-conquer product at the root.
  have hcost_ge : dcProdCost ssMulCost 2 (2 ^ k) ≤ primesAHUOneTreeCost hT none := by
    unfold primesAHUOneTreeCost
    have hsieve : 0 ≤ sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT none + 1))) :=
      sieveCost_nonneg _
    have hd_mem : 1 ∈ Finset.range (treeDepth hT none + 1) := by rw [hdep]; simp
    have hsum_nonneg : ∀ d ∈ Finset.range (treeDepth hT none + 1),
        0 ≤ (∑ u ∈ levelSet hT none d,
              (dcProdCost ssMulCost (bitLen (nthPrimeOne (treeWidth hT none + 1)))
                (nodeDeg hT none u) + 1)) +
            ((levelSet hT none d).card : ℝ) := fun d _ ↦
      add_nonneg (Finset.sum_nonneg fun u _ ↦
        add_nonneg (dcProdCost_nonneg (fun _ hx ↦ ssMulCost_nonneg hx) _ _) zero_le_one)
        (Nat.cast_nonneg _)
    have h1 := Finset.single_le_sum hsum_nonneg hd_mem
    have hroot_mem : none ∈ levelSet hT none 1 := by
      rw [mem_levelSet_iff, nodeLevel_root, hdep]
    have h2 : dcProdCost ssMulCost 2 (2 ^ k) ≤
        ∑ u ∈ levelSet hT none 1,
          (dcProdCost ssMulCost (bitLen (nthPrimeOne (treeWidth hT none + 1)))
            (nodeDeg hT none u) + 1) := by
      have hu := Finset.single_le_sum
        (f := fun u ↦ dcProdCost ssMulCost (bitLen (nthPrimeOne (treeWidth hT none + 1)))
          (nodeDeg hT none u) + 1)
        (fun u _ ↦ add_nonneg (dcProdCost_nonneg (fun _ hx ↦ ssMulCost_nonneg hx) _ _) zero_le_one)
        hroot_mem
      have hlhs : dcProdCost ssMulCost (bitLen (nthPrimeOne (treeWidth hT none + 1)))
          (nodeDeg hT none none) = dcProdCost ssMulCost 2 (2 ^ k) := by
        rw [hbit, hdeg_root]
      linarith
    have hcard_nonneg : (0 : ℝ) ≤ ((levelSet hT none 1).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hdc_ge := dcProdCost_ssMul_two_pow_ge (b := 2) hk8 (by norm_num)
  -- Upper bound `prop3ClaimedBound ≤ 4 * ssMulCost (2^k * 2)`.
  have hclaimed_le : prop3ClaimedBound hT none ≤ 4 * ssMulCost (((2 : ℝ) ^ k) * (2 : ℝ)) := by
    unfold prop3ClaimedBound
    dsimp only
    rw [hcard, hw, nthPrimeOne_one, hdeg]
    have hlp : logPos ((2 : ℕ) : ℝ) = 1 := by
      rw [logPos_eq_max, max_eq_left]
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    rw [hlp, mul_one, mul_one]
    set M := ((2 : ℝ) ^ k) * (2 : ℝ)
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_pos
    have hcast_n : ((2 ^ k + 1 : ℕ) : ℝ) ≤ M := by
      push_cast; dsimp only [M]; linarith
    have hcast_d : ((2 ^ k : ℕ) : ℝ) ≤ M := by
      push_cast; dsimp only [M]; linarith
    have hterm1 : ((2 ^ k + 1 : ℕ) : ℝ) * logPos ((2 ^ k : ℕ) : ℝ) *
        logPos (logPos ((2 ^ k : ℕ) : ℝ)) ≤ ssMulCost M := by
      unfold ssMulCost
      have hl : logPos ((2 ^ k : ℕ) : ℝ) ≤ logPos M :=
        logPos_le_logPos (by positivity) hcast_d
      have hll : logPos (logPos ((2 ^ k : ℕ) : ℝ)) ≤ logPos (logPos M) :=
        logPos_le_logPos (logPos_pos _) hl
      exact mul_le_mul (mul_le_mul hcast_n hl (logPos_pos _).le (by positivity)) hll
        (logPos_pos _).le (mul_nonneg (by positivity) (logPos_pos _).le)
    have hterm2 : ((2 ^ k + 1 : ℕ) : ℝ) * logPos (logPos ((2 ^ k + 1 : ℕ) : ℝ)) ≤
        ssMulCost M := by
      unfold ssMulCost
      have hl : logPos ((2 ^ k + 1 : ℕ) : ℝ) ≤ logPos M :=
        logPos_le_logPos (by positivity) hcast_n
      have hll : logPos (logPos ((2 ^ k + 1 : ℕ) : ℝ)) ≤ logPos (logPos M) :=
        logPos_le_logPos (logPos_pos _) hl
      have h1 : ((2 ^ k + 1 : ℕ) : ℝ) ≤ M * logPos M := by
        calc ((2 ^ k + 1 : ℕ) : ℝ) ≤ M := hcast_n
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * logPos M := mul_le_mul_of_nonneg_left (one_le_logPos M) (by positivity)
      exact mul_le_mul h1 hll (logPos_pos _).le (mul_nonneg (by positivity) (logPos_pos _).le)
    linarith [ssMulCost_nonneg (x := M) (by positivity)]
  have hclaimed_nonneg : 0 ≤ prop3ClaimedBound hT none := by
    unfold prop3ClaimedBound; dsimp only
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (logPos_pos _).le)
        (logPos_pos _).le) (logPos_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (logPos_pos _).le)
  have hss_pos : 0 < ssMulCost (((2 : ℝ) ^ k) * (2 : ℝ)) := by
    unfold ssMulCost
    exact mul_pos (mul_pos (by positivity) (logPos_pos _)) (logPos_pos _)
  have hC_bound : 4 * max C 1 < ((k / 2 : ℕ) : ℝ) / 8 := by
    have hkd : Nat.ceil (32 * max C 1) + 1 ≤ k / 2 := by
      have : 2 * (Nat.ceil (32 * max C 1) + 1) ≤ k := le_max_right _ _
      omega
    have hceil : 32 * max C 1 ≤ (Nat.ceil (32 * max C 1) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (32 * max C 1) + 1 : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hkd
    push_cast at h2
    linarith
  have hC_le : C * prop3ClaimedBound hT none ≤ max C 1 * prop3ClaimedBound hT none :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) hclaimed_nonneg
  have hstep1 : max C 1 * prop3ClaimedBound hT none ≤
      (4 * max C 1) * ssMulCost (((2 : ℝ) ^ k) * (2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hclaimed_le (le_trans zero_le_one (le_max_right C 1))
    linarith
  have hstep2 : (4 * max C 1) * ssMulCost (((2 : ℝ) ^ k) * (2 : ℝ)) <
      ((k / 2 : ℕ) : ℝ) / 8 * ssMulCost (((2 : ℝ) ^ k) * (2 : ℝ)) :=
    mul_lt_mul_of_pos_right hC_bound hss_pos
  have h2cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2cast] at hdc_ge
  linarith

/-- Helper: `logPos (3 * x) ≤ 3 * logPos x` for `x ≥ 1`. -/
private theorem logPos_three_mul_le {x : ℝ} (hx : 1 ≤ x) :
    logPos (3 * x) ≤ 3 * logPos x := by
  have h1 := logPos_mul_le (x := 3) (y := x) (by norm_num) (by linarith)
  have hlog3 : logPos (3 : ℝ) ≤ 2 := by
    rw [logPos_eq_max]
    refine max_le (by norm_num) ?_
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h := Real.log_le_log (by norm_num) h3
    rw [Real.log_pow] at h
    have hlog2 := Real.log_two_lt_d9
    norm_num at h
    linarith
  linarith [one_le_logPos x]

/-- Helper: sum of `nodeDeg` over all levels equals `#V - 1`. -/
private theorem sum_levels_nodeDeg_real {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∑ d ∈ Finset.range (treeDepth hT o + 1),
        ∑ u ∈ levelSet hT o d, (nodeDeg hT o u : ℝ) ≤ (Fintype.card V : ℝ) := by
  classical
  have hpart : (Finset.range (treeDepth hT o + 1)).biUnion (levelSet hT o) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelSet_iff, Finset.mem_univ, iff_true]
    exact ⟨nodeLevel hT o u, Nat.lt_succ_of_le (nodeLevel_le_treeDepth hT o u), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (treeDepth hT o + 1))) (levelSet hT o) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne (((mem_levelSet_iff ..).mp hu₁).symm.trans ((mem_levelSet_iff ..).mp hu₂))
  have hnat : ∑ d ∈ Finset.range (treeDepth hT o + 1),
      ∑ u ∈ levelSet hT o d, nodeDeg hT o u = Fintype.card V - 1 := by
    rw [← Finset.sum_biUnion hdisj, hpart, sum_nodeDeg hT o]
  have hle : ∑ d ∈ Finset.range (treeDepth hT o + 1),
      ∑ u ∈ levelSet hT o d, nodeDeg hT o u ≤ Fintype.card V := by omega
  exact_mod_cast hle

/-- Helper: `logPos 7 ≤ 2` (since `7 < e^2`). -/
private theorem logPos_seven_le_two : logPos (7 : ℝ) ≤ 2 := by
  rw [logPos_eq_max]
  refine max_le (by norm_num) ?_
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [h2]
    nlinarith [Real.exp_one_gt_d9]
  have hlog := Real.log_le_log (by norm_num) h7
  simpa using hlog

/-- Helper: the prime-sieve cost for `PrimesAHU` on `(T, o)` is at most
`768 * (#V * logPos (logPos #V))`. -/
private theorem sieveCost_treeWidth_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) ≤
      768 * ((Fintype.card V : ℝ) * logPos (logPos (Fintype.card V : ℝ))) := by
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  have hp_le := (nthPrimeOne_treeWidth_le_card hT o).2
  have hmax_le : max 16 (2 * nthPrimeOne (treeWidth hT o + 1)) ≤ 256 * Fintype.card V :=
    max_le (by omega) (by omega)
  have h1 : sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) ≤
      sieveCost (256 * Fintype.card V) := sieveCost_mono hmax_le
  have hlog256 : logPos (256 : ℝ) ≤ 6 := by
    rw [logPos_eq_max]
    refine max_le (by norm_num) ?_
    have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hlog_mul : logPos (256 * (Fintype.card V : ℝ)) ≤ 7 * logPos (Fintype.card V : ℝ) := by
    have := logPos_mul_le (x := 256) (y := (Fintype.card V : ℝ)) (by norm_num) (by linarith)
    linarith [one_le_logPos (Fintype.card V : ℝ)]
  have hll_le : logPos (logPos (256 * (Fintype.card V : ℝ))) ≤
      3 * logPos (logPos (Fintype.card V : ℝ)) := by
    have ha : logPos (logPos (256 * (Fintype.card V : ℝ))) ≤
        logPos (7 * logPos (Fintype.card V : ℝ)) :=
      logPos_le_logPos (logPos_pos _) hlog_mul
    have hb := logPos_mul_le (x := 7) (y := logPos (Fintype.card V : ℝ))
      (by norm_num) (logPos_pos _)
    linarith [logPos_seven_le_two, one_le_logPos (logPos (Fintype.card V : ℝ))]
  have h1_rhs : sieveCost (256 * Fintype.card V) =
      256 * (Fintype.card V : ℝ) * logPos (logPos (256 * (Fintype.card V : ℝ))) := by
    rw [sieveCost_eq, Nat.cast_mul, Nat.cast_ofNat]
  calc sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1)))
      ≤ 256 * (Fintype.card V : ℝ) * logPos (logPos (256 * (Fintype.card V : ℝ))) :=
        h1.trans_eq h1_rhs
    _ ≤ (256 * (Fintype.card V : ℝ)) * (3 * logPos (logPos (Fintype.card V : ℝ))) :=
        mul_le_mul_of_nonneg_left hll_le (by positivity)
    _ = 768 * ((Fintype.card V : ℝ) * logPos (logPos (Fintype.card V : ℝ))) := by ring

/-- **Sharp Repair of Proposition 3 (`prop:complexity_primes_draft`, `main.tex:543-546`)**:
For every finite rooted tree `(T, o)`, letting `n = #T`, `D = max 1 (deg T)`, and
`lp = logPos p_{W(T) + 1}`, Algorithm 2 (`PrimesAHU`) runs within
`1024 * (n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) + n * logPos (logPos n))`
bit operations (adding the exact missing `logPos D` divide-and-conquer depth factor). -/
theorem prop_complexity_primes_repaired {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let D : ℝ := (max 1 (treeDeg hT o) : ℕ)
    let lp : ℝ := logPos (nthPrimeOne (treeWidth hT o + 1) : ℝ)
    primesAHUOneTreeCost hT o ≤
      1024 * (n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) +
        n * logPos (logPos n)) := by
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  set D : ℝ := ((max 1 (treeDeg hT o) : ℕ) : ℝ)
  set lp : ℝ := logPos (nthPrimeOne (treeWidth hT o + 1) : ℝ)
  set b : ℕ := bitLen (nthPrimeOne (treeWidth hT o + 1))
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_pos
  have hD1 : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (le_max_left 1 (treeDeg hT o))
  have hlp1 : 1 ≤ lp := one_le_logPos _
  -- 1. Sieve term `≤ 768 * n * logPos (logPos n)`.
  have hsieve_le : sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) ≤
      768 * (n * logPos (logPos n)) := sieveCost_treeWidth_le hT o
  -- 2. Level-node overhead `∑_d ((∑_{u ∈ T^d} 1) + #T^d) = 2 * n`.
  have hcard_sum : ∑ d ∈ Finset.range (treeDepth hT o + 1), ((levelSet hT o d).card : ℝ) = n := by
    dsimp only [n]
    exact_mod_cast sum_card_levelSet hT o
  -- 3. Product term per node `u`:
  -- `≤ 81 * deg(u) * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))`.
  have hbit_le : (b : ℝ) ≤ 3 * lp := bitLen_le_three_mul_logPos _
  have hnode_le : ∀ u : V,
      dcProdCost ssMulCost b (nodeDeg hT o u) ≤
        81 * (nodeDeg hT o u : ℝ) * lp * logPos D * logPos (D * lp) *
          logPos (logPos (D * lp)) := by
    intro u
    rcases Nat.eq_zero_or_pos (nodeDeg hT o u) with h0 | hpos
    · rw [h0, dcProdCost_zero, Nat.cast_zero]
      simp
    · have hdu_le_D : (nodeDeg hT o u : ℝ) ≤ D := by
        have := (nodeDeg_le_treeDeg hT o u).trans (le_max_right 1 (treeDeg hT o))
        dsimp only [D]
        exact_mod_cast this
      have hdu_pos : (0 : ℝ) < (nodeDeg hT o u : ℝ) := Nat.cast_pos.mpr hpos
      have h1 := dcProdCost_ssMul_le b (nodeDeg hT o u)
      have hlog_du : logPos (nodeDeg hT o u : ℝ) ≤ logPos D :=
        logPos_le_logPos hdu_pos hdu_le_D
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (one_le_bitLen _)
      have harg_le : (nodeDeg hT o u : ℝ) * (b : ℝ) ≤ 3 * (D * lp) := by
        calc (nodeDeg hT o u : ℝ) * (b : ℝ)
            ≤ D * (3 * lp) := mul_le_mul hdu_le_D hbit_le hb_pos.le (by linarith)
          _ = 3 * (D * lp) := by ring
      have hlog_arg : logPos ((nodeDeg hT o u : ℝ) * (b : ℝ)) ≤ 3 * logPos (D * lp) :=
        (logPos_le_logPos (mul_pos hdu_pos hb_pos) harg_le).trans
          (logPos_three_mul_le (by nlinarith))
      have hll_arg : logPos (logPos ((nodeDeg hT o u : ℝ) * (b : ℝ))) ≤
          3 * logPos (logPos (D * lp)) :=
        (logPos_le_logPos (logPos_pos _) hlog_arg).trans
          (logPos_three_mul_le (one_le_logPos _))
      have hss_le : ssMulCost ((nodeDeg hT o u : ℝ) * (b : ℝ)) ≤
          27 * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) * logPos (logPos (D * lp)) := by
        unfold ssMulCost
        have ha : (nodeDeg hT o u : ℝ) * (b : ℝ) ≤ (nodeDeg hT o u : ℝ) * (3 * lp) :=
          mul_le_mul_of_nonneg_left hbit_le hdu_pos.le
        have hab : (nodeDeg hT o u : ℝ) * (b : ℝ) * logPos ((nodeDeg hT o u : ℝ) * (b : ℝ)) ≤
            ((nodeDeg hT o u : ℝ) * (3 * lp)) * (3 * logPos (D * lp)) :=
          mul_le_mul ha hlog_arg (logPos_pos _).le (mul_nonneg hdu_pos.le (by linarith))
        have habc := mul_le_mul hab hll_arg (logPos_pos _).le
          (mul_nonneg (mul_nonneg hdu_pos.le (by linarith))
            (mul_nonneg (by norm_num) (logPos_pos _).le))
        linarith
      calc dcProdCost ssMulCost b (nodeDeg hT o u)
          ≤ 3 * logPos (nodeDeg hT o u : ℝ) * ssMulCost ((nodeDeg hT o u : ℝ) * (b : ℝ)) := h1
        _ ≤ 3 * logPos D *
              (27 * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_du (by norm_num)) hss_le
              (ssMulCost_nonneg (by positivity)) (mul_nonneg (by norm_num) (logPos_pos _).le)
        _ = 81 * (nodeDeg hT o u : ℝ) * lp * logPos D * logPos (D * lp) *
              logPos (logPos (D * lp)) := by ring
  -- Combine all sums!
  have hsum_dc : ∑ d ∈ Finset.range (treeDepth hT o + 1),
      ∑ u ∈ levelSet hT o d, dcProdCost ssMulCost b (nodeDeg hT o u) ≤
      81 * (n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))) := by
    calc ∑ d ∈ Finset.range (treeDepth hT o + 1),
          ∑ u ∈ levelSet hT o d, dcProdCost ssMulCost b (nodeDeg hT o u)
        ≤ ∑ d ∈ Finset.range (treeDepth hT o + 1),
          ∑ u ∈ levelSet hT o d,
            (nodeDeg hT o u : ℝ) *
              (81 * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
          linarith [hnode_le u]
      _ = (∑ d ∈ Finset.range (treeDepth hT o + 1),
            ∑ u ∈ levelSet hT o d, (nodeDeg hT o u : ℝ)) *
            (81 * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ n * (81 * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))) := by
          refine mul_le_mul_of_nonneg_right (sum_levels_nodeDeg_real hT o) ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (logPos_pos _).le)
            (logPos_pos _).le) (logPos_pos _).le) (logPos_pos _).le
      _ = 81 * (n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp))) := by ring
  have hcost_eq : primesAHUOneTreeCost hT o =
      sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) +
        (∑ d ∈ Finset.range (treeDepth hT o + 1),
          ∑ u ∈ levelSet hT o d, dcProdCost ssMulCost b (nodeDeg hT o u)) + 2 * n := by
    unfold primesAHUOneTreeCost
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_sum]
    ring
  rw [hcost_eq]
  have h2n : 2 * n ≤ 2 * (n * logPos (logPos n)) := by
    have := mul_le_mul_of_nonneg_left (one_le_logPos (logPos n)) (by linarith : 0 ≤ n)
    linarith
  have hA_nonneg : 0 ≤ n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (logPos_pos _).le)
      (logPos_pos _).le) (logPos_pos _).le) (logPos_pos _).le
  have hB_nonneg : 0 ≤ n * logPos (logPos n) := mul_nonneg (by linarith) (logPos_pos _).le
  linarith

/-- **Conditional Recovery of Literal Proposition 3**:
If an integer product primitive `prodCost` achieves `prodCost b m ≤ C_M * ssMulCost (m * b)`
without the binary-tree `log m` overhead (as assumed on `main.tex:539`), then the literal
Proposition 3 bound (`main.tex:545`, without the extra `logPos D` factor) holds with explicit
constant `max 770 (27 * C_M)`. -/
theorem prop_complexity_primes_of_linear_dc {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V)
    (prodCost : ℕ → ℕ → ℝ) {C_M : ℝ} (hCM : 0 ≤ C_M)
    (hprod0 : ∀ b, prodCost b 0 = 0)
    (hprod : ∀ b m, 1 ≤ m → prodCost b m ≤ C_M * ssMulCost ((m : ℝ) * (b : ℝ))) :
    let n : ℝ := (Fintype.card V : ℝ)
    let D : ℝ := ((max 1 (treeDeg hT o) : ℕ) : ℝ)
    let lp : ℝ := logPos (nthPrimeOne (treeWidth hT o + 1) : ℝ)
    sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) +
      ∑ d ∈ Finset.range (treeDepth hT o + 1),
        ((∑ u ∈ levelSet hT o d,
          (prodCost (bitLen (nthPrimeOne (treeWidth hT o + 1))) (nodeDeg hT o u) + 1)) +
         ((levelSet hT o d).card : ℝ)) ≤
      max 770 (27 * C_M) *
        (n * lp * logPos (D * lp) * logPos (logPos (D * lp)) + n * logPos (logPos n)) := by
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  set D : ℝ := ((max 1 (treeDeg hT o) : ℕ) : ℝ)
  set lp : ℝ := logPos (nthPrimeOne (treeWidth hT o + 1) : ℝ)
  set b : ℕ := bitLen (nthPrimeOne (treeWidth hT o + 1))
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_pos
  have hD1 : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (le_max_left 1 (treeDeg hT o))
  have hlp1 : 1 ≤ lp := one_le_logPos _
  have hsieve_le : sieveCost (max 16 (2 * nthPrimeOne (treeWidth hT o + 1))) ≤
      768 * (n * logPos (logPos n)) := sieveCost_treeWidth_le hT o
  have hbit_le : (b : ℝ) ≤ 3 * lp := bitLen_le_three_mul_logPos _
  have hnode_le : ∀ u : V,
      prodCost b (nodeDeg hT o u) ≤
        (27 * C_M) * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) * logPos (logPos (D * lp)) := by
    intro u
    rcases Nat.eq_zero_or_pos (nodeDeg hT o u) with h0 | hpos
    · rw [h0, hprod0, Nat.cast_zero]; simp
    · have hdu_le_D : (nodeDeg hT o u : ℝ) ≤ D := by
        dsimp only [D]
        exact_mod_cast (nodeDeg_le_treeDeg hT o u).trans (le_max_right 1 (treeDeg hT o))
      have hdu_pos : (0 : ℝ) < (nodeDeg hT o u : ℝ) := Nat.cast_pos.mpr hpos
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (one_le_bitLen _)
      have harg_le : (nodeDeg hT o u : ℝ) * (b : ℝ) ≤ 3 * (D * lp) := by
        calc (nodeDeg hT o u : ℝ) * (b : ℝ)
            ≤ D * (3 * lp) := mul_le_mul hdu_le_D hbit_le hb_pos.le (by linarith)
          _ = 3 * (D * lp) := by ring
      have hlog_arg : logPos ((nodeDeg hT o u : ℝ) * (b : ℝ)) ≤ 3 * logPos (D * lp) :=
        (logPos_le_logPos (mul_pos hdu_pos hb_pos) harg_le).trans
          (logPos_three_mul_le (by nlinarith))
      have hll_arg : logPos (logPos ((nodeDeg hT o u : ℝ) * (b : ℝ))) ≤
          3 * logPos (logPos (D * lp)) :=
        (logPos_le_logPos (logPos_pos _) hlog_arg).trans
          (logPos_three_mul_le (one_le_logPos _))
      have hss_le : ssMulCost ((nodeDeg hT o u : ℝ) * (b : ℝ)) ≤
          27 * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) * logPos (logPos (D * lp)) := by
        unfold ssMulCost
        have ha : (nodeDeg hT o u : ℝ) * (b : ℝ) ≤ (nodeDeg hT o u : ℝ) * (3 * lp) :=
          mul_le_mul_of_nonneg_left hbit_le hdu_pos.le
        have hab := mul_le_mul ha hlog_arg (logPos_pos _).le (mul_nonneg hdu_pos.le (by linarith))
        have habc := mul_le_mul hab hll_arg (logPos_pos _).le
          (mul_nonneg (mul_nonneg hdu_pos.le (by linarith))
            (mul_nonneg (by norm_num) (logPos_pos _).le))
        linarith
      calc prodCost b (nodeDeg hT o u)
          ≤ C_M * ssMulCost ((nodeDeg hT o u : ℝ) * (b : ℝ)) := hprod b _ hpos
        _ ≤ C_M * (27 * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) * logPos (logPos (D * lp))) :=
            mul_le_mul_of_nonneg_left hss_le hCM
        _ = (27 * C_M) * (nodeDeg hT o u : ℝ) * lp * logPos (D * lp) *
              logPos (logPos (D * lp)) := by ring
  have hcard_sum : ∑ d ∈ Finset.range (treeDepth hT o + 1), ((levelSet hT o d).card : ℝ) = n := by
    dsimp only [n]
    exact_mod_cast sum_card_levelSet hT o
  have hsum_prod : ∑ d ∈ Finset.range (treeDepth hT o + 1),
      ∑ u ∈ levelSet hT o d, prodCost b (nodeDeg hT o u) ≤
      (27 * C_M) * (n * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by
    calc ∑ d ∈ Finset.range (treeDepth hT o + 1),
          ∑ u ∈ levelSet hT o d, prodCost b (nodeDeg hT o u)
        ≤ ∑ d ∈ Finset.range (treeDepth hT o + 1),
          ∑ u ∈ levelSet hT o d,
            (nodeDeg hT o u : ℝ) *
              ((27 * C_M) * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
          linarith [hnode_le u]
      _ = (∑ d ∈ Finset.range (treeDepth hT o + 1),
            ∑ u ∈ levelSet hT o d, (nodeDeg hT o u : ℝ)) *
            ((27 * C_M) * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ n * ((27 * C_M) * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by
          refine mul_le_mul_of_nonneg_right (sum_levels_nodeDeg_real hT o) ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (logPos_pos _).le)
            (logPos_pos _).le) (logPos_pos _).le
      _ = (27 * C_M) * (n * lp * logPos (D * lp) * logPos (logPos (D * lp))) := by ring
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_sum]
  have h2n : 2 * n ≤ 2 * (n * logPos (logPos n)) := by
    have := mul_le_mul_of_nonneg_left (one_le_logPos (logPos n)) (by linarith : 0 ≤ n)
    linarith
  have hA_nonneg : 0 ≤ n * lp * logPos (D * lp) * logPos (logPos (D * lp)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (logPos_pos _).le)
      (logPos_pos _).le) (logPos_pos _).le
  have hB_nonneg : 0 ≤ n * logPos (logPos n) := mul_nonneg (by linarith) (logPos_pos _).le
  have hM1 : (770 : ℝ) ≤ max 770 (27 * C_M) := le_max_left _ _
  have hM2 : 27 * C_M ≤ max 770 (27 * C_M) := le_max_right _ _
  nlinarith

/-- Helper: under `BoundedLogSize W V` (`1 ≤ W`), a single tree's `primesAHUOneTreeCost` is
linear in `#V` with polynomial-in-`W` factor `≤ 90000 * W ^ 3 * logPos W * #V`. -/
private theorem primesAHUOneTreeCost_linear_of_bounded {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V) {W : ℝ} (hW : 1 ≤ W) (hb : BoundedLogSize W V) :
    primesAHUOneTreeCost hT o ≤ 90000 * W ^ 3 * logPos W * (Fintype.card V : ℝ) := by
  have hrep := prop_complexity_primes_repaired hT o
  dsimp only at hrep
  set n : ℝ := (Fintype.card V : ℝ)
  set D : ℝ := ((max 1 (treeDeg hT o) : ℕ) : ℝ)
  set lp : ℝ := logPos (nthPrimeOne (treeWidth hT o + 1) : ℝ)
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_pos
  have hD1 : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (le_max_left 1 (treeDeg hT o))
  have hlogn_le : logPos n ≤ W := by
    rw [boundedLogSize_iff] at hb
    rw [logPos_eq_max]
    exact max_le hW hb
  have hD_le_n : D ≤ n := by
    have h1 : treeDeg hT o < Fintype.card V := treeDeg_lt_card hT o
    have h2 : max 1 (treeDeg hT o) ≤ Fintype.card V := max_le hn_pos h1.le
    dsimp only [D, n]
    exact_mod_cast h2
  have hlogD_le : logPos D ≤ W :=
    (logPos_le_logPos (by linarith) hD_le_n).trans hlogn_le
  have hlp_le : lp ≤ 7 * W := by
    have hp_le := (nthPrimeOne_treeWidth_le_card hT o).2
    have hp_leR : (nthPrimeOne (treeWidth hT o + 1) : ℝ) ≤ 128 * n := by
      dsimp only [n]
      exact_mod_cast hp_le
    have hp_pos : (0 : ℝ) < (nthPrimeOne (treeWidth hT o + 1) : ℝ) :=
      Nat.cast_pos.mpr (by have := two_le_nthPrimeOne (treeWidth hT o + 1); omega)
    have h1 := logPos_le_logPos hp_pos hp_leR
    have h2 := logPos_mul_le (x := 128) (y := n) (by norm_num) (by linarith)
    have hlog128 : logPos (128 : ℝ) ≤ 6 := by
      rw [logPos_eq_max]
      refine max_le (by norm_num) ?_
      have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hlogW_le_W : logPos W ≤ W := by
    rw [logPos_eq_max]
    refine max_le hW ?_
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < W)]
  have hlogDlp_le : logPos (D * lp) ≤ 4 * W := by
    have h1 : D * lp ≤ n * (7 * W) :=
      mul_le_mul hD_le_n hlp_le (logPos_pos _).le (by linarith)
    have h2 := (logPos_le_logPos (mul_pos (by linarith) (logPos_pos _)) h1).trans
      (logPos_mul_le (x := n) (y := 7 * W) (by linarith) (by linarith))
    have h3 := logPos_mul_le (x := 7) (y := W) (by norm_num) (by linarith)
    linarith [logPos_seven_le_two]
  have hllDlp_le : logPos (logPos (D * lp)) ≤ 3 * logPos W := by
    have h1 := logPos_le_logPos (logPos_pos _) hlogDlp_le
    have h2 := logPos_mul_le (x := 4) (y := W) (by norm_num) (by linarith)
    have hlog4 : logPos (4 : ℝ) ≤ 2 := by
      rw [logPos_eq_max]
      refine max_le (by norm_num) ?_
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith [one_le_logPos W]
  have hlln_le : logPos (logPos n) ≤ logPos W := logPos_le_logPos (logPos_pos _) hlogn_le
  have hprod_term : lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) ≤
      84 * W ^ 3 * logPos W := by
    have h1 : lp * logPos D ≤ (7 * W) * W :=
      mul_le_mul hlp_le hlogD_le (logPos_pos _).le (by linarith)
    have h2 : lp * logPos D * logPos (D * lp) ≤ ((7 * W) * W) * (4 * W) :=
      mul_le_mul h1 hlogDlp_le (logPos_pos _).le (by positivity)
    have h3 : lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) ≤
        (((7 * W) * W) * (4 * W)) * (3 * logPos W) :=
      mul_le_mul h2 hllDlp_le (logPos_pos _).le (by positivity)
    linarith
  have hW3 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ hW
  have hA : n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) ≤
      84 * W ^ 3 * logPos W * n := by
    have := mul_le_mul_of_nonneg_left hprod_term (by linarith : 0 ≤ n)
    linarith
  have hB : n * logPos (logPos n) ≤ W ^ 3 * logPos W * n := by
    have h1 : logPos (logPos n) ≤ W ^ 3 * logPos W := by
      have := mul_le_mul_of_nonneg_right hW3 (logPos_pos W).le
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ n)
    linarith
  have htot : 1024 * (n * lp * logPos D * logPos (D * lp) * logPos (logPos (D * lp)) +
      n * logPos (logPos n)) ≤ 90000 * W ^ 3 * logPos W * n := by
    have : 0 ≤ W ^ 3 * logPos W * n :=
      mul_nonneg (mul_nonneg (by positivity) (logPos_pos W).le) (by linarith)
    linarith
  exact hrep.trans htot

/-- **Theorem 2 (`main.tex:561-563`)**:
Under Assumption 1 (`BoundedLogSize W` with `1 ≤ W`), Algorithm 2 (`PrimesAHU`) runs in linear
time `O_W(n)` for `n = #T₁ = #T₂`: explicitly,
`primesAHUPairCost hT₁ o₁ hT₂ o₂ ≤ 180000 * W ^ 3 * logPos W * n`.
In particular, Theorem 2 remains completely true even after repairing Proposition 3, because the
extra `log deg(T) ≤ log n ≤ W` divide-and-conquer factor also absorbs into the word-size constant.
-/
theorem thm_primesAHU_linear {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    {n : ℕ} (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n)
    {W : ℝ} (hW : 1 ≤ W) (hb₁ : BoundedLogSize W V₁) (hb₂ : BoundedLogSize W V₂) :
    primesAHUPairCost hT₁ o₁ hT₂ o₂ ≤ 180000 * W ^ 3 * logPos W * (n : ℝ) := by
  unfold primesAHUPairCost
  split_ifs with hne
  · rw [h₁, h₂]
    have hW3 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ hW
    have hlogW : 1 ≤ logPos W := one_le_logPos W
    have hprod : 1 ≤ W ^ 3 * logPos W := one_le_mul_of_one_le_of_one_le hW3 hlogW
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · have hc₁ := primesAHUOneTreeCost_linear_of_bounded hT₁ o₁ hW hb₁
    have hc₂ := primesAHUOneTreeCost_linear_of_bounded hT₂ o₂ hW hb₂
    rw [h₁] at hc₁
    rw [h₂] at hc₂
    linarith

end PrimesAHUComplexity

/-! ### 3. Unconditional Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- The 4-vertex path `0 - 1 - 2 - 3` rooted at `0`, used as a non-isomorphic witness against the
4-vertex star `starRootedGraph 3`. -/
def pathTree4 : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- `pathTree4` is a tree on `Fin 4`. -/
theorem isTree_pathTree4 : pathTree4.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj01 : pathTree4.Adj 0 1 := Or.inl rfl
  have hadj12 : pathTree4.Adj 1 2 := Or.inl rfl
  have hadj23 : pathTree4.Adj 2 3 := Or.inl rfl
  have hconn : pathTree4.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, pathTree4.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
      · exact (hadj01.reachable.trans hadj12.reachable).trans hadj23.reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hconn, ?_⟩
  have hedge : pathTree4.edgeFinset.card = 3 := by
    have hfs : pathTree4.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
        change (u.val + 1 = v.val ∨ v.val + 1 = u.val) ↔ _
        fin_cases u <;> fin_cases v <;> decide
    rw [hfs]
    decide
  rw [SimpleGraph.edgeFinset_card] at hedge
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hedge, Fintype.card_fin]

/-- **Unconditional Joint Non-Vacuity Witness (Isomorphic Figure 1 Pair & Assumption 1)**:
On the 10-vertex trees `fig1Left` and `fig1Right` from Figure 1 (`main.tex:182-279`), all three
algorithms (`idealAHU`, `originalAHU`, `primesAHU`) return `true`, and Assumption 1
(`BoundedLogSize 3`) holds unconditionally (`log 10 < 3`). -/
theorem nonvacuity_fig1_algorithms :
    idealAHU isTree_fig1Left 0 isTree_fig1Right 0 = true ∧
      originalAHU isTree_fig1Left 0 isTree_fig1Right 0 = true ∧
      primesAHU isTree_fig1Left 0 isTree_fig1Right 0 = true ∧
      BoundedLogSize 3 (Fin 10) := by
  have hiso := fig1_isRootedTreeIso
  refine ⟨(idealAHU_eq_true_iff ..).mpr hiso,
    (originalAHU_eq_true_iff ..).mpr hiso,
    (primesAHU_eq_true_iff ..).mpr hiso, ?_⟩
  rw [boundedLogSize_iff, Fintype.card_fin]
  have h10 : (10 : ℝ) ≤ Real.exp 3 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    norm_num at hpow
    linarith
  have hlog := Real.log_le_log (by norm_num) h10
  simpa using hlog

/-- **Unconditional Joint Non-Vacuity Witness (Non-Isomorphic Equal-Size Pair)**:
The 4-vertex star `starRootedGraph 3` and the 4-vertex path `pathTree4` have equal size (`4`) but
are not isomorphic, and all three algorithms (`idealAHU`, `originalAHU`, `primesAHU`) return
`false`. -/
theorem nonvacuity_nonisomorphic_fin4 :
    Fintype.card (Option (Fin 3)) = Fintype.card (Fin 4) ∧
      ¬ IsRootedTreeIso (isTree_starRootedGraph 3) none isTree_pathTree4 0 ∧
      idealAHU (isTree_starRootedGraph 3) none isTree_pathTree4 0 = false ∧
      originalAHU (isTree_starRootedGraph 3) none isTree_pathTree4 0 = false ∧
      primesAHU (isTree_starRootedGraph 3) none isTree_pathTree4 0 = false := by
  have hnot : ¬ IsRootedTreeIso (isTree_starRootedGraph 3) none isTree_pathTree4 0 := by
    rw [isRootedTreeIso_iff_nonempty]
    rintro ⟨e⟩
    have hadj0 : (starRootedGraph 3).Adj none (some (0 : Fin 3)) := by
      simp [SimpleGraph.starGraph_adj]
    have hadj1 : (starRootedGraph 3).Adj none (some (1 : Fin 3)) := by
      simp [SimpleGraph.starGraph_adj]
    have hm0 : pathTree4.Adj 0 (e (some (0 : Fin 3))) := by
      simpa [e.map_root] using e.toIso.map_rel_iff.mpr hadj0
    have hm1 : pathTree4.Adj 0 (e (some (1 : Fin 3))) := by
      simpa [e.map_root] using e.toIso.map_rel_iff.mpr hadj1
    have h0eq : e (some (0 : Fin 3)) = 1 := by
      have : (0 : Fin 4).val + 1 = (e (some (0 : Fin 3))).val ∨
          (e (some (0 : Fin 3))).val + 1 = (0 : Fin 4).val := hm0
      ext
      omega
    have h1eq : e (some (1 : Fin 3)) = 1 := by
      have : (0 : Fin 4).val + 1 = (e (some (1 : Fin 3))).val ∨
          (e (some (1 : Fin 3))).val + 1 = (0 : Fin 4).val := hm1
      ext
      omega
    have hinj := e.toIso.injective (h0eq.trans h1eq.symm)
    exact absurd (Option.some.inj hinj) (by decide)
  refine ⟨by simp, hnot, ?_, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr fun h ↦ hnot ((idealAHU_eq_true_iff ..).mp h)
  · exact Bool.eq_false_iff.mpr fun h ↦ hnot ((originalAHU_eq_true_iff ..).mp h)
  · exact Bool.eq_false_iff.mpr fun h ↦ hnot ((primesAHU_eq_true_iff ..).mp h)

end NonVacuity

end Papers.arxiv_2309_14441
