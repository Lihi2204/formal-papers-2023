module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyo Jin Ihn, "Modular Arithmetic Study on
   Ascending and Descending Operations Related with Collatz Conjecture", arXiv:2311.12038 (v1),
   https://arxiv.org/abs/2311.12038v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12038.SpecificSequences
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Cyclic Sequences, Asymptotic Estimation, and Origin Convergence (Sections 5–7)

This module formalizes Sections 5, 6, and 7 of Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. **Cycle periodicity and cycle equations (Sections 5.1 and 5.5)**:
   - Periodicity of iterates and halving counts along any odd cycle `descendingStep^[n] x₀ = x₀`.
   - General $n$-odd cycle equation $(2^{b_n} - 3^n) x_0 = C_n(a(x_0))$ and real product identity
     $\prod_{k=0}^{n-1} (3 + 1 / x_k) = 2^{b_n}$.
2. **Unconditional uniqueness of the trivial cycle for $n = 1, 2, 3$ (Sections 5.2–5.4)**:
   every odd cycle of length $1$, $2$, or $3$ consists solely of $1$ with $m_k = 2$.
3. **Geometric series for the trivial cycle and conditional Lemma 11 (Sections 5.5–5.6)**:
   - $\sum_{k=0}^{n-1} (3/4)^k = 4 - 4(3/4)^n$ and $\sum_{k=0}^{\infty} (3/4)^k = 4$.
   - Canonical no-non-trivial-cycles predicate `NoNontrivialOddCycle`, its deduction from
     `Nat.CollatzConjecture`, and Lemma 11 (`lemma11_no_repeated_odds_except_one`) derived
     explicitly from `NoNontrivialOddCycle`.
4. **Asymptotic ratio estimation (`Lemma 12`, Section 6)**:
   along the congruence class $y_n \equiv x_n \pmod{2^{b_n + 1}}$,
   $2^{b_n} y_0 - 3^n y_n = 2^{b_n} x_0 - 3^n x_n$, so $y_0 / y_n \to 3^n / 2^{b_n}$ and
   $y_n / y_0 \to 2^{b_n} / 3^n$ as $y_n \to \infty$; when $x_0 = 1$,
   $\log_2(3^n x_n) < b_n$; verified on the Section 6 examples ($26512143 \to \cdots \to 1$ with
   $b_4 = 31$, and $15 \to 23 \to 35 \to 53$).
5. **Origin of sequences (Section 7)**:
   unique backward descent from terminal numbers ($3 \mid x_n$) and conditional convergence to $1$
   for bounded odd orbits under `NoNontrivialOddCycle`.

## Main declarations

- `IsOddCycle`, `cycle_periodicity`, `section5_general_cycle_equation`,
  `section5_cycle_prod_real`: Section 5.1 and 5.5 cycle equations.
- `section5_one_odd_cycle`, `section5_two_odd_cycle`, `section5_three_odd_cycle`:
  Sections 5.2–5.4 unconditional uniqueness for $1$-, $2$-, and $3$-cycles.
- `section5_trivial_cycle_geom_partial_sum`, `section5_trivial_cycle_geom_hasSum`:
  Section 5.6 geometric series identities.
- `NoNontrivialOddCycle`, `noNontrivialOddCycle_of_collatzConjecture`,
  `lemma11_no_repeated_odds_except_one`: Section 5.5 and Lemma 11.
- `lemma12_exact_affine_invariant`, `lemma12_shifted_family_ratio_error`,
  `lemma12_tendsto_ratio_forward`, `lemma12_tendsto_ratio_backward`,
  `section6_log_bound_of_origin_one`, `section6_examples`: Section 6 and Lemma 12.
- `section7_backward_from_terminal`, `section7_origin_convergence_of_noCycle_of_bddAbove`:
  Section 7.

## Source correspondence

- `main.tex` (`arXiv:2311.12038v1`):
  - Section 5.1 (lines 346–350): `IsOddCycle`, `cycle_periodicity`.
  - Section 5.2 (line 354): `section5_one_odd_cycle`.
  - Section 5.3 (lines 358–360): `section5_two_odd_cycle`.
  - Section 5.4 (lines 364–366): `section5_three_odd_cycle`.
  - Section 5.5 (lines 370–372): `section5_general_cycle_equation`, `section5_cycle_prod_real`,
    `NoNontrivialOddCycle`.
  - Section 5.6 and Lemma 11 (lines 376–382): `section5_trivial_cycle_geom_partial_sum`,
    `section5_trivial_cycle_geom_hasSum`, `lemma11_no_repeated_odds_except_one`.
  - Section 6 and Lemma 12 (lines 386–396): `lemma12_exact_affine_invariant`,
    `lemma12_shifted_family_ratio_error`, `lemma12_tendsto_ratio_forward`,
    `lemma12_tendsto_ratio_backward`, `section6_log_bound_of_origin_one`, `section6_examples`.
  - Section 7 (lines 400–402): `section7_backward_from_terminal`,
    `section7_origin_convergence_of_noCycle_of_bddAbove`.

## Formalization Notes

- In Section 5.5 (`main.tex` line 372), the paper derives the valid general $n$-cycle equations
  and establishes $1$-, $2$-, and $3$-cycle uniqueness, then asserts without proof that no
  nontrivial $n$-odd cycle exists for arbitrary $n$ (the open Collatz no-non-trivial-cycles
  problem). Here `lemma11_no_repeated_odds_except_one` is formalized conditionally on
  `NoNontrivialOddCycle`.
- In Section 7 (`main.tex` line 402), the paper infers the full Collatz conjecture from Lemma 11
  without ruling out divergent trajectories; `section7_origin_convergence_of_noCycle_of_bddAbove`
  makes the orbit-boundedness hypothesis explicit.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

open Finset Filter Topology

/-! ### 1. Cycle Periodicity and General $n$-Odd Cycle Equations (Sections 5.1 & 5.5) -/

/-- Predicate asserting that $x_0$ generates an $n$-step descending odd cycle:
$x_0$ is odd, $n \ge 1$, and $\mathrm{desc}^n(x_0) = x_0$. -/
def IsOddCycle (n x₀ : ℕ) : Prop :=
  Odd x₀ ∧ 1 ≤ n ∧ descendingStep^[n] x₀ = x₀

/-- **Section 5.1 cycle periodicity**: along any $n$-step odd cycle starting at $x_0$, both the
iterated odds $x_k = \mathrm{desc}^k(x_0)$ and their halving counts $m_k = \nu_2(3 x_k + 1)$ are
$n$-periodic. -/
theorem cycle_periodicity {n x₀ : ℕ} (hcyc : IsOddCycle n x₀) (k : ℕ) :
    descendingStep^[k + n] x₀ = descendingStep^[k] x₀ ∧
      halvingCount (descendingStep^[k + n] x₀) = halvingCount (descendingStep^[k] x₀) := by
  have hiter : descendingStep^[k + n] x₀ = descendingStep^[k] x₀ := by
    rw [Function.iterate_add_apply, hcyc.2.2]
  exact ⟨hiter, by rw [hiter]⟩

/-- **Section 5.5 general $n$-odd cycle equation**: for any $n$-step odd cycle starting at $x_0$
with cumulative halving sum $b_n = \sum_{k=0}^{n-1} m_k$,
$(2^{b_n} - 3^n) x_0 = \sum_{j=0}^{n-1} 3^{n - 1 - j} 2^{b_j} > 0$, and $3^n < 2^{b_n}$. -/
theorem section5_general_cycle_equation {n x₀ : ℕ} (hcyc : IsOddCycle n x₀) :
    let b := Nat.collatzExponentSum (Nat.collatzExponentCode x₀) n
    3 ^ n < 2 ^ b ∧
      (2 ^ b - 3 ^ n) * x₀ = Nat.collatzAffineOffset (Nat.collatzExponentCode x₀) n := by
  intro b
  have haff := Nat.two_pow_mul_iterate_collatzSyracuseStep_eq x₀ n
  change 2 ^ b * descendingStep^[n] x₀ =
    3 ^ n * x₀ + Nat.collatzAffineOffset (Nat.collatzExponentCode x₀) n at haff
  rw [hcyc.2.2] at haff
  have hx₀_pos : 1 ≤ x₀ := by obtain ⟨r, hr⟩ := hcyc.1; omega
  have hoff_pos : 1 ≤ Nat.collatzAffineOffset (Nat.collatzExponentCode x₀) n := by
    have hn1 := hcyc.2.1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.collatzAffineOffset_succ]
    have h2 : 1 ≤ 2 ^ Nat.collatzExponentSum (Nat.collatzExponentCode x₀) m := Nat.one_le_two_pow
    omega
  have hlt : 3 ^ n < 2 ^ b := by
    by_contra hle
    have hmul : 2 ^ b * x₀ ≤ 3 ^ n * x₀ := Nat.mul_le_mul_right x₀ (Nat.le_of_not_gt hle)
    linarith
  refine ⟨hlt, ?_⟩
  rw [Nat.sub_mul]
  omega

/-- **Section 5.5 real product formula**: along any $n$-step odd cycle starting at $x_0$,
$\prod_{k=0}^{n-1} (3 + 1 / x_k) = 2^{b_n}$ where $b_n = \sum_{k=0}^{n-1} m_k$. -/
theorem section5_cycle_prod_real {n x₀ : ℕ} (hcyc : IsOddCycle n x₀) :
    (∏ k ∈ range n, (3 + 1 / (descendingStep^[k] x₀ : ℝ))) =
      (2 : ℝ) ^ Nat.collatzExponentSum (Nat.collatzExponentCode x₀) n := by
  have hx_pos : ∀ k : ℕ, (0 : ℝ) < (descendingStep^[k] x₀ : ℝ) := by
    intro k
    exact_mod_cast iterate_descendingStep_pos (by obtain ⟨r, hr⟩ := hcyc.1; omega) k
  have hstep_real : ∀ k : ℕ,
      (3 + 1 / (descendingStep^[k] x₀ : ℝ)) * (descendingStep^[k] x₀ : ℝ) =
        (2 : ℝ) ^ (Nat.collatzExponentCode x₀ k) * (descendingStep^[k + 1] x₀ : ℝ) := by
    intro k
    have hmul := two_pow_halvingCount_mul_descendingStep (descendingStep^[k] x₀)
    rw [← Function.iterate_succ_apply' descendingStep k] at hmul
    have hmul_r : (2 : ℝ) ^ (Nat.collatzExponentCode x₀ k) * (descendingStep^[k + 1] x₀ : ℝ) =
        3 * (descendingStep^[k] x₀ : ℝ) + 1 := by
      rw [Nat.collatzExponentCode_def, ← halvingCount_eq_multiplicity]
      exact_mod_cast hmul
    have hne : (descendingStep^[k] x₀ : ℝ) ≠ 0 := (hx_pos k).ne'
    calc
      (3 + 1 / (descendingStep^[k] x₀ : ℝ)) * (descendingStep^[k] x₀ : ℝ) =
          3 * (descendingStep^[k] x₀ : ℝ) + 1 := by field_simp
      _ = (2 : ℝ) ^ (Nat.collatzExponentCode x₀ k) * (descendingStep^[k + 1] x₀ : ℝ) :=
          hmul_r.symm
  have hprod_eq :
      (∏ k ∈ range n, (3 + 1 / (descendingStep^[k] x₀ : ℝ))) *
          (∏ k ∈ range n, (descendingStep^[k] x₀ : ℝ)) =
        (2 : ℝ) ^ Nat.collatzExponentSum (Nat.collatzExponentCode x₀) n *
          (∏ k ∈ range n, (descendingStep^[k + 1] x₀ : ℝ)) := by
    rw [← prod_mul_distrib]
    calc
      ∏ k ∈ range n, ((3 + 1 / (descendingStep^[k] x₀ : ℝ)) * (descendingStep^[k] x₀ : ℝ)) =
          ∏ k ∈ range n,
            ((2 : ℝ) ^ Nat.collatzExponentCode x₀ k * (descendingStep^[k + 1] x₀ : ℝ)) :=
        prod_congr rfl fun k _ ↦ hstep_real k
      _ = (∏ k ∈ range n, (2 : ℝ) ^ Nat.collatzExponentCode x₀ k) *
            (∏ k ∈ range n, (descendingStep^[k + 1] x₀ : ℝ)) := prod_mul_distrib
      _ = (2 : ℝ) ^ Nat.collatzExponentSum (Nat.collatzExponentCode x₀) n *
            (∏ k ∈ range n, (descendingStep^[k + 1] x₀ : ℝ)) := by
        rw [Nat.collatzExponentSum_def, Finset.prod_pow_eq_pow_sum]
  have hshift_prod :
      (∏ k ∈ range n, (descendingStep^[k + 1] x₀ : ℝ)) =
        (∏ k ∈ range n, (descendingStep^[k] x₀ : ℝ)) := by
    have hn1 := hcyc.2.1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [prod_range_succ, prod_range_succ', hcyc.2.2, Function.iterate_zero_apply, mul_comm]
  have hprod_ne : (∏ k ∈ range n, (descendingStep^[k] x₀ : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ (hx_pos k).ne'
  rw [hshift_prod] at hprod_eq
  exact mul_right_cancel₀ hprod_ne hprod_eq

/-! ### 2. Unconditional Uniqueness of 1-, 2-, and 3-Odd Cycles (Sections 5.2–5.4) -/

/-- **Section 5.2 (cycle with one odd)**: the only $1$-step descending odd cycle is
$1 \to [2] \to 1$. -/
theorem section5_one_odd_cycle {x₀ : ℕ} (hcyc : IsOddCycle 1 x₀) :
    x₀ = 1 ∧ halvingCount x₀ = 2 := by
  have hstep : descendingStep x₀ = x₀ := by simpa using hcyc.2.2
  have hmul := two_pow_halvingCount_mul_descendingStep x₀
  rw [hstep] at hmul
  have hx₀_pos : 1 ≤ x₀ := by obtain ⟨r, hr⟩ := hcyc.1; omega
  have hm_ge2 : 2 ≤ halvingCount x₀ := by
    by_contra hlt
    have hm_le1 : halvingCount x₀ ≤ 1 := by omega
    have hpow : 2 ^ halvingCount x₀ ≤ 2 := by
      calc
        2 ^ halvingCount x₀ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hm_le1
        _ = 2 := by norm_num
    nlinarith
  have hm_le2 : halvingCount x₀ ≤ 2 := by
    by_contra hgt
    have hm_ge3 : 3 ≤ halvingCount x₀ := by omega
    have hpow : 8 ≤ 2 ^ halvingCount x₀ := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ halvingCount x₀ := Nat.pow_le_pow_right (by omega) hm_ge3
    nlinarith
  have hm2 : halvingCount x₀ = 2 := by omega
  rw [hm2] at hmul
  exact ⟨by omega, hm2⟩

/-- **Section 5.3 (cycle with two odds)**: the only $2$-step descending odd cycle is
$1 \to [2] \to 1 \to [2] \to 1$. -/
theorem section5_two_odd_cycle {x₀ : ℕ} (hcyc : IsOddCycle 2 x₀) :
    x₀ = 1 ∧ descendingStep x₀ = 1 ∧
      halvingCount x₀ = 2 ∧ halvingCount (descendingStep x₀) = 2 := by
  obtain ⟨hlt, heq⟩ := section5_general_cycle_equation hcyc
  set m₀ := halvingCount x₀
  set m₁ := halvingCount (descendingStep x₀)
  have hb_eq : Nat.collatzExponentSum (Nat.collatzExponentCode x₀) 2 = m₀ + m₁ := by
    rw [Nat.collatzExponentSum_def, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    simp [m₀, m₁, Nat.collatzExponentCode_def, descendingStep_def, halvingCount_eq_multiplicity]
  have hoff_eq : Nat.collatzAffineOffset (Nat.collatzExponentCode x₀) 2 = 2 ^ m₀ + 3 := by
    rw [Nat.collatzAffineOffset_succ, Nat.collatzAffineOffset_succ, Nat.collatzAffineOffset_zero,
      Nat.collatzExponentSum_zero, Nat.collatzExponentSum_succ, Nat.collatzExponentSum_zero]
    simp only [zero_add, pow_zero, mul_zero, Nat.collatzExponentCode_zero,
      ← halvingCount_eq_multiplicity, m₀]
    ring
  rw [hb_eq] at hlt heq
  rw [hoff_eq] at heq
  have hm₀_pos : 1 ≤ m₀ := one_le_halvingCount hcyc.1
  have hm₁_pos : 1 ≤ m₁ := one_le_halvingCount (odd_descendingStep x₀)
  have hx₀_pos : 1 ≤ x₀ := by obtain ⟨r, hr⟩ := hcyc.1; omega
  have hb_ge4 : 4 ≤ m₀ + m₁ := by
    by_contra hlt4
    have hpow : 2 ^ (m₀ + m₁) ≤ 8 :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m₀ + m₁ ≤ 3)).trans (by norm_num)
    omega
  have hle_sum : 2 ^ (m₀ + m₁) - 3 ^ 2 ≤ 2 ^ m₀ + 3 := by
    calc
      2 ^ (m₀ + m₁) - 3 ^ 2 = (2 ^ (m₀ + m₁) - 3 ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 ^ (m₀ + m₁) - 3 ^ 2) * x₀ := Nat.mul_le_mul_left _ hx₀_pos
      _ = 2 ^ m₀ + 3 := heq
  have hm_eq2 : m₀ = 2 ∧ m₁ = 2 := by
    rcases eq_or_ne m₁ 1 with hm1 | hm1
    · rw [hm1, pow_succ] at hle_sum
      have hpow_le : 2 ^ m₀ ≤ 12 := by omega
      have hm₀_le3 : m₀ ≤ 3 := by
        by_contra hgt3
        have : 16 ≤ 2 ^ m₀ :=
          (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hm₀_eq3 : m₀ = 3 := by omega
      rw [hm1, hm₀_eq3] at heq
      norm_num at heq
      omega
    · have hm1_ge2 : 2 ≤ m₁ := by omega
      have hpow_mul : 4 * 2 ^ m₀ ≤ 2 ^ (m₀ + m₁) := by
        calc
          4 * 2 ^ m₀ = 2 ^ m₀ * 2 ^ 2 := by ring
          _ ≤ 2 ^ m₀ * 2 ^ m₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm1_ge2)
          _ = 2 ^ (m₀ + m₁) := (pow_add 2 m₀ m₁).symm
      have hm₀_le2 : m₀ ≤ 2 := by
        by_contra hgt2
        have : 8 ≤ 2 ^ m₀ :=
          (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      interval_cases m₀
      · have hm₁_ge3 : 3 ≤ m₁ := by omega
        have hm₁_le3 : m₁ ≤ 3 := by
          by_contra hgt3
          have : 32 ≤ 2 ^ (1 + m₁) :=
            (by norm_num : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        have hm1_eq3 : m₁ = 3 := by omega
        rw [hm1_eq3] at heq
        norm_num at heq
        omega
      · have hm₁_le2 : m₁ ≤ 2 := by
          by_contra hgt2
          have : 32 ≤ 2 ^ (2 + m₁) :=
            (by norm_num : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        exact ⟨rfl, by omega⟩
  rcases hm_eq2 with ⟨hm0_2, hm1_2⟩
  rw [hm0_2, hm1_2] at heq
  norm_num at heq
  have hx₀1 : x₀ = 1 := by omega
  subst hx₀1
  exact ⟨rfl, descendingStep_one, hm0_2,
    by dsimp only [m₁] at hm1_2 ⊢; rw [descendingStep_one] at hm1_2 ⊢; exact hm1_2⟩

/-- **Section 5.4 (cycle with three odds)**: the only $3$-step descending odd cycle is
$1 \to [2] \to 1 \to [2] \to 1 \to [2] \to 1$. -/
theorem section5_three_odd_cycle {x₀ : ℕ} (hcyc : IsOddCycle 3 x₀) :
    x₀ = 1 ∧ descendingStep x₀ = 1 ∧ descendingStep^[2] x₀ = 1 ∧
      halvingCount x₀ = 2 ∧ halvingCount (descendingStep x₀) = 2 ∧
      halvingCount (descendingStep^[2] x₀) = 2 := by
  obtain ⟨hlt, heq⟩ := section5_general_cycle_equation hcyc
  set m₀ := halvingCount x₀
  set m₁ := halvingCount (descendingStep x₀)
  set m₂ := halvingCount (descendingStep^[2] x₀)
  have hb_eq : Nat.collatzExponentSum (Nat.collatzExponentCode x₀) 3 = m₀ + m₁ + m₂ := by
    rw [Nat.collatzExponentSum_def, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, zero_add]
    simp [m₀, m₁, m₂, Nat.collatzExponentCode_def, descendingStep_def, halvingCount_eq_multiplicity]
  have hoff_eq : Nat.collatzAffineOffset (Nat.collatzExponentCode x₀) 3 =
      2 ^ (m₀ + m₁) + 3 * 2 ^ m₀ + 9 := by
    rw [Nat.collatzAffineOffset_succ, Nat.collatzAffineOffset_succ,
      Nat.collatzAffineOffset_succ, Nat.collatzAffineOffset_zero,
      Nat.collatzExponentSum_zero, Nat.collatzExponentSum_succ, Nat.collatzExponentSum_zero,
      Nat.collatzExponentSum_succ, Nat.collatzExponentSum_succ, Nat.collatzExponentSum_zero]
    simp only [zero_add, pow_zero, mul_zero, Nat.collatzExponentCode_def,
      Function.iterate_zero_apply, Function.iterate_one, ← descendingStep_def,
      ← halvingCount_eq_multiplicity, m₀, m₁]
    ring
  rw [hb_eq] at hlt heq
  rw [hoff_eq] at heq
  have hm₀_pos : 1 ≤ m₀ := one_le_halvingCount hcyc.1
  have hm₁_pos : 1 ≤ m₁ := one_le_halvingCount (odd_descendingStep x₀)
  have hm₂_pos : 1 ≤ m₂ := one_le_halvingCount (odd_iterate_descendingStep hcyc.1 2)
  have hb_ge5 : 5 ≤ m₀ + m₁ + m₂ := by
    by_contra hlt5
    have hpow : 2 ^ (m₀ + m₁ + m₂) ≤ 16 :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m₀ + m₁ + m₂ ≤ 4)).trans
        (by norm_num)
    omega
  by_cases hall1 : x₀ = 1 ∧ descendingStep x₀ = 1 ∧ descendingStep^[2] x₀ = 1
  · obtain ⟨hx0, hx1, hx2⟩ := hall1
    subst hx0
    have hm_two : halvingCount 1 = 2 := by
      have h1 := two_pow_halvingCount_mul_descendingStep 1
      rw [descendingStep_one, mul_one] at h1
      have : 2 ^ halvingCount 1 = 2 ^ 2 := by simpa using h1
      exact Nat.pow_right_injective (by omega : 1 < 2) this
    refine ⟨rfl, hx1, hx2, hm_two, ?_, ?_⟩
    · dsimp only [m₁]; rw [hx1, hm_two]
    · dsimp only [m₂]; rw [hx2, hm_two]
  · exfalso
    have hprod := section5_cycle_prod_real hcyc
    rw [hb_eq, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul,
      Function.iterate_zero_apply, Function.iterate_one] at hprod
    set y₀ : ℝ := (x₀ : ℝ)
    set y₁ : ℝ := (descendingStep x₀ : ℝ)
    set y₂ : ℝ := (descendingStep^[2] x₀ : ℝ)
    have hy₀_ge1 : (1 : ℝ) ≤ y₀ := by
      dsimp only [y₀]
      exact_mod_cast (by obtain ⟨r, hr⟩ := hcyc.1; omega : 1 ≤ x₀)
    have hy₁_ge1 : (1 : ℝ) ≤ y₁ := by
      dsimp only [y₁]
      exact_mod_cast Nat.succ_le_of_lt (descendingStep_pos x₀)
    have hy₂_ge1 : (1 : ℝ) ≤ y₂ := by
      dsimp only [y₂]
      exact_mod_cast Nat.succ_le_of_lt
        (iterate_descendingStep_pos (by obtain ⟨r, hr⟩ := hcyc.1; omega) 2)
    have hbnd_each : ∀ y : ℝ, 1 ≤ y → 3 + 1 / y ≤ 4 := by
      intro y hy
      have : 1 / y ≤ 1 := div_le_one_of_le₀ hy (by linarith)
      linarith
    have hbnd_ge3 : ∀ x : ℕ, Odd x → x ≠ 1 → 3 + 1 / (x : ℝ) ≤ 10 / 3 := by
      intro x hx hne
      have hx3 : (3 : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (by obtain ⟨r, hr⟩ := hx; omega : 3 ≤ x)
      have : 1 / (x : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hx3
      linarith
    have hprod_lt64 : (3 + 1 / y₀) * (3 + 1 / y₁) * (3 + 1 / y₂) < 64 := by
      by_cases h0 : x₀ = 1
      · by_cases h1 : descendingStep x₀ = 1
        · have h2 : descendingStep^[2] x₀ ≠ 1 := fun h2 ↦ hall1 ⟨h0, h1, h2⟩
          have b0 := hbnd_each y₀ hy₀_ge1
          have b1 := hbnd_each y₁ hy₁_ge1
          have b2 : 3 + 1 / y₂ ≤ 10 / 3 :=
            hbnd_ge3 (descendingStep^[2] x₀) (odd_iterate_descendingStep hcyc.1 2) h2
          calc
            (3 + 1 / y₀) * (3 + 1 / y₁) * (3 + 1 / y₂) ≤ 4 * 4 * (10 / 3) :=
              mul_le_mul (mul_le_mul b0 b1 (by positivity) (by norm_num))
                b2 (by positivity) (by norm_num)
            _ < 64 := by norm_num
        · have b0 := hbnd_each y₀ hy₀_ge1
          have b1 : 3 + 1 / y₁ ≤ 10 / 3 :=
            hbnd_ge3 (descendingStep x₀) (odd_descendingStep x₀) h1
          have b2 := hbnd_each y₂ hy₂_ge1
          calc
            (3 + 1 / y₀) * (3 + 1 / y₁) * (3 + 1 / y₂) ≤ 4 * (10 / 3) * 4 :=
              mul_le_mul (mul_le_mul b0 b1 (by positivity) (by norm_num))
                b2 (by positivity) (by norm_num)
            _ < 64 := by norm_num
      · have b0 : 3 + 1 / y₀ ≤ 10 / 3 := hbnd_ge3 x₀ hcyc.1 h0
        have b1 := hbnd_each y₁ hy₁_ge1
        have b2 := hbnd_each y₂ hy₂_ge1
        calc
          (3 + 1 / y₀) * (3 + 1 / y₁) * (3 + 1 / y₂) ≤ (10 / 3) * 4 * 4 :=
            mul_le_mul (mul_le_mul b0 b1 (by positivity) (by norm_num))
              b2 (by positivity) (by norm_num)
          _ < 64 := by norm_num
    have hpow_lt64 : (2 : ℝ) ^ (m₀ + m₁ + m₂) < 64 := by linarith
    have hb_le5 : m₀ + m₁ + m₂ ≤ 5 := by
      by_contra hgt5
      have hge64 : (64 : ℝ) ≤ (2 : ℝ) ^ (m₀ + m₁ + m₂) := by
        have hnat : 64 ≤ 2 ^ (m₀ + m₁ + m₂) :=
          (by norm_num : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      linarith
    have hb_eq5 : m₀ + m₁ + m₂ = 5 := by omega
    have hm₀_le3 : m₀ ≤ 3 := by omega
    have hm₁_le3 : m₁ ≤ 3 := by omega
    have hm₂_le3 : m₂ ≤ 3 := by omega
    interval_cases m₀ <;> interval_cases m₁ <;> interval_cases m₂ <;>
      simp_all only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] <;> omega

/-! ### 3. Geometric Series for the Trivial Cycle and Conditional Lemma 11 (Sections 5.5–5.6) -/

/-- **Section 5.6 finite geometric sum**:
$\sum_{k=0}^{n-1} (3/4)^k = 4 - 4(3/4)^n$. -/
theorem section5_trivial_cycle_geom_partial_sum (n : ℕ) :
    (∑ k ∈ range n, (3 / 4 : ℝ) ^ k) = 4 - 4 * (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- **Section 5.6 infinite geometric series**:
$\sum_{k=0}^{\infty} (3/4)^k = 4$. -/
theorem section5_trivial_cycle_geom_hasSum :
    HasSum (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) 4 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hlim : Tendsto (fun n : ℕ ↦ (4 : ℝ) - 4 * (3 / 4 : ℝ) ^ n) atTop (nhds 4) := by
    have hpow : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  exact hlim.congr fun n ↦ (section5_trivial_cycle_geom_partial_sum n).symm

/-- Open Collatz cycle conjecture assumed in Section 5.5: every periodic orbit of the
accelerated descending map on odd positive integers is the trivial fixed cycle at $1$. -/
def NoNontrivialOddCycle : Prop :=
  ∀ n x₀ : ℕ, IsOddCycle n x₀ → x₀ = 1

/-- `PaperLib.Nat.CollatzConjecture` implies `NoNontrivialOddCycle`. -/
theorem noNontrivialOddCycle_of_collatzConjecture (h : PaperLib.Nat.CollatzConjecture) :
    NoNontrivialOddCycle := by
  intro n x₀ hcyc
  obtain ⟨k, hk⟩ := (collatzConjecture_iff_descending.mp h) x₀ hcyc.1
  have hperiod : ∀ q : ℕ, descendingStep^[q * n] x₀ = x₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hcyc.2.2, ih]
  have hqn : k ≤ k * n := Nat.le_mul_of_pos_right k hcyc.2.1
  have hsplit : descendingStep^[k * n] x₀ = descendingStep^[k * n - k] (descendingStep^[k] x₀) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hqn]
  rw [hperiod k, hk, iterate_descendingStep_one] at hsplit
  exact hsplit

/-- **Lemma 11 (conditional on `NoNontrivialOddCycle`)**: along the descending sequence from an
odd positive integer $x$, no two iterates at distinct indices $i < j$ coincide unless they equal
$1$. -/
theorem lemma11_no_repeated_odds_except_one (hcycle : NoNontrivialOddCycle) {x i j : ℕ}
    (hx : Odd x) (hij : i < j)
    (heq : descendingStep^[j] x = descendingStep^[i] x) :
    descendingStep^[i] x = 1 := by
  set y := descendingStep^[i] x
  have hy_odd : Odd y := odd_iterate_descendingStep hx i
  have hsplit : j = (j - i) + i := by omega
  have hiter : descendingStep^[j - i] y = y := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, ← hsplit]
    exact heq
  exact hcycle (j - i) y ⟨hy_odd, by omega, hiter⟩

/-! ### 4. Asymptotic Ratio Estimation (`Lemma 12`, Section 6) -/

/-- **Lemma 12 (exact residue-class affine invariant)**: if two valid $n$-step ascending chains
$x_0 \Rightarrow \cdots \Rightarrow x_n$ and $y_0 \Rightarrow \cdots \Rightarrow y_n$ share the
doubling pattern $m_0, \dots, m_{n-1}$ with total doubling count $b_n = \sum_{h=0}^{n-1} m_h$,
then $2^{b_n} y_0 - 3^n y_n = 2^{b_n} x_0 - 3^n x_n$. -/
theorem lemma12_exact_affine_invariant {n : ℕ} {m x y : ℕ → ℕ}
    (hx : IsAscendingChain n m x) (hy : IsAscendingChain n m y) :
    let b := Nat.collatzExponentSum m n
    (2 : ℤ) ^ b * (y 0 : ℤ) - (3 : ℤ) ^ n * (y n : ℤ) =
      (2 : ℤ) ^ b * (x 0 : ℤ) - (3 : ℤ) ^ n * (x n : ℤ) := by
  intro b
  dsimp only [b]
  induction n with
  | zero => simp [Nat.collatzExponentSum_zero]
  | succ n ih =>
    have hx_n : IsAscendingChain n m x := fun k hk ↦ hx k (by omega)
    have hy_n : IsAscendingChain n m y := fun k hk ↦ hy k (by omega)
    have hstep_x := three_mul_ascendingStep_add_one (hx n (by omega)).1
    have hstep_y := three_mul_ascendingStep_add_one (hy n (by omega)).1
    rw [← (hx n (by omega)).2] at hstep_x
    rw [← (hy n (by omega)).2] at hstep_y
    have hih := ih hx_n hy_n
    rw [Nat.collatzExponentSum_succ, pow_add, pow_succ']
    zify at hstep_x hstep_y
    calc
      (2 : ℤ) ^ Nat.collatzExponentSum m n * (2 : ℤ) ^ m n * (y 0 : ℤ) -
          3 * (3 : ℤ) ^ n * (y (n + 1) : ℤ) =
        (2 : ℤ) ^ m n * ((2 : ℤ) ^ Nat.collatzExponentSum m n * (y 0 : ℤ) -
          (3 : ℤ) ^ n * (y n : ℤ)) +
          (3 : ℤ) ^ n * ((2 : ℤ) ^ m n * (y n : ℤ) - 3 * (y (n + 1) : ℤ)) := by ring
      _ = (2 : ℤ) ^ m n * ((2 : ℤ) ^ Nat.collatzExponentSum m n * (x 0 : ℤ) -
          (3 : ℤ) ^ n * (x n : ℤ)) +
          (3 : ℤ) ^ n * ((2 : ℤ) ^ m n * (x n : ℤ) - 3 * (x (n + 1) : ℤ)) := by
        rw [hih]
        have hd : (2 : ℤ) ^ m n * (y n : ℤ) - 3 * (y (n + 1) : ℤ) =
            (2 : ℤ) ^ m n * (x n : ℤ) - 3 * (x (n + 1) : ℤ) := by linarith
        rw [hd]
      _ = (2 : ℤ) ^ Nat.collatzExponentSum m n * (2 : ℤ) ^ m n * (x 0 : ℤ) -
          3 * (3 : ℤ) ^ n * (x (n + 1) : ℤ) := by ring

/-- **Lemma 12 (exact ratio error formula)**: along the arithmetic progression
$y_k(j) = x_k + 2^{b_k + 1} 3^{n - k} j$,
$\frac{y_0(j)}{y_n(j)} - \frac{3^n}{2^{b_n}} = \frac{2^{b_n} x_0 - 3^n x_n}{2^{b_n} y_n(j)}$. -/
theorem lemma12_shifted_family_ratio_error {n : ℕ} {m x : ℕ → ℕ}
    (hx₀ : Odd (x 0)) (hx : IsAscendingChain n m x) (j : ℕ) :
    let y : ℕ → ℕ := fun k ↦ x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j
    let b := Nat.collatzExponentSum m n
    (y 0 : ℝ) / (y n : ℝ) - (3 : ℝ) ^ n / (2 : ℝ) ^ b =
      ((2 : ℝ) ^ b * (x 0 : ℝ) - (3 : ℝ) ^ n * (x n : ℝ)) / ((2 : ℝ) ^ b * (y n : ℝ)) := by
  intro y b
  obtain ⟨hy_chain, -⟩ := lemma10_shifted_ascending_chain hx j
  have hinv := lemma12_exact_affine_invariant hx hy_chain
  have hinv_r : (2 : ℝ) ^ b * (y 0 : ℝ) - (3 : ℝ) ^ n * (y n : ℝ) =
      (2 : ℝ) ^ b * (x 0 : ℝ) - (3 : ℝ) ^ n * (x n : ℝ) := by
    exact_mod_cast hinv
  have hyn_pos : (0 : ℝ) < (y n : ℝ) := by
    have hxn_pos : 1 ≤ x n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · obtain ⟨r, hr⟩ := hx₀; omega
      · obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
        rw [(hx m' (by omega)).2]
        exact ascendingStep_pos (hx m' (by omega)).1
    have : 1 ≤ y n := by dsimp only [y]; omega
    exact_mod_cast this
  have h2ne : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hyne : (y n : ℝ) ≠ 0 := hyn_pos.ne'
  calc
    (y 0 : ℝ) / (y n : ℝ) - (3 : ℝ) ^ n / (2 : ℝ) ^ b =
        ((2 : ℝ) ^ b * (y 0 : ℝ) - (3 : ℝ) ^ n * (y n : ℝ)) / ((2 : ℝ) ^ b * (y n : ℝ)) := by
      field_simp
    _ = ((2 : ℝ) ^ b * (x 0 : ℝ) - (3 : ℝ) ^ n * (x n : ℝ)) / ((2 : ℝ) ^ b * (y n : ℝ)) := by
      rw [hinv_r]

/-- **Lemma 12 (forward asymptotic limit)**: as $j \to \infty$ along the congruence class
$y_n(j) = x_n + 2^{b_n + 1} j \equiv x_n \pmod{2^{b_n + 1}}$,
$y_0(j) / y_n(j) \to 3^n / 2^{b_n}$. -/
theorem lemma12_tendsto_ratio_forward {n : ℕ} {m x : ℕ → ℕ}
    (hx₀ : Odd (x 0)) (hx : IsAscendingChain n m x) :
    let y : ℕ → ℕ → ℕ :=
      fun j k ↦ x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j
    let b := Nat.collatzExponentSum m n
    Tendsto (fun j : ℕ ↦ (y j 0 : ℝ) / (y j n : ℝ)) atTop (nhds ((3 : ℝ) ^ n / (2 : ℝ) ^ b)) := by
  intro y b
  set C : ℝ := ((2 : ℝ) ^ b * (x 0 : ℝ) - (3 : ℝ) ^ n * (x n : ℝ)) / (2 : ℝ) ^ b
  have hyn_atTop : Tendsto (fun j : ℕ ↦ (y j n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge B
    refine ⟨N, fun j hj ↦ ?_⟩
    have hcoeff : 1 ≤ 2 ^ (b + 1) * 3 ^ (n - n) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.one_le_pow _ _ (by omega))
    have hle : N ≤ y j n := by
      dsimp only [y, b]
      nlinarith
    exact hN.trans (by exact_mod_cast hle)
  have herr : Tendsto (fun j : ℕ ↦ C / (y j n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hyn_atTop
  have hlim : Tendsto (fun j : ℕ ↦ (3 : ℝ) ^ n / (2 : ℝ) ^ b + C / (y j n : ℝ)) atTop
      (nhds ((3 : ℝ) ^ n / (2 : ℝ) ^ b)) := by
    simpa using tendsto_const_nhds.add herr
  refine hlim.congr fun j ↦ ?_
  have he := lemma12_shifted_family_ratio_error hx₀ hx j
  dsimp only [y, b, C] at he ⊢
  linarith [show ((2 : ℝ) ^ Nat.collatzExponentSum m n * (x 0 : ℝ) -
      (3 : ℝ) ^ n * (x n : ℝ)) / ((2 : ℝ) ^ Nat.collatzExponentSum m n *
      ((x n + 2 ^ (Nat.collatzExponentSum m n + 1) * 3 ^ (n - n) * j : ℕ) : ℝ)) =
    (((2 : ℝ) ^ Nat.collatzExponentSum m n * (x 0 : ℝ) -
      (3 : ℝ) ^ n * (x n : ℝ)) / (2 : ℝ) ^ Nat.collatzExponentSum m n) /
      ((x n + 2 ^ (Nat.collatzExponentSum m n + 1) * 3 ^ (n - n) * j : ℕ) : ℝ) by ring]

/-- **Lemma 12 (backward asymptotic limit)**: as $j \to \infty$ along the congruence class
$y_n(j) = x_n + 2^{b_n + 1} j \equiv x_n \pmod{2^{b_n + 1}}$,
$y_n(j) / y_0(j) \to 2^{b_n} / 3^n$. -/
theorem lemma12_tendsto_ratio_backward {n : ℕ} {m x : ℕ → ℕ}
    (hx₀ : Odd (x 0)) (hx : IsAscendingChain n m x) :
    let y : ℕ → ℕ → ℕ :=
      fun j k ↦ x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j
    let b := Nat.collatzExponentSum m n
    Tendsto (fun j : ℕ ↦ (y j n : ℝ) / (y j 0 : ℝ)) atTop (nhds ((2 : ℝ) ^ b / (3 : ℝ) ^ n)) := by
  intro y b
  have hfwd := lemma12_tendsto_ratio_forward hx₀ hx
  have hne : (3 : ℝ) ^ n / (2 : ℝ) ^ b ≠ 0 := by positivity
  have hinv := hfwd.inv₀ hne
  have hinv_val : ((3 : ℝ) ^ n / (2 : ℝ) ^ b)⁻¹ = (2 : ℝ) ^ b / (3 : ℝ) ^ n := by field_simp
  rw [hinv_val] at hinv
  refine hinv.congr fun j ↦ ?_
  dsimp only [y]
  rw [inv_div]

/-- **Section 6 logarithmic halving bound**: when $x_n$ descends in $n \ge 1$ steps to $x_0 = 1$
with total halving count $b_n$, $3^n x_n < 2^{b_n}$ and $\log_2(3^n x_n) < b_n$. -/
theorem section6_log_bound_of_origin_one {n xₙ : ℕ} (hn : 1 ≤ n) (hxₙ : Odd xₙ)
    (hreach : descendingStep^[n] xₙ = 1) :
    let b := Nat.collatzExponentSum (Nat.collatzExponentCode xₙ) n
    3 ^ n * xₙ < 2 ^ b ∧ Real.logb 2 ((3 : ℝ) ^ n * (xₙ : ℝ)) < (b : ℝ) := by
  intro b
  have haff := Nat.two_pow_mul_iterate_collatzSyracuseStep_eq xₙ n
  change 2 ^ b * descendingStep^[n] xₙ =
    3 ^ n * xₙ + Nat.collatzAffineOffset (Nat.collatzExponentCode xₙ) n at haff
  rw [hreach, mul_one] at haff
  have hoff_pos : 1 ≤ Nat.collatzAffineOffset (Nat.collatzExponentCode xₙ) n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.collatzAffineOffset_succ]
    have : 1 ≤ 2 ^ Nat.collatzExponentSum (Nat.collatzExponentCode xₙ) m := Nat.one_le_two_pow
    omega
  have hlt_nat : 3 ^ n * xₙ < 2 ^ b := by omega
  refine ⟨hlt_nat, ?_⟩
  have hxₙ_pos : (0 : ℝ) < (xₙ : ℝ) := by
    exact_mod_cast (by obtain ⟨r, hr⟩ := hxₙ; omega : 1 ≤ xₙ)
  have hlt_real : (3 : ℝ) ^ n * (xₙ : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast hlt_nat
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact hlt_real

/-- **Section 6 numerical examples**:
1. $26512143 \to [1] \to 39768215 \to [1] \to 59652323 \to [1] \to 89478485 \to [28] \to 1$ has
   $b_4 = 31$, and $2^{31} / 3^4 = 2147483648 / 81 > 26512143$.
2. Primitive $3$-step one-halving sequence ($j = 1$):
   $15 \to [1] \to 23 \to [1] \to 35 \to [1] \to 53$ with $b_3 = 3$. -/
theorem section6_examples :
    descendingStep^[4] 26512143 = 1 ∧
      Nat.collatzExponentSum (Nat.collatzExponentCode 26512143) 4 = 31 ∧
      (descendingStep 15 = 23 ∧ descendingStep 23 = 35 ∧ descendingStep 35 = 53) := by
  have h01 : descendingStep 26512143 = 39768215 := oneHalving_examples_h_eq_one.2.2.1
  have h12 : descendingStep 39768215 = 59652323 := oneHalving_examples_h_eq_one.2.2.2.1
  have h23 : descendingStep 59652323 = 89478485 := oneHalving_examples_h_eq_one.2.2.2.2.1
  have h34 : descendingStep 89478485 = 1 := oneHalving_examples_h_eq_one.2.2.2.2.2
  have hm0 : halvingCount 26512143 = 1 :=
    (descendingStep_unique (x := 26512143) (m := 1) (by decide : Odd 39768215) (by norm_num)).1.symm
  have hm1 : halvingCount 39768215 = 1 :=
    (descendingStep_unique (x := 39768215) (m := 1) (by decide : Odd 59652323) (by norm_num)).1.symm
  have hm2 : halvingCount 59652323 = 1 :=
    (descendingStep_unique (x := 59652323) (m := 1) (by decide : Odd 89478485) (by norm_num)).1.symm
  have hm3 : halvingCount 89478485 = 28 :=
    (descendingStep_unique (x := 89478485) (m := 28) (by decide : Odd 1) (by norm_num)).1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h01, h12, h23, h34]
  · rw [Nat.collatzExponentSum_def, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_zero]
    simp only [Nat.collatzExponentCode_def, Function.iterate_zero_apply,
      Function.iterate_succ_apply', ← descendingStep_def, ← halvingCount_eq_multiplicity,
      h01, h12, h23, hm0, hm1, hm2, hm3]
  · exact (descendingStep_unique (x := 15) (m := 1) (by decide : Odd 23) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 23) (m := 1) (by decide : Odd 35) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 35) (m := 1) (by decide : Odd 53) (by norm_num)).2.symm

/-! ### 5. Origin of Sequences (Section 7) -/

/-- **Section 7 (backward descent from terminal numbers)**: along any valid $n$-step ascending
chain $x_0 \Rightarrow \cdots \Rightarrow x_n$ ending at a terminal number $3 \mid x_n$, $x_n$ has
no valid ascending predecessors, no earlier term $x_k$ ($k < n$) is divisible by $3$, and
descending $k$ steps from $x_n$ recovers $x_{n - k}$ for every $k \le n$. -/
theorem section7_backward_from_terminal {n : ℕ} {m x : ℕ → ℕ}
    (hx : IsAscendingChain n m x) (h3 : 3 ∣ x n) :
    (∀ m', ¬ IsValidAscending m' (x n)) ∧
      (∀ k < n, ¬ 3 ∣ x k) ∧
      ∀ k ≤ n, descendingStep^[k] (x n) = x (n - k) := by
  refine ⟨not_isValidAscending_of_three_dvd h3, fun k hk ↦ (hx k hk).1.2.1, ?_⟩
  intro k hk
  have h0 := lemma10_descending_pattern hx 0 k hk
  simpa using h0

/-- **Section 7 (conditional convergence to origin $1$ for bounded orbits)**: assuming
`NoNontrivialOddCycle`, every odd positive integer $x$ whose descending trajectory is bounded
above reaches the origin $1$. -/
theorem section7_origin_convergence_of_noCycle_of_bddAbove (hcycle : NoNontrivialOddCycle)
    {x : ℕ} (hx : Odd x)
    (hbdd : BddAbove (Set.range fun k ↦ descendingStep^[k] x)) :
    ∃ k : ℕ, descendingStep^[k] x = 1 := by
  obtain ⟨B, hB⟩ := hbdd
  have hmaps : Set.MapsTo (fun k ↦ descendingStep^[k] x) (Set.univ : Set ℕ) (Set.Iic B) :=
    fun k _ ↦ hB ⟨k, rfl⟩
  have hnot_inj : ¬ Set.InjOn (fun k ↦ descendingStep^[k] x) (Set.univ : Set ℕ) := by
    intro hinj
    exact Set.infinite_univ (Set.Finite.of_injOn hmaps hinj (Set.finite_Iic B))
  rw [Set.InjOn] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, _, b, _, heq, hne⟩ := hnot_inj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, lemma11_no_repeated_odds_except_one hcycle hx hlt heq.symm⟩
  · exact ⟨b, lemma11_no_repeated_odds_except_one hcycle hx hgt heq⟩

end Papers.arxiv_2311_12038
