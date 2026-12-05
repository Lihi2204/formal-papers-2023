module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mark Edelman, Avigayil B. Helman, and Rasa Smidtaite, "Bifurcations and transition to chaos in
generalized fractional maps of the orders 0 < α < 1", arXiv:2303.02501 (v1), DOI
10.1063/5.0151812, https://arxiv.org/abs/2303.02501v1. Original paper copyright (c) 2023 Mark
Edelman, Avigayil B. Helman, and Rasa Smidtaite, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic

/-!
# Half-Cycle Algebraic Summation Identities for Asymptotic Period-$2^n$ Points

Formalizes the finite-sum index manipulations in Section 3 of `arXiv:2303.02501v1` for an
asymptotic period-$l$ point with $l = 2^n$ ($n \ge 1$) and $l$-periodic coefficients
`S : ℤ → ℝ` (`S (k + l) = S k`):

* `IsCycleEqs`: the system of difference equations defining an
  asymptotic period-$l$ cycle.
* `sum_halfCycle_diff`: telescoping half-cycle increment.
* `sum_halfCycle_lower_conv`, `sum_halfCycle_upper_conv`, `diff_halfCycle_eq_sumAll`: double-sum
  reindexing.
* `coeff_p_lt_i`, `coeff_p_eq_i`, `coeff_p_third_interval`, `coeff_p_fourth_interval`,
  `diff_halfCycle_eq_total1`: grouping coefficients by $p \in \{1, \dots, 2^n\}$.
* `sum_upper_half_eq_boundary_sub`, `sum_upper_half_eq_neg_of_sum_eq_zero`,
  `diff_halfCycle_eq_short_add_boundary`, `diff_halfCycle_eq_short_of_sum_eq_zero`: the exact
  half-cycle identities with explicit $\sum_{r=1}^{2^n} S_r$ boundary correction and the reduced
  form when $\sum_{r=1}^{2^n} S_r = 0$.

## Source correspondence

* `BifurcationsCSMar.tex` (, `arXiv:2303.02501v1`):
  - : `IsCycleEqs`.
  - --: `sum_halfCycle_diff`, `sum_halfCycle_lower_conv`,
    `sum_halfCycle_upper_conv`.
  - : `diff_halfCycle_eq_sumAll`.
  - --: `coeff_p_lt_i`, `coeff_p_eq_i`,
    `coeff_p_third_interval`, `coeff_p_fourth_interval`.
  - : `diff_halfCycle_eq_total1`.
  - , : `sum_upper_half_eq_boundary_sub`,
    `sum_upper_half_eq_neg_of_sum_eq_zero`, `diff_halfCycle_eq_short_add_boundary`,
    `diff_halfCycle_eq_short_of_sum_eq_zero`.

## Formalization Notes

Equations  and  rely on
($\sum_{r=1}^{2^n} S_r = 0$). This module records both the unconditional identity carrying the
explicit boundary term
`(∑ r ∈ Finset.Icc 1 (2 ^ n), S (r : ℤ)) * (∑ p ∈ Finset.Icc 1 (2 ^ (n - 1)), g (2 ^ (n - 1) + p))`
and the conditional form when that sum vanishes (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2303_02501

/-- Difference equations satisfied by an asymptotic period-`l` cycle
`x : ℕ → ℝ` with values `g j = G^0(x j)` and coefficients `S : ℤ → ℝ`:
for every $0 < m < l$,
$x_{m+1} - x_m = S_1 g_m + \sum_{j=1}^{m-1} S_{j+1} g_{m-j} + \sum_{j=m}^{l-1} S_{j+1} g_{m-j+l}$.
-/
def IsCycleEqs (S : ℤ → ℝ) (g x : ℕ → ℝ) (l : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < l →
    x (m + 1) - x m =
      S 1 * g m + ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) +
        ∑ j ∈ Finset.Ico m l, S ((j : ℤ) + 1) * g (m + l - j)

/-- Unfolding characterization of `IsCycleEqs`. -/
theorem isCycleEqs_iff (S : ℤ → ℝ) (g x : ℕ → ℝ) (l : ℕ) :
    IsCycleEqs S g x l ↔
      ∀ m : ℕ, 1 ≤ m → m < l →
        x (m + 1) - x m =
          S 1 * g m + ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) +
            ∑ j ∈ Finset.Ico m l, S ((j : ℤ) + 1) * g (m + l - j) := by
  exact Iff.rfl

private lemma sum_Ico_add_one_periodic {S : ℤ → ℝ} {l : ℕ}
    (hper : ∀ k : ℤ, S (k + l) = S k) (hl : 0 < l) (a : ℤ) :
    ∑ q ∈ Finset.Ico (a + 1) ((a + 1) + (l : ℤ)), S q =
      ∑ q ∈ Finset.Ico a (a + (l : ℤ)), S q := by
  have hl_pos : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr hl
  have hL : Finset.Ico (a + 1) ((a + 1) + (l : ℤ)) =
      Finset.Ico (a + 1) (a + (l : ℤ)) ∪ {a + (l : ℤ)} := by
    ext q; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
  have hR : Finset.Ico a (a + (l : ℤ)) =
      {a} ∪ Finset.Ico (a + 1) (a + (l : ℤ)) := by
    ext q; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hL, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton, hper a,
    hR, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton, add_comm]

private lemma sum_Icc_int_periodic {S : ℤ → ℝ} {l : ℕ} (hper : ∀ k : ℤ, S (k + l) = S k)
    (hl : 0 < l) (a : ℤ) :
    ∑ q ∈ Finset.Ico a (a + (l : ℤ)), S q = ∑ r ∈ Finset.Icc (1 : ℤ) (l : ℤ), S r := by
  have hconst : ∀ b : ℤ,
      ∑ q ∈ Finset.Ico b (b + (l : ℤ)), S q = ∑ q ∈ Finset.Ico 1 (1 + (l : ℤ)), S q := by
    intro b
    have hshift : ∀ z : ℤ,
        ∑ q ∈ Finset.Ico (1 + z) ((1 + z) + (l : ℤ)), S q =
          ∑ q ∈ Finset.Ico 1 (1 + (l : ℤ)), S q := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show (1 : ℤ) + ((n : ℤ) + 1) = (1 + (n : ℤ)) + 1 by ring,
          sum_Ico_add_one_periodic hper hl, ih]
      | pred n ih =>
        have hstep := sum_Ico_add_one_periodic hper hl (1 - (n : ℤ) - 1)
        rw [show (1 - (n : ℤ) - 1) + 1 = 1 + (-(n : ℤ)) by ring, ih] at hstep
        simpa [show (1 : ℤ) + (-((n : ℤ)) - 1) = 1 - (n : ℤ) - 1 by ring] using hstep.symm
    simpa using hshift (b - 1)
  rw [hconst a]
  congr 1
  ext q
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- **Telescoping half-cycle difference**:
$\sum_{m=i}^{i + 2^{n-1} - 1} (x_{m+1} - x_m) = x_{i + 2^{n-1}} - x_i$. -/
theorem sum_halfCycle_diff (x : ℕ → ℝ) (n i : ℕ) :
    ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), (x (m + 1) - x m) = x (i + 2 ^ (n - 1)) - x i := by
  have hbij : ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), (x (m + 1) - x m) =
      ∑ r ∈ Finset.range (2 ^ (n - 1)), (x (i + (r + 1)) - x (i + r)) := by
    refine Finset.sum_bij (fun m _ ↦ m - i) (fun m hm ↦ ?_)
      (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun r hr ↦ ?_) (fun m hm ↦ ?_)
    · rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · rw [Finset.mem_range] at hr
      exact ⟨i + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hm
      have hmi : i + (m - i) = m := by omega
      rw [← add_assoc, hmi]
  rw [hbij, Finset.sum_range_sub (fun r ↦ x (i + r)) (2 ^ (n - 1)), add_zero]

/-- **Lower convolution half-cycle reindexing**:
valid for `1 ≤ i ≤ 2 ^ (n - 1)`. -/
theorem sum_halfCycle_lower_conv (S : ℤ → ℝ) (g : ℕ → ℝ) {n i : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 2 ^ (n - 1)) :
    ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
        ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) =
      ∑ j ∈ Finset.Ico 1 i,
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) +
        ∑ j ∈ Finset.Ico i (i + 2 ^ (n - 1) - 1),
          g j * ∑ m ∈ Finset.Ico (j + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  have hswap : ∀ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
      ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) =
        ∑ j ∈ Finset.Ico 1 m, S ((m : ℤ) - (j : ℤ) + 1) * g j := by
    intro m hm
    refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · rw [Finset.mem_Ico] at hk
      exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hj
      have hmj : (m : ℤ) - ((m - j : ℕ) : ℤ) + 1 = (j : ℤ) + 1 := by omega
      rw [hmj]
  rw [Finset.sum_congr rfl hswap]
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  rw [Finset.sum_sigma']
  have hL :
      ∑ p ∈ (Finset.Ico i (i + 2 ^ (n - 1))).sigma (fun m ↦ Finset.Ico 1 m),
          S ((p.1 : ℤ) - (p.2 : ℤ) + 1) * g p.2 =
        ∑ p ∈ (Finset.Ico 1 (i + 2 ^ (n - 1) - 1)).sigma
            (fun j ↦ Finset.Ico (max i (j + 1)) (i + 2 ^ (n - 1))),
          S ((p.2 : ℤ) - (p.1 : ℤ) + 1) * g p.1 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hp ⊢; omega
    · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h; aesop
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Ico]; omega, rfl⟩
  have hsig := (Finset.sum_sigma' (Finset.Ico 1 (i + 2 ^ (n - 1) - 1))
    (fun j ↦ Finset.Ico (max i (j + 1)) (i + 2 ^ (n - 1)))
    (fun j m ↦ S ((m : ℤ) - (j : ℤ) + 1) * g j)).symm
  rw [hL, hsig]
  have hpartition : Finset.Ico 1 (i + 2 ^ (n - 1) - 1) =
      Finset.Ico 1 i ∪ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hpartition, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Ico] at hj1 hj2; omega)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show max i (j + 1) = i by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show max i (j + 1) = j + 1 by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Upper convolution half-cycle reindexing**:
valid for `1 ≤ n` and `1 ≤ i ≤ 2 ^ (n - 1)`. -/
theorem sum_halfCycle_upper_conv (S : ℤ → ℝ) (g : ℕ → ℝ) {n i : ℕ}
    (hn : 1 ≤ n) (hi0 : 1 ≤ i) (hi : i ≤ 2 ^ (n - 1)) :
    ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
        ∑ j ∈ Finset.Ico m (2 ^ n), S ((j : ℤ) + 1) * g (m + 2 ^ n - j) =
      ∑ j ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1),
          g j * ∑ m ∈ Finset.Ico i j, S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) +
        ∑ j ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) := by
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [this, pow_succ, mul_two]
  have hswap : ∀ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
      ∑ j ∈ Finset.Ico m (2 ^ n), S ((j : ℤ) + 1) * g (m + 2 ^ n - j) =
        ∑ j ∈ Finset.Ico (m + 1) (2 ^ n + 1),
          S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) * g j := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    refine Finset.sum_bij (fun j _ ↦ m + 2 ^ n - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · rw [Finset.mem_Ico] at hk
      exact ⟨m + 2 ^ n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hj
      have hjle : j ≤ m + 2 ^ n := by omega
      have hmj : (m : ℤ) - ((m + 2 ^ n - j : ℕ) : ℤ) + (2 ^ n : ℤ) + 1 = (j : ℤ) + 1 := by
        rw [Nat.cast_sub hjle]
        push_cast
        ring
      rw [hmj]
  rw [Finset.sum_congr rfl hswap, Finset.sum_sigma']
  have hL :
      ∑ p ∈ (Finset.Ico i (i + 2 ^ (n - 1))).sigma (fun m ↦ Finset.Ico (m + 1) (2 ^ n + 1)),
          S ((p.1 : ℤ) - (p.2 : ℤ) + (2 ^ n : ℤ) + 1) * g p.2 =
        ∑ p ∈ (Finset.Ico (i + 1) (2 ^ n + 1)).sigma
            (fun j ↦ Finset.Ico i (min j (i + 2 ^ (n - 1)))),
          S ((p.2 : ℤ) - (p.1 : ℤ) + (2 ^ n : ℤ) + 1) * g p.1 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hp ⊢; omega
    · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h; aesop
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Ico]; omega, rfl⟩
  have hsig := (Finset.sum_sigma' (Finset.Ico (i + 1) (2 ^ n + 1))
    (fun j ↦ Finset.Ico i (min j (i + 2 ^ (n - 1))))
    (fun j m ↦ S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) * g j)).symm
  rw [hL, hsig]
  have hpartition : Finset.Ico (i + 1) (2 ^ n + 1) =
      Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) ∪ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hpartition, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Ico] at hj1 hj2; omega)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show min j (i + 2 ^ (n - 1)) = j by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show min j (i + 2 ^ (n - 1)) = i + 2 ^ (n - 1) by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Expanded five-sum half-cycle identity**:
valid for `1 ≤ n`, `1 ≤ i ≤ 2 ^ (n - 1)`, and any asymptotic period-$2^n$ cycle `IsCycleEqs`. -/
theorem diff_halfCycle_eq_sumAll (S : ℤ → ℝ) (g x : ℕ → ℝ) {n i : ℕ}
    (hn : 1 ≤ n) (hi0 : 1 ≤ i) (hi : i ≤ 2 ^ (n - 1)) (heqs : IsCycleEqs S g x (2 ^ n)) :
    x (i + 2 ^ (n - 1)) - x i =
      ∑ j ∈ Finset.Ico i (i + 2 ^ (n - 1)), g j * S 1 +
        ∑ j ∈ Finset.Ico 1 i,
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) +
        ∑ j ∈ Finset.Ico i (i + 2 ^ (n - 1) - 1),
          g j * ∑ m ∈ Finset.Ico (j + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) +
        ∑ j ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1),
          g j * ∑ m ∈ Finset.Ico i j, S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) +
        ∑ j ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) := by
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [this, pow_succ, mul_two]
  rw [← sum_halfCycle_diff x n i]
  have hcongr : ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), (x (m + 1) - x m) =
      ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
        (S 1 * g m + ∑ j ∈ Finset.Ico 1 m, S ((j : ℤ) + 1) * g (m - j) +
          ∑ j ∈ Finset.Ico m (2 ^ n), S ((j : ℤ) + 1) * g (m + 2 ^ n - j)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    exact heqs m (by omega) (by omega)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_halfCycle_lower_conv S g hi0 hi, sum_halfCycle_upper_conv S g hn hi0 hi]
  have hfirst : ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S 1 * g m =
      ∑ j ∈ Finset.Ico i (i + 2 ^ (n - 1)), g j * S 1 :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [hfirst]
  ring

/-- Coefficient grouping for $0 < p < i$: across the five sums in
, only the second sum contributes a `g p` term. -/
theorem coeff_p_lt_i (S : ℤ → ℝ) (g : ℕ → ℝ) {n i p : ℕ} (hp : 1 ≤ p) (hpi : p < i) :
    (if p ∈ Finset.Ico i (i + 2 ^ (n - 1)) then g p * S 1 else 0) +
        (if p ∈ Finset.Ico 1 i then
          g p * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1)
        else 0) +
        (if p ∈ Finset.Ico i (i + 2 ^ (n - 1) - 1) then
          g p * ∑ m ∈ Finset.Ico (p + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1)
        else 0) +
        (if p ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) then
          g p * ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1)
        else 0) +
        (if p ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) then
          g p * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)),
            S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1)
        else 0) =
      g p * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1) := by
  have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hp1 : p ∉ Finset.Ico i (i + 2 ^ (n - 1)) := by simp [Finset.mem_Ico]; omega
  have hp2 : p ∈ Finset.Ico 1 i := Finset.mem_Ico.mpr ⟨hp, hpi⟩
  have hp3 : p ∉ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by simp [Finset.mem_Ico]; omega
  have hp4 : p ∉ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) := by simp [Finset.mem_Ico]; omega
  have hp5 : p ∉ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by simp [Finset.mem_Ico]; omega
  simp [hp1, hp2, hp3, hp4, hp5]

/-- Coefficient grouping at $p = i$. -/
theorem coeff_p_eq_i (S : ℤ → ℝ) (g : ℕ → ℝ) (n i : ℕ) :
    g i * (S 1 + ∑ m ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (i : ℤ) + 1)) =
      g i * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (i : ℤ) + 1) := by
  have hsplit := Finset.sum_eq_sum_Ico_succ_bot
    (lt_add_of_pos_right i (Nat.two_pow_pos (n - 1)))
    (fun m ↦ S ((m : ℤ) - (i : ℤ) + 1))
  simp only [sub_self, zero_add] at hsplit
  rw [← hsplit]

/-- Coefficient grouping for $i < p \le i + 2^{n-1} - 2$. -/
theorem coeff_p_third_interval (S : ℤ → ℝ) (g : ℕ → ℝ) {n i p : ℕ}
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hpi : i < p)
    (hpmax : p < i + 2 ^ (n - 1) - 1) :
    g p * (S 1 + ∑ m ∈ Finset.Ico (p + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1) +
        ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1)) =
      g p * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1) := by
  have hcongr : ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1) =
      ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1 = ((m : ℤ) - (p : ℤ) + 1) + (2 ^ n : ℤ) by ring,
      hper]
  rw [hcongr]
  have hpart : Finset.Ico i (i + 2 ^ (n - 1)) =
      Finset.Ico i p ∪ Finset.Ico p (i + 2 ^ (n - 1)) := by
    ext m; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  rw [hpart, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Ico] at hm1 hm2; omega)]
  have htail := Finset.sum_eq_sum_Ico_succ_bot (by omega : p < i + 2 ^ (n - 1))
    (fun m ↦ S ((m : ℤ) - (p : ℤ) + 1))
  simp only [sub_self, zero_add] at htail
  rw [htail]
  ring

/-- Coefficient grouping at $p = i + 2^{n-1} - 1$. -/
theorem coeff_p_fourth_interval (S : ℤ → ℝ) (g : ℕ → ℝ) {n i : ℕ}
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) :
    let p := i + 2 ^ (n - 1) - 1
    g p * (S 1 + ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1)) =
      g p * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (p : ℤ) + 1) := by
  intro p
  have hcongr : ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1) =
      ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1 = ((m : ℤ) - (p : ℤ) + 1) + (2 ^ n : ℤ) by ring,
      hper]
  rw [hcongr]
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hp_eq : p + 1 = i + 2 ^ (n - 1) := by dsimp [p]; omega
  have hpart : Finset.Ico i (i + 2 ^ (n - 1)) = Finset.Ico i p ∪ {p} := by
    ext m; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hpart, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_singleton, sub_self,
    zero_add, add_comm (S 1)]

private lemma sum_filter_eq_sum_Icc_helper (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (f : ℕ → ℝ) :
    ∑ j ∈ A, f j = ∑ j ∈ Finset.Icc 1 N, if j ∈ A then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  exact ⟨fun hj ↦ Finset.mem_filter.mpr ⟨hsub hj, hj⟩, fun hj ↦ (Finset.mem_filter.mp hj).2⟩

/-- **Collected half-cycle sum identity**:
valid unconditionally for any `2 ^ n`-periodic `S`, `1 ≤ n`, `1 ≤ i ≤ 2 ^ (n - 1)`, and
`IsCycleEqs S g x (2 ^ n)`. -/
theorem diff_halfCycle_eq_total1 (S : ℤ → ℝ) (g x : ℕ → ℝ) {n i : ℕ}
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hn : 1 ≤ n) (hi0 : 1 ≤ i)
    (hi : i ≤ 2 ^ (n - 1)) (heqs : IsCycleEqs S g x (2 ^ n)) :
    x (i + 2 ^ (n - 1)) - x i =
      ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) +
        ∑ j ∈ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  rw [diff_halfCycle_eq_sumAll S g x hn hi0 hi heqs]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [this, pow_succ, mul_two]
  have hper_upper1 :
      ∑ j ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1),
          g j * ∑ m ∈ Finset.Ico i j, S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) =
        ∑ j ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1),
          g j * ∑ m ∈ Finset.Ico i j, S ((m : ℤ) - (j : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (g j * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [show (m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1 = ((m : ℤ) - (j : ℤ) + 1) + (2 ^ n : ℤ) by ring,
      hper]
  have hper_upper2 :
      ∑ j ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1) =
        ∑ j ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (g j * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [show (m : ℤ) - (j : ℤ) + (2 ^ n : ℤ) + 1 = ((m : ℤ) - (j : ℤ) + 1) + (2 ^ n : ℤ) by ring,
      hper]
  rw [hper_upper1, hper_upper2]
  have hs1 := sum_filter_eq_sum_Icc_helper (2 ^ n) (Finset.Ico i (i + 2 ^ (n - 1)))
    (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega) (fun j ↦ g j * S 1)
  have hs2 := sum_filter_eq_sum_Icc_helper (2 ^ n) (Finset.Ico 1 i)
    (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
    (fun j ↦ g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1))
  have hs3 := sum_filter_eq_sum_Icc_helper (2 ^ n) (Finset.Ico i (i + 2 ^ (n - 1) - 1))
    (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
    (fun j ↦ g j * ∑ m ∈ Finset.Ico (j + 1) (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1))
  have hs4 := sum_filter_eq_sum_Icc_helper (2 ^ n) (Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1))
    (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
    (fun j ↦ g j * ∑ m ∈ Finset.Ico i j, S ((m : ℤ) - (j : ℤ) + 1))
  have hs5 := sum_filter_eq_sum_Icc_helper (2 ^ n) (Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1))
    (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
    (fun j ↦ g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1))
  rw [hs1, hs2, hs3, hs4, hs5, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hrhs_merge :
      (∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) +
        ∑ j ∈ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1)) =
        ∑ j ∈ Finset.Icc 1 (2 ^ n),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
    have hunion : Finset.Icc 1 (2 ^ n) =
        Finset.Icc 1 (2 ^ (n - 1)) ∪ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega)]
  rw [hrhs_merge]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  by_cases hp1 : p < i
  · have hmem1 : p ∉ Finset.Ico i (i + 2 ^ (n - 1)) := by simp [Finset.mem_Ico]; omega
    have hmem2 : p ∈ Finset.Ico 1 i := by simp [Finset.mem_Ico]; omega
    have hmem3 : p ∉ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by simp [Finset.mem_Ico]; omega
    have hmem4 : p ∉ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) := by simp [Finset.mem_Ico]; omega
    have hmem5 : p ∉ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by simp [Finset.mem_Ico]; omega
    simp [hmem1, hmem2, hmem3, hmem4, hmem5]
  · by_cases hp2 : p = i
    · subst hp2
      have hmem1 : p ∈ Finset.Ico p (p + 2 ^ (n - 1)) := by
        simp [Finset.mem_Ico]
      have hmem2 : p ∉ Finset.Ico 1 p := by simp [Finset.mem_Ico]
      have hmem4 : p ∉ Finset.Ico (p + 1) (p + 2 ^ (n - 1) + 1) := by simp [Finset.mem_Ico]
      have hmem5 : p ∉ Finset.Ico (p + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by simp [Finset.mem_Ico]
      by_cases hn1 : n = 1
      · subst hn1
        have hmem3 : p ∉ Finset.Ico p (p + 2 ^ (1 - 1) - 1) := by simp
        simp only [hmem1, hmem2, hmem3, hmem4, hmem5, ↓reduceIte, add_zero]
        have heq : Finset.Ico p (p + 1) = {p} := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        simp [heq]
      · have htwo : 2 ≤ 2 ^ (n - 1) := by
          have : 1 ≤ n - 1 := by omega
          calc
            2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) this
        have hmem3 : p ∈ Finset.Ico p (p + 2 ^ (n - 1) - 1) := by simp [Finset.mem_Ico]; omega
        simp only [hmem1, hmem2, hmem3, hmem4, hmem5, ↓reduceIte, add_zero]
        rw [← mul_add, coeff_p_eq_i]
    · by_cases hp3 : p < i + 2 ^ (n - 1)
      · have hmem1 : p ∈ Finset.Ico i (i + 2 ^ (n - 1)) := by simp [Finset.mem_Ico]; omega
        have hmem2 : p ∉ Finset.Ico 1 i := by simp [Finset.mem_Ico]; omega
        have hmem4 : p ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) := by
          simp [Finset.mem_Ico]; omega
        have hmem5 : p ∉ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by
          simp [Finset.mem_Ico]; omega
        have hcongr : ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1) =
            ∑ m ∈ Finset.Ico i p, S ((m : ℤ) - (p : ℤ) + 1) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [show (m : ℤ) - (p : ℤ) + (2 ^ n : ℤ) + 1 =
              ((m : ℤ) - (p : ℤ) + 1) + (2 ^ n : ℤ) by ring, hper]
        by_cases hp_last : p = i + 2 ^ (n - 1) - 1
        · have hmem3 : p ∉ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by simp [Finset.mem_Ico]; omega
          simp only [hmem1, hmem2, hmem3, hmem4, hmem5, ↓reduceIte, add_zero]
          rw [← mul_add, ← hcongr]
          have hf := coeff_p_fourth_interval S g hper (i := i)
          dsimp only at hf
          rw [← hp_last] at hf
          exact hf
        · have hmem3 : p ∈ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by
            simp [Finset.mem_Ico]; omega
          simp only [hmem1, hmem2, hmem3, hmem4, hmem5, ↓reduceIte, add_zero]
          rw [← mul_add, ← mul_add, ← hcongr]
          have hpow1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
          exact coeff_p_third_interval S g hper (by omega) (by omega)
      · by_cases hp4 : p = i + 2 ^ (n - 1)
        · subst hp4
          have hmem1 : i + 2 ^ (n - 1) ∉ Finset.Ico i (i + 2 ^ (n - 1)) := by
            simp [Finset.mem_Ico]
          have hmem2 : i + 2 ^ (n - 1) ∉ Finset.Ico 1 i := by simp [Finset.mem_Ico]
          have hmem3 : i + 2 ^ (n - 1) ∉ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by
            simp [Finset.mem_Ico]
          have hmem4 : i + 2 ^ (n - 1) ∈ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) := by
            have hpow1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
            simp [Finset.mem_Ico]; omega
          have hmem5 : i + 2 ^ (n - 1) ∉ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by
            simp [Finset.mem_Ico]
          simp [hmem1, hmem2, hmem3, hmem4, hmem5]
        · have hmem1 : p ∉ Finset.Ico i (i + 2 ^ (n - 1)) := by simp [Finset.mem_Ico]; omega
          have hmem2 : p ∉ Finset.Ico 1 i := by simp [Finset.mem_Ico]; omega
          have hmem3 : p ∉ Finset.Ico i (i + 2 ^ (n - 1) - 1) := by simp [Finset.mem_Ico]; omega
          have hmem4 : p ∉ Finset.Ico (i + 1) (i + 2 ^ (n - 1) + 1) := by
            simp [Finset.mem_Ico]; omega
          have hmem5 : p ∈ Finset.Ico (i + 2 ^ (n - 1) + 1) (2 ^ n + 1) := by
            simp [Finset.mem_Ico]; omega
          simp [hmem1, hmem2, hmem3, hmem4, hmem5]

/-- **Upper half-cycle shift identity with exact boundary term**:
for any `2^n`-periodic `S`,
$\sum_{j=2^{n-1}+1}^{2^n} g_j \sum_{m=i}^{i+2^{n-1}-1} S_{m-j+1} =
(\sum_{r=1}^{2^n} S_r)(\sum_{p=1}^{2^{n-1}} g_{2^{n-1}+p}) -
\sum_{j=1}^{2^{n-1}} g_{2^{n-1}+j} \sum_{m=i}^{i+2^{n-1}-1} S_{m-j+1}$. -/
theorem sum_upper_half_eq_boundary_sub (S : ℤ → ℝ) (g : ℕ → ℝ) {n : ℕ} (i : ℕ)
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n),
        g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) =
      (∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r) *
          (∑ p ∈ Finset.Icc 1 (2 ^ (n - 1)), g (2 ^ (n - 1) + p)) -
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          g (2 ^ (n - 1) + j) *
            ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  set K : ℕ := 2 ^ (n - 1) with hK_def
  have hpow : 2 ^ n = K + K := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hK_def]
    conv_lhs => rw [this, pow_succ, mul_two]
  have hshift_j :
      ∑ j ∈ Finset.Icc (K + 1) (2 ^ n),
          g j * ∑ m ∈ Finset.Ico i (i + K), S ((m : ℤ) - (j : ℤ) + 1) =
        ∑ p ∈ Finset.Icc 1 K,
          g (K + p) *
            ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) (i : ℤ), S (q - (p : ℤ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j - K) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun p hp ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · rw [Finset.mem_Icc] at hp
      exact ⟨K + p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hj
      have hj_eq : K + (j - K) = j := by omega
      rw [hj_eq]
      congr 1
      refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - (K : ℤ)) (fun m hm ↦ ?_)
        (fun m₁ _ m₂ _ h ↦ by omega) (fun q hq ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_Ico] at hm ⊢; omega
      · rw [Finset.mem_Ico] at hq
        exact ⟨(q + (K : ℤ)).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hm
        have hKj : K ≤ j := by omega
        have hsub : ((j - K : ℕ) : ℤ) = (j : ℤ) - (K : ℤ) := Nat.cast_sub hKj
        rw [hsub]
        congr 1
        ring
  rw [hshift_j]
  have hinner : ∀ p ∈ Finset.Icc (1 : ℕ) K,
      ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) (i : ℤ), S (q - (p : ℤ) + 1) =
        ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r -
          ∑ m ∈ Finset.Ico i (i + K), S ((m : ℤ) - (p : ℤ) + 1) := by
    intro p _
    have hsplit_q :
        ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) ((i : ℤ) + (K : ℤ)),
            S (q - (p : ℤ) + 1) =
          ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) (i : ℤ), S (q - (p : ℤ) + 1) +
            ∑ q ∈ Finset.Ico (i : ℤ) ((i : ℤ) + (K : ℤ)), S (q - (p : ℤ) + 1) := by
      have hunion : Finset.Ico ((i : ℤ) - (K : ℤ)) ((i : ℤ) + (K : ℤ)) =
          Finset.Ico ((i : ℤ) - (K : ℤ)) (i : ℤ) ∪
            Finset.Ico (i : ℤ) ((i : ℤ) + (K : ℤ)) := by
        ext q; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      rw [hunion, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega)]
    have hfull :
        ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) ((i : ℤ) + (K : ℤ)),
            S (q - (p : ℤ) + 1) =
          ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r := by
      have hreidx :
          ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) ((i : ℤ) + (K : ℤ)),
              S (q - (p : ℤ) + 1) =
            ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ) - (p : ℤ) + 1)
                (((i : ℤ) - (K : ℤ) - (p : ℤ) + 1) + ((2 ^ n : ℕ) : ℤ)), S q := by
        refine Finset.sum_bij (fun q _ ↦ q - (p : ℤ) + 1) (fun q hq ↦ ?_)
          (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hq ⊢
          have h2n' : ((2 ^ n : ℕ) : ℤ) = (K : ℤ) + (K : ℤ) := by exact_mod_cast hpow
          omega
        · rw [Finset.mem_Ico] at hk
          have h2n' : ((2 ^ n : ℕ) : ℤ) = (K : ℤ) + (K : ℤ) := by exact_mod_cast hpow
          exact ⟨k + (p : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ring⟩
      rw [hreidx]
      simpa using sum_Icc_int_periodic hper (Nat.two_pow_pos n) ((i : ℤ) - (K : ℤ) - (p : ℤ) + 1)
    have hnat_eq : ∑ q ∈ Finset.Ico (i : ℤ) ((i : ℤ) + (K : ℤ)), S (q - (p : ℤ) + 1) =
        ∑ m ∈ Finset.Ico i (i + K), S ((m : ℤ) - (p : ℤ) + 1) := by
      refine Finset.sum_bij (fun q _ ↦ q.toNat) (fun q hq ↦ ?_)
        (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun m hm ↦ ?_) (fun q hq ↦ ?_)
      · rw [Finset.mem_Ico] at hq ⊢; omega
      · rw [Finset.mem_Ico] at hq₁ hq₂; omega
      · rw [Finset.mem_Ico] at hm
        exact ⟨(m : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Int.toNat_natCast m⟩
      · rw [Finset.mem_Ico] at hq
        congr 1; omega
    linarith
  calc
    ∑ p ∈ Finset.Icc 1 K,
        g (K + p) *
          ∑ q ∈ Finset.Ico ((i : ℤ) - (K : ℤ)) (i : ℤ), S (q - (p : ℤ) + 1)
        = ∑ p ∈ Finset.Icc 1 K,
            (g (K + p) * ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r -
              g (K + p) *
                ∑ m ∈ Finset.Ico i (i + K), S ((m : ℤ) - (p : ℤ) + 1)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hinner p hp, mul_sub]
    _ = (∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r) *
          (∑ p ∈ Finset.Icc 1 K, g (K + p)) -
        ∑ j ∈ Finset.Icc 1 K,
          g (K + j) *
            ∑ m ∈ Finset.Ico i (i + K), S ((m : ℤ) - (j : ℤ) + 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]

/-- Reduced  identity when $\sum_{r=1}^{2^n} S_r = 0$. -/
theorem sum_upper_half_eq_neg_of_sum_eq_zero (S : ℤ → ℝ) (g : ℕ → ℝ) {n : ℕ} (i : ℕ)
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hn : 1 ≤ n)
    (hsum : ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r = 0) :
    ∑ j ∈ Finset.Icc (2 ^ (n - 1) + 1) (2 ^ n),
        g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) =
      -∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
        g (2 ^ (n - 1) + j) *
          ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  rw [sum_upper_half_eq_boundary_sub S g i hper hn, hsum, zero_mul, zero_sub]

/-- **General half-cycle difference identity with explicit boundary term** (combination of
 and ). -/
theorem diff_halfCycle_eq_short_add_boundary (S : ℤ → ℝ) (g x : ℕ → ℝ) {n i : ℕ}
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hn : 1 ≤ n) (hi0 : 1 ≤ i)
    (hi : i ≤ 2 ^ (n - 1)) (heqs : IsCycleEqs S g x (2 ^ n)) :
    x (i + 2 ^ (n - 1)) - x i =
      (∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r) *
          (∑ p ∈ Finset.Icc 1 (2 ^ (n - 1)), g (2 ^ (n - 1) + p)) +
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          (g j - g (2 ^ (n - 1) + j)) *
            ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  rw [diff_halfCycle_eq_total1 S g x hper hn hi0 hi heqs,
    sum_upper_half_eq_boundary_sub S g i hper hn]
  have hsub :
      ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          g j * ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) -
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          g (2 ^ (n - 1) + j) *
            ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) =
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
          (g j - g (2 ^ (n - 1) + j)) *
            ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
  linarith

/-- **Half-cycle difference identity**, holding whenever
$\sum_{r=1}^{2^n} S_r = 0$:
$x_{i+2^{n-1}} - x_i = \sum_{j=1}^{2^{n-1}} [g_j - g_{2^{n-1}+j}]
\sum_{m=i}^{i+2^{n-1}-1} S_{m-j+1}$. -/
theorem diff_halfCycle_eq_short_of_sum_eq_zero (S : ℤ → ℝ) (g x : ℕ → ℝ) {n i : ℕ}
    (hper : ∀ k : ℤ, S (k + (2 ^ n : ℤ)) = S k) (hn : 1 ≤ n) (hi0 : 1 ≤ i)
    (hi : i ≤ 2 ^ (n - 1)) (heqs : IsCycleEqs S g x (2 ^ n))
    (hsum : ∑ r ∈ Finset.Icc (1 : ℤ) (2 ^ n : ℤ), S r = 0) :
    x (i + 2 ^ (n - 1)) - x i =
      ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)),
        (g j - g (2 ^ (n - 1) + j)) *
          ∑ m ∈ Finset.Ico i (i + 2 ^ (n - 1)), S ((m : ℤ) - (j : ℤ) + 1) := by
  rw [diff_halfCycle_eq_short_add_boundary S g x hper hn hi0 hi heqs, hsum, zero_mul, zero_add]

end Papers.arxiv_2303_02501
