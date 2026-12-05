module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v1), https://arxiv.org/abs/2304.08501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08501.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# Section 3 Inequalities and Sum-Distribution Lower Bounds for Two $n$-Sided Dice

This module formalizes the analytic inequalities and sum-distribution lower bounds from Section 3 of
Asgarli, Hartglass, Ostrov, and Walden (`arXiv:2304.08501v1`):

- **AM-GM bound on $c_{n+1}$**: $c_{n+1} \ge 2\sqrt{c_2 c_{2n}}$ for $n \ge 2$
  and nonnegative weights, together with its exact equality characterization
  $p_i q_{n+1-i} = 0$ on interior indices and $p_1 q_n = p_n q_1$.
- **Unattainability of uniform sums**: no pair of probability dice on $n \ge 2$ sides yields a
  uniform sum distribution, so `twoDiceUniformDist n p q > 0`.
- **Cauchy-Schwarz partition (`\Omega` and $\sum c_j^2$ vs. $s$)**: the finset `omegaSet n` of
  remaining sums $\{2, \dots, 2n\} \setminus \{2, n + 1, 2n\}$, finite Cauchy-Schwarz with its
  constant-vector equality condition, and the bound
  $(2n - 4) \sum_{j \in \Omega} c_j^2 \ge (1 - s)^2$ valid for all $n \ge 2$.
- **Parabolic bound**: for $x, y, z \ge 0$ with
  $z \ge 2\sqrt{xy}$ and $x + y + z = k$, $x^2 + y^2 + z^2 \ge \frac{3}{8}(x + y + z)^2$ with
  unique equality $x = y = k/4$, $z = k/2$.
- **Optimal sum-distribution bounds**: $\sum_{j=2}^{2n} c_j^2 \ge \frac{3}{2(3n-2)}$ and
  $D \ge \frac{1}{2(2n-1)(3n-2)}$, with exact characterization of the unique optimal sum
  distribution $(c_j)_{j=2}^{2n}$.

## Main declarations

- `Papers.arxiv_2304_08501.twoDiceSumProb_succ_ge_two_sqrt`
- `Papers.arxiv_2304_08501.twoDiceSumProb_succ_eq_two_sqrt_iff`
- `Papers.arxiv_2304_08501.not_twoDiceSumProb_uniform`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_pos`
- `Papers.arxiv_2304_08501.omegaSet`
- `Papers.arxiv_2304_08501.sq_sum_le_card_mul_sum_sq`
- `Papers.arxiv_2304_08501.sq_sum_eq_card_mul_sum_sq_iff`
- `Papers.arxiv_2304_08501.sum_sq_ge_three_eighths_sq`
- `Papers.arxiv_2304_08501.sum_sq_eq_three_eighths_sq_iff`
- `Papers.arxiv_2304_08501.sum_sq_twoDiceSumProb_ge_parabola`
- `Papers.arxiv_2304_08501.sum_sq_twoDiceSumProb_eq_parabola_iff`
- `Papers.arxiv_2304_08501.not_sum_sq_twoDiceSumProb_eq_parabola_iff_without_end_eq`
- `Papers.arxiv_2304_08501.sum_sq_twoDiceSumProb_ge`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_ge`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_eq_min_iff_sumProb`

## Source correspondence

- `main.tex`:
  - Section 3, Lemma : `twoDiceSumProb_succ_ge_two_sqrt`,
    `twoDiceSumProb_succ_eq_two_sqrt_iff`.
  - Section 3, unattainability of uniform sums: `not_twoDiceSumProb_uniform`,
    `twoDiceUniformDist_pos`.
  - Section 3, Cauchy-Schwarz and $\Omega$-partition: `omegaSet`,
    `sq_sum_le_card_mul_sum_sq`, `sq_sum_eq_card_mul_sum_sq_iff`,
    `sum_omegaSet_twoDiceSumProb`, `two_mul_sub_four_mul_sum_sq_omegaSet_ge`.
  - Section 3, Lemma : `sum_sq_ge_three_eighths_sq`,
    `sum_sq_eq_three_eighths_sq_iff`.
  - Section 3, combined parabolic lower bound and equality characterization (`main.tex:214-218`):
    `sum_sq_twoDiceSumProb_ge_parabola`, `sum_sq_twoDiceSumProb_eq_parabola_iff`,
    `not_sum_sq_twoDiceSumProb_eq_parabola_iff_without_end_eq`.
  - Section 3, combined lower bounds and optimal $c_j$ conditions:
    `sum_sq_twoDiceSumProb_ge`, `twoDiceUniformDist_ge`,
    `twoDiceUniformDist_eq_min_iff_sumProb`.

## Formalization Notes

- In `main.tex:218` (`arXiv:2304.08501v1`), the equality
  characterization for
  $\sum_{j=2}^{2n} c_j^2 \ge \frac{3}{8} s^2 + \frac{1}{2n-4}(1 - s)^2$ states that equality holds
  if and only if $c_i = c_j$ for all $i, j \in \Omega$, $p_i q_{n+1-i} = 0$ for $2 \le i \le n-1$,
  and $p_1 q_n = p_n q_1$, inadvertently omitting the endpoint balance condition $c_2 = c_{2n}$
  noted just above in `main.tex:211`. The counterexample $n = 3$ with
  $p = q = (2/3, 0, 1/3)$ (where $c_2 = 4/9$, $c_4 = 4/9$, $c_6 = 1/9$, $c_3 = c_5 = 0$, $s = 1$,
  and $\sum_{j=2}^6 c_j^2 = 11/27 \ne 3/8$) refutes the literal biconditional
  (`not_sum_sq_twoDiceSumProb_eq_parabola_iff_without_end_eq`), while adjoining $c_2 = c_{2n}$
  yields the exact equivalence (`sum_sq_twoDiceSumProb_eq_parabola_iff`). Downstream
  optimal-value results in `main.tex:227-233` already use $c_2 = c_{2n}$ and are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators

section AMGM

private lemma sum_fin_split_ends {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), f i := by
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hlast_mem :
      (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
  have hfilter :
      (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩ =
        Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      have hv1 : i.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
      have hv2 : i.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · have hv := congrArg Fin.val h
        dsimp at hv
        omega
  rw [← Finset.add_sum_erase Finset.univ f h0_mem]
  rw [← Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) f hlast_mem]
  rw [hfilter]
  ring

private lemma rev_zero {n : ℕ} (hn : 1 ≤ n) :
    Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  ext
  simp [Fin.rev]

private lemma rev_last {n : ℕ} (hn : 1 ≤ n) :
    Fin.rev (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = ⟨0, hn⟩ := by
  ext
  simp [Fin.rev]
  omega

private lemma twoDiceSumProb_succ_split {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q (n + 1) =
      p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ + p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          p i * q (Fin.rev i) := by
  rw [twoDiceSumProb_succ, sum_fin_split_ends hn (fun i ↦ p i * q (Fin.rev i))]
  rw [rev_zero (by omega), rev_last (by omega)]

private lemma two_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have hid :
      (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha b]
    ring
  linarith

private lemma two_sqrt_mul_eq_add_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) = a + b ↔ a = b := by
  have hid :
      (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha b]
    ring
  constructor
  · intro h
    have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by linarith
    have hsub : Real.sqrt a = Real.sqrt b := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (Real.sqrt_inj ha hb).mp hsub
  · rintro rfl
    have hsq : (Real.sqrt a - Real.sqrt a) ^ 2 = 0 := by ring
    linarith

/-- For $n \ge 2$ and nonnegative side weights $p, q$, the middle sum probability satisfies
$2\sqrt{c_2 c_{2n}} \le c_{n+1}$. -/
lemma twoDiceSumProb_succ_ge_two_sqrt {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    2 * Real.sqrt (twoDiceSumProb n p q 2 * twoDiceSumProb n p q (2 * n)) ≤
      twoDiceSumProb n p q (n + 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [twoDiceSumProb_two hn1, twoDiceSumProb_two_mul hn1, twoDiceSumProb_succ_split hn]
  have ha : 0 ≤ p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ := mul_nonneg (hp _) (hq _)
  have hb : 0 ≤ p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩ := mul_nonneg (hp _) (hq _)
  have hprod :
      (p ⟨0, hn1⟩ * q ⟨0, hn1⟩) *
          (p ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ * q ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩) =
        (p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩) * (p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩) := by
    ring
  have hrem :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
        p i * q (Fin.rev i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hq (Fin.rev i))
  rw [hprod]
  linarith [two_sqrt_mul_le_add ha hb]

/-- Equality in `twoDiceSumProb_succ_ge_two_sqrt` holds if and only if all interior cross terms
$p_i q_{n+1-i}$ ($2 \le i \le n - 1$) vanish and $p_1 q_n = p_n q_1$. -/
lemma twoDiceSumProb_succ_eq_two_sqrt_iff {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    twoDiceSumProb n p q (n + 1) =
        2 * Real.sqrt (twoDiceSumProb n p q 2 * twoDiceSumProb n p q (2 * n)) ↔
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i * q (Fin.rev i) = 0) ∧
        p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ = p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  rw [twoDiceSumProb_two hn1, twoDiceSumProb_two_mul hn1, twoDiceSumProb_succ_split hn]
  set A := p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩
  set B := p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩
  set S := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2)
  set R := ∑ i ∈ S, p i * q (Fin.rev i)
  have ha : 0 ≤ A := mul_nonneg (hp _) (hq _)
  have hb : 0 ≤ B := mul_nonneg (hp _) (hq _)
  have hprod :
      (p ⟨0, hn1⟩ * q ⟨0, hn1⟩) *
          (p ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ * q ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩) =
        A * B := by
    dsimp [A, B]
    ring
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hq (Fin.rev i))
  have ham : 2 * Real.sqrt (A * B) ≤ A + B := two_sqrt_mul_le_add ha hb
  rw [hprod]
  constructor
  · intro heq
    have hR0 : R = 0 := by linarith
    have ham_eq : 2 * Real.sqrt (A * B) = A + B := by linarith
    have hint : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i * q (Fin.rev i) = 0 := by
      have hiff := Finset.sum_eq_zero_iff_of_nonneg (s := S)
        (f := fun i ↦ p i * q (Fin.rev i)) (fun i _ ↦ mul_nonneg (hp i) (hq (Fin.rev i)))
      intro i hi1 hi2
      exact hiff.mp hR0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi2⟩)
    exact ⟨hint, (two_sqrt_mul_eq_add_iff ha hb).mp ham_eq⟩
  · rintro ⟨hint, hAB⟩
    have hR0 : R = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
      exact hint i hi1 hi2
    have ham_eq : 2 * Real.sqrt (A * B) = A + B := (two_sqrt_mul_eq_add_iff ha hb).mpr hAB
    linarith

end AMGM

section UniformUnattainability

/-- For $n \ge 2$, no pair of probability dice on $n$ sides produces a uniform sum distribution
on $\{2, \dots, 2n\}$. -/
theorem not_twoDiceSumProb_uniform {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ¬ (∀ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j = 1 / (2 * (n : ℝ) - 1)) := by
  intro hunif
  have h2 : twoDiceSumProb n p q 2 = 1 / (2 * (n : ℝ) - 1) :=
    hunif 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h2n : twoDiceSumProb n p q (2 * n) = 1 / (2 * (n : ℝ) - 1) :=
    hunif (2 * n) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hn1 : twoDiceSumProb n p q (n + 1) = 1 / (2 * (n : ℝ) - 1) :=
    hunif (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hbound := twoDiceSumProb_succ_ge_two_sqrt hn hp.nonneg hq.nonneg
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hval_nonneg : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) - 1) := one_div_nonneg.mpr hden_pos.le
  rw [h2, h2n, hn1, ← sq, Real.sqrt_sq hval_nonneg] at hbound
  have hval_pos : (0 : ℝ) < 1 / (2 * (n : ℝ) - 1) := one_div_pos.mpr hden_pos
  linarith

/-- For $n \ge 2$ and any two probability dice $p, q$, the squared-distance `twoDiceUniformDist`
is strictly positive. -/
theorem twoDiceUniformDist_pos {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    0 < twoDiceUniformDist n p q := by
  rcases (twoDiceUniformDist_nonneg n p q).eq_or_lt with heq | hlt
  · exact absurd ((twoDiceUniformDist_eq_zero_iff n p q).mp heq.symm)
      (not_twoDiceSumProb_uniform hn hp hq)
  · exact hlt

end UniformUnattainability

section CauchySchwarzPartition

/-- The set $\Omega = \{2, \dots, 2n\} \setminus \{2, n + 1, 2n\}$ of interior sums distinct from
$n + 1$. -/
def omegaSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 2 (2 * n) \ {2, n + 1, 2 * n}

/-- Unfolding formula for `omegaSet`. -/
lemma omegaSet_def (n : ℕ) :
    omegaSet n = Finset.Icc 2 (2 * n) \ {2, n + 1, 2 * n} :=
  rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
lemma mem_omegaSet_iff (n j : ℕ) :
    j ∈ omegaSet n ↔ (2 ≤ j ∧ j ≤ 2 * n) ∧ j ≠ 2 ∧ j ≠ n + 1 ∧ j ≠ 2 * n := by
  simp only [omegaSet_def, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, not_or]

/-- For $n \ge 2$, the three distinguished indices $\{2, n + 1, 2n\}$ form a $3$-element subset of
$\{2, \dots, 2n\}$, so `omegaSet n` has cardinality $2n - 4$. -/
lemma card_omegaSet {n : ℕ} (hn : 2 ≤ n) : (omegaSet n).card = 2 * n - 4 := by
  have hsub : ({2, n + 1, 2 * n} : Finset ℕ) ⊆ Finset.Icc 2 (2 * n) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    rcases hj with rfl | rfl | rfl <;> omega
  have hcard3 : ({2, n + 1, 2 * n} : Finset ℕ).card = 3 := by
    have h2n1 : (2 : ℕ) ∉ ({n + 1, 2 * n} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hn12n : n + 1 ∉ ({2 * n} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.card_insert_of_notMem h2n1, Finset.card_insert_of_notMem hn12n,
      Finset.card_singleton]
  rw [omegaSet_def, Finset.card_sdiff_of_subset hsub, Nat.card_Icc, hcard3]
  omega

/-- Finite Cauchy-Schwarz inequality in constant-vector form:
$(\sum_{i \in s} x_i)^2 \le |s| \sum_{i \in s} x_i^2$. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  simpa using (_root_.sq_sum_le_card_mul_sum_sq (s := s) (f := x))

private lemma two_mul_card_mul_sum_sq_sub_sq_sum {α : Type*}
    (s : Finset α) (x : α → ℝ) :
    2 * ((s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 := by
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 - 2 * (x i * x j) + x j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Equality in `sq_sum_le_card_mul_sum_sq` holds if and only if $x$ is constant on $s$. -/
lemma sq_sum_eq_card_mul_sum_sq_iff {α : Type*} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, x i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  have hid := two_mul_card_mul_sum_sq_sub_sq_sum s x
  constructor
  · intro heq i hi j hj
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 = 0 := by linarith
    have houter :
        ∀ a ∈ s, ∑ b ∈ s, (x a - x b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := s)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum0
    have hinner :
        ∀ b ∈ s, (x i - x b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := s)
        (fun b _ ↦ sq_nonneg _)).mp (houter i hi)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hinner j hj))
  · intro hconst
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hconst i hi j hj, sub_self, sq, zero_mul]
    linarith

private lemma sum_Icc_eq_three_add_omegaSet {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 (2 * n), f j =
      f 2 + f (2 * n) + f (n + 1) + ∑ j ∈ omegaSet n, f j := by
  have h2_mem : (2 : ℕ) ∈ Finset.Icc 2 (2 * n) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2n_ne : 2 * n ≠ 2 := by omega
  have h2n_mem : 2 * n ∈ (Finset.Icc 2 (2 * n)).erase 2 :=
    Finset.mem_erase.mpr ⟨h2n_ne, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hn1_ne1 : n + 1 ≠ 2 * n := by omega
  have hn1_ne2 : n + 1 ≠ 2 := by omega
  have hn1_mem : n + 1 ∈ ((Finset.Icc 2 (2 * n)).erase 2).erase (2 * n) :=
    Finset.mem_erase.mpr ⟨hn1_ne1, Finset.mem_erase.mpr ⟨hn1_ne2,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hrem :
      (((Finset.Icc 2 (2 * n)).erase 2).erase (2 * n)).erase (n + 1) = omegaSet n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc, mem_omegaSet_iff]
    tauto
  rw [← Finset.add_sum_erase (Finset.Icc 2 (2 * n)) f h2_mem]
  rw [← Finset.add_sum_erase ((Finset.Icc 2 (2 * n)).erase 2) f h2n_mem]
  rw [← Finset.add_sum_erase (((Finset.Icc 2 (2 * n)).erase 2).erase (2 * n)) f hn1_mem]
  rw [hrem]
  ring

/-- For $n \ge 2$ and dice weights summing to $1$, the sum of $c_j$ over `omegaSet n` equals
$1 - (c_2 + c_{n+1} + c_{2n})$. -/
lemma sum_omegaSet_twoDiceSumProb {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) (hq : ∑ i : Fin n, q i = 1) :
    ∑ j ∈ omegaSet n, twoDiceSumProb n p q j =
      1 - (twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
        twoDiceSumProb n p q (2 * n)) := by
  have htot := sum_twoDiceSumProb_eq_one hp hq
  rw [sum_Icc_eq_three_add_omegaSet hn] at htot
  linarith

/-- For all $n \ge 2$ and dice weights summing to $1$,
$(2n - 4) \sum_{j \in \Omega} c_j^2 \ge (1 - s)^2$ where $s = c_2 + c_{n+1} + c_{2n}$. -/
lemma two_mul_sub_four_mul_sum_sq_omegaSet_ge {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) (hq : ∑ i : Fin n, q i = 1) :
    (1 - (twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
        twoDiceSumProb n p q (2 * n))) ^ 2 ≤
      (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
  have hcard : ((omegaSet n).card : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [card_omegaSet hn]
    have h4 : 4 ≤ 2 * n := by omega
    rw [Nat.cast_sub h4]
    push_cast
    ring
  rw [← sum_omegaSet_twoDiceSumProb hn hp hq, ← hcard]
  exact sq_sum_le_card_mul_sum_sq (omegaSet n) (twoDiceSumProb n p q)

end CauchySchwarzPartition

section ParabolicInequality

private lemma eight_mul_sum_sq_sub_three_mul_sq (x y z : ℝ) :
    8 * (x ^ 2 + y ^ 2 + z ^ 2) - 3 * (x + y + z) ^ 2 =
      2 * (z ^ 2 - 4 * x * y) + (z - x - y) ^ 2 + (z - 2 * x) ^ 2 + (z - 2 * y) ^ 2 := by
  ring

private lemma four_mul_le_sq_of_two_sqrt_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 2 * Real.sqrt (x * y) ≤ z) :
    4 * x * y ≤ z ^ 2 := by
  have hsq : (2 * Real.sqrt (x * y)) ^ 2 ≤ z ^ 2 :=
    pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)] at hsq
  linarith

/-- For $x, y, z \ge 0$ with $z \ge 2\sqrt{xy}$,
$\frac{3}{8}(x + y + z)^2 \le x^2 + y^2 + z^2$. -/
lemma sum_sq_ge_three_eighths_sq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 2 * Real.sqrt (x * y) ≤ z) :
    3 / 8 * (x + y + z) ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  have hid := eight_mul_sum_sq_sub_three_mul_sq x y z
  have hxy : 4 * x * y ≤ z ^ 2 := four_mul_le_sq_of_two_sqrt_le hx hy hz
  have hnonneg :
      0 ≤ 2 * (z ^ 2 - 4 * x * y) + (z - x - y) ^ 2 + (z - 2 * x) ^ 2 + (z - 2 * y) ^ 2 := by
    have h1 : 0 ≤ z ^ 2 - 4 * x * y := sub_nonneg.mpr hxy
    have h2 : 0 ≤ (z - x - y) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (z - 2 * x) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (z - 2 * y) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- Equality in `sum_sq_ge_three_eighths_sq` for $x + y + z = k$ holds if and only if
$x = y = k / 4$ and $z = k / 2$. -/
lemma sum_sq_eq_three_eighths_sq_iff {x y z k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : x + y + z = k) (hz : 2 * Real.sqrt (x * y) ≤ z) :
    x ^ 2 + y ^ 2 + z ^ 2 = 3 / 8 * (x + y + z) ^ 2 ↔
      x = k / 4 ∧ y = k / 4 ∧ z = k / 2 := by
  have hid := eight_mul_sum_sq_sub_three_mul_sq x y z
  have hxy : 4 * x * y ≤ z ^ 2 := four_mul_le_sq_of_two_sqrt_le hx hy hz
  constructor
  · intro heq
    have hzero :
        2 * (z ^ 2 - 4 * x * y) + (z - x - y) ^ 2 + (z - 2 * x) ^ 2 + (z - 2 * y) ^ 2 = 0 := by
      linarith
    have h1 : 0 ≤ 2 * (z ^ 2 - 4 * x * y) := by linarith
    have h2 : 0 ≤ (z - x - y) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (z - 2 * x) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (z - 2 * y) ^ 2 := sq_nonneg _
    have hz2x : z = 2 * x := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hz2y : z = 2 * y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

end ParabolicInequality

section CombinedLowerBound

private lemma parabolic_quadratic_identity (n : ℕ) (s : ℝ) :
    (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) -
        3 / 2 * (2 * (n : ℝ) - 4) =
      ((3 * (n : ℝ) - 2) * s - 4) ^ 2 / 4 := by
  ring

/-- For $n \ge 3$ and probability distributions $p, q$, writing
$s = c_2 + c_{n+1} + c_{2n}$, we have
$\frac{3}{8} s^2 + \frac{1}{2n - 4}(1 - s)^2 \le \sum_{j=2}^{2n} c_j^2$. -/
theorem sum_sq_twoDiceSumProb_ge_parabola {n : ℕ} (hn : 3 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    let s := twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
      twoDiceSumProb n p q (2 * n)
    3 / 8 * s ^ 2 + 1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2 ≤
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 := by
  intro s
  have hn2 : 2 ≤ n := by omega
  set c2 := twoDiceSumProb n p q 2
  set c2n := twoDiceSumProb n p q (2 * n)
  set cn1 := twoDiceSumProb n p q (n + 1)
  have hc2_nn : 0 ≤ c2 := twoDiceSumProb_nonneg hp.nonneg hq.nonneg 2
  have hc2n_nn : 0 ≤ c2n := twoDiceSumProb_nonneg hp.nonneg hq.nonneg (2 * n)
  have ham : 2 * Real.sqrt (c2 * c2n) ≤ cn1 :=
    twoDiceSumProb_succ_ge_two_sqrt hn2 hp.nonneg hq.nonneg
  have hpar : 3 / 8 * s ^ 2 ≤ c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 := by
    have h := sum_sq_ge_three_eighths_sq hc2_nn hc2n_nn ham
    have hs_eq : c2 + c2n + cn1 = s := by dsimp [s]; ring
    linarith
  have h2n4_pos : (0 : ℝ) < 2 * (n : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcs :
      (1 - s) ^ 2 ≤ (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    simpa [s, c2, c2n, cn1] using
      two_mul_sub_four_mul_sum_sq_omegaSet_ge hn2 hp.sum_eq_one hq.sum_eq_one
  have hcs_div :
      1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2 ≤
        ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ h2n4_pos]
    linarith
  have hsplit :
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
        c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 + ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 :=
    sum_Icc_eq_three_add_omegaSet hn2 (fun j ↦ (twoDiceSumProb n p q j) ^ 2)
  linarith

/-- For $n \ge 3$ and probability distributions $p, q$, equality holds in
`sum_sq_twoDiceSumProb_ge_parabola` if and only if $c_j$ is constant on `omegaSet n`,
all interior cross terms $p_i q_{n+1-i}$ ($2 \le i \le n - 1$) vanish, $p_1 q_n = p_n q_1$,
and $c_2 = c_{2n}$. -/
theorem sum_sq_twoDiceSumProb_eq_parabola_iff {n : ℕ} (hn : 3 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    let s := twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
      twoDiceSumProb n p q (2 * n)
    (∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
        3 / 8 * s ^ 2 + 1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2) ↔
      (∀ i ∈ omegaSet n, ∀ j ∈ omegaSet n,
        twoDiceSumProb n p q i = twoDiceSumProb n p q j) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i * q (Fin.rev i) = 0) ∧
      p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ = p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩ ∧
      twoDiceSumProb n p q 2 = twoDiceSumProb n p q (2 * n) := by
  intro s
  have hn2 : 2 ≤ n := by omega
  set c2 := twoDiceSumProb n p q 2
  set c2n := twoDiceSumProb n p q (2 * n)
  set cn1 := twoDiceSumProb n p q (n + 1)
  have hc2_nn : 0 ≤ c2 := twoDiceSumProb_nonneg hp.nonneg hq.nonneg 2
  have hc2n_nn : 0 ≤ c2n := twoDiceSumProb_nonneg hp.nonneg hq.nonneg (2 * n)
  have ham : 2 * Real.sqrt (c2 * c2n) ≤ cn1 :=
    twoDiceSumProb_succ_ge_two_sqrt hn2 hp.nonneg hq.nonneg
  have hs_sum : c2 + c2n + cn1 = s := by dsimp [s]; ring
  have hpar : 3 / 8 * s ^ 2 ≤ c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 := by
    have h := sum_sq_ge_three_eighths_sq hc2_nn hc2n_nn ham
    linarith
  have h2n4_pos : (0 : ℝ) < 2 * (n : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcard : ((omegaSet n).card : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [card_omegaSet hn2]
    have h4 : 4 ≤ 2 * n := by omega
    rw [Nat.cast_sub h4]
    push_cast
    ring
  have hcs :
      (1 - s) ^ 2 ≤ (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    simpa [s, c2, c2n, cn1] using
      two_mul_sub_four_mul_sum_sq_omegaSet_ge hn2 hp.sum_eq_one hq.sum_eq_one
  have hcs_div :
      1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2 ≤
        ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ h2n4_pos]
    linarith
  have hsplit :
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
        c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 + ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 :=
    sum_Icc_eq_three_add_omegaSet hn2 (fun j ↦ (twoDiceSumProb n p q j) ^ 2)
  have ham_iff := twoDiceSumProb_succ_eq_two_sqrt_iff hn2 hp.nonneg hq.nonneg
  have hpar_iff := sum_sq_eq_three_eighths_sq_iff hc2_nn hc2n_nn hs_sum ham
  have hcs_iff := sq_sum_eq_card_mul_sum_sq_iff (omegaSet n) (twoDiceSumProb n p q)
  have homega_sum : ∑ j ∈ omegaSet n, twoDiceSumProb n p q j = 1 - s :=
    sum_omegaSet_twoDiceSumProb hn2 hp.sum_eq_one hq.sum_eq_one
  constructor
  · intro heq
    have hpar_eq : c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 = 3 / 8 * (c2 + c2n + cn1) ^ 2 := by
      rw [hs_sum]
      linarith
    have hcs_div_eq :
        ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
          1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2 := by
      linarith
    have hcs_eq :
        (∑ j ∈ omegaSet n, twoDiceSumProb n p q j) ^ 2 =
          ((omegaSet n).card : ℝ) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
      rw [homega_sum, hcard, hcs_div_eq]
      field_simp [h2n4_pos.ne']
    have hconst := hcs_iff.mp hcs_eq
    rcases hpar_iff.mp hpar_eq with ⟨hc2_val, hc2n_val, hcn1_val⟩
    have hc2_eq_c2n : c2 = c2n := hc2_val.trans hc2n_val.symm
    have hsqrt_eq : cn1 = 2 * Real.sqrt (c2 * c2n) := by
      rw [← hc2_eq_c2n, Real.sqrt_mul_self hc2_nn]
      linarith
    rcases ham_iff.mp hsqrt_eq with ⟨hint, hcross⟩
    exact ⟨hconst, hint, hcross, hc2_eq_c2n⟩
  · rintro ⟨hconst, hint, hcross, hc2_eq_c2n⟩
    have hcs_eq :
        (∑ j ∈ omegaSet n, twoDiceSumProb n p q j) ^ 2 =
          ((omegaSet n).card : ℝ) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 :=
      hcs_iff.mpr hconst
    have hcs_div_eq :
        ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
          1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2 := by
      rw [homega_sum, hcard] at hcs_eq
      rw [one_div_mul_eq_div, eq_div_iff h2n4_pos.ne']
      linarith
    have hsqrt_eq : cn1 = 2 * Real.sqrt (c2 * c2n) := ham_iff.mpr ⟨hint, hcross⟩
    have hcn1_eq : cn1 = 2 * c2 := by
      rw [← hc2_eq_c2n, Real.sqrt_mul_self hc2_nn] at hsqrt_eq
      exact hsqrt_eq
    have hpar_eq : c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 = 3 / 8 * (c2 + c2n + cn1) ^ 2 :=
      hpar_iff.mpr ⟨by linarith, by linarith, by linarith⟩
    rw [hs_sum] at hpar_eq
    linarith

/-- Counterexample refuting the biconditional characterization of equality in
`sum_sq_twoDiceSumProb_ge_parabola` when the endpoint balance condition $c_2 = c_{2n}$ is omitted:
for $n = 3$ and $p = q = (2/3, 0, 1/3)$, the remaining three conditions all hold while
$c_2 = 4/9 \ne 1/9 = c_6$ (and $\sum_{j=2}^6 c_j^2 = 11/27 \ne 3/8$). -/
theorem not_sum_sq_twoDiceSumProb_eq_parabola_iff_without_end_eq :
    ¬ (∀ (n : ℕ) (hn : 3 ≤ n) (p q : Fin n → ℝ),
      ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
      let s := twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
        twoDiceSumProb n p q (2 * n)
      (∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
          3 / 8 * s ^ 2 + 1 / (2 * (n : ℝ) - 4) * (1 - s) ^ 2) ↔
        (∀ i ∈ omegaSet n, ∀ j ∈ omegaSet n,
          twoDiceSumProb n p q i = twoDiceSumProb n p q j) ∧
        (∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i * q (Fin.rev i) = 0) ∧
        p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ = p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩) := by
  intro hclaim
  let p : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 2 / 3 else if i.val = 1 then 0 else 1 / 3
  have hp_nonneg : ∀ i : Fin 3, 0 ≤ p i := by
    intro i
    fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 3, p i = 1 := by
    simp [Fin.sum_univ_three, p]
    norm_num
  have hp : ProbabilityTheory.IsProbDist p := ⟨hp_nonneg, hp_sum⟩
  have hc3 : twoDiceSumProb 3 p p 3 = 0 := by
    rw [twoDiceSumProb_def]
    simp [Fin.sum_univ_three, p]
  have hc5 : twoDiceSumProb 3 p p 5 = 0 := by
    rw [twoDiceSumProb_def]
    simp [Fin.sum_univ_three, p]
  have hconst :
      ∀ i ∈ omegaSet 3, ∀ j ∈ omegaSet 3,
        twoDiceSumProb 3 p p i = twoDiceSumProb 3 p p j := by
    intro i hi j hj
    have hi' : i = 3 ∨ i = 5 := by
      rw [mem_omegaSet_iff] at hi
      omega
    have hj' : j = 3 ∨ j = 5 := by
      rw [mem_omegaSet_iff] at hj
      omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [hc3, hc5]
  have hint : ∀ i : Fin 3, 1 ≤ i.val → i.val ≤ 3 - 2 → p i * p (Fin.rev i) = 0 := by
    intro i hi1 hi2
    have hi : i.val = 1 := by omega
    have hpi : p i = 0 := by
      dsimp [p]
      rw [hi]
      norm_num
    rw [hpi, zero_mul]
  have hcross :
      p ⟨0, by omega⟩ * p ⟨3 - 1, by omega⟩ = p ⟨3 - 1, by omega⟩ * p ⟨0, by omega⟩ :=
    mul_comm _ _
  have heq := (hclaim 3 le_rfl p p hp hp).mpr ⟨hconst, hint, hcross⟩
  have hend : twoDiceSumProb 3 p p 2 = twoDiceSumProb 3 p p (2 * 3) :=
    ((sum_sq_twoDiceSumProb_eq_parabola_iff le_rfl hp hp).mp heq).2.2.2
  have hc2 : twoDiceSumProb 3 p p 2 = 4 / 9 := by
    rw [twoDiceSumProb_two (by omega)]
    norm_num [p]
  have hc6 : twoDiceSumProb 3 p p (2 * 3) = 1 / 9 := by
    rw [twoDiceSumProb_two_mul (by omega)]
    norm_num [p]
  linarith

/-- For $n \ge 2$ and probability distributions $p, q$,
$\sum_{j=2}^{2n} c_j^2 \ge \frac{3}{2(3n-2)}$. -/
theorem sum_sq_twoDiceSumProb_ge {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    3 / (2 * (3 * (n : ℝ) - 2)) ≤
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 := by
  set c2 := twoDiceSumProb n p q 2
  set c2n := twoDiceSumProb n p q (2 * n)
  set cn1 := twoDiceSumProb n p q (n + 1)
  set s := c2 + cn1 + c2n
  have hc2_nn : 0 ≤ c2 := twoDiceSumProb_nonneg hp.nonneg hq.nonneg 2
  have hc2n_nn : 0 ≤ c2n := twoDiceSumProb_nonneg hp.nonneg hq.nonneg (2 * n)
  have ham : 2 * Real.sqrt (c2 * c2n) ≤ cn1 :=
    twoDiceSumProb_succ_ge_two_sqrt hn hp.nonneg hq.nonneg
  have hpar : 3 / 8 * s ^ 2 ≤ c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 := by
    have h := sum_sq_ge_three_eighths_sq hc2_nn hc2n_nn ham
    have hs_eq : c2 + c2n + cn1 = s := by ring
    linarith
  have hsplit :
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
        c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 + ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 :=
    sum_Icc_eq_three_add_omegaSet hn (fun j ↦ (twoDiceSumProb n p q j) ^ 2)
  have hcs :
      (1 - s) ^ 2 ≤ (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    simpa [s, c2, c2n, cn1] using
      two_mul_sub_four_mul_sum_sq_omegaSet_ge hn hp.sum_eq_one hq.sum_eq_one
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have homega_empty : omegaSet 2 = ∅ := by decide
    have hs1 : s = 1 := by
      have := sum_omegaSet_twoDiceSumProb hn hp.sum_eq_one hq.sum_eq_one
      rw [homega_empty, Finset.sum_empty] at this
      dsimp [s, c2, c2n, cn1]
      linarith
    have hsum_omega0 : ∑ j ∈ omegaSet 2, (twoDiceSumProb 2 p q j) ^ 2 = 0 := by
      rw [homega_empty, Finset.sum_empty]
    rw [hsplit, hsum_omega0, add_zero]
    rw [hs1] at hpar
    linarith
  · have h2n4_pos : (0 : ℝ) < 2 * (n : ℝ) - 4 := by
      have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
      linarith
    have hcomb :
        3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2 ≤
          (2 * (n : ℝ) - 4) *
            ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 := by
      rw [hsplit]
      nlinarith
    have hquad :
        3 / 2 * (2 * (n : ℝ) - 4) ≤
          (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) := by
      have hid := parabolic_quadratic_identity n s
      have hsq : 0 ≤ ((3 * (n : ℝ) - 2) * s - 4) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
      linarith
    have hmul :
        3 / 2 * (2 * (n : ℝ) - 4) ≤
          (3 * (n : ℝ) - 2) * ((2 * (n : ℝ) - 4) *
            ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2) :=
      le_trans hquad (mul_le_mul_of_nonneg_left hcomb h3n_pos.le)
    have hcancel :
        3 / 2 ≤
          (3 * (n : ℝ) - 2) * ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 := by
      nlinarith
    rw [div_le_iff₀ (mul_pos (by norm_num) h3n_pos)]
    linarith

/-- For $n \ge 2$ and probability distributions $p, q$,
$D \ge \frac{1}{2(2n-1)(3n-2)}$. -/
theorem twoDiceUniformDist_ge {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) ≤ twoDiceUniformDist n p q := by
  have hn1 : 1 ≤ n := by omega
  rw [twoDiceUniformDist_eq_sum_sq_sub hn1 hp.sum_eq_one hq.sum_eq_one]
  have hge := sum_sq_twoDiceSumProb_ge hn hp hq
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hid :
      3 / (2 * (3 * (n : ℝ) - 2)) - 1 / (2 * (n : ℝ) - 1) =
        1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) := by
    field_simp [h2n1_ne, h3n2_ne]
    ring
  linarith

/-- Equality $D = \frac{1}{2(2n-1)(3n-2)}$ for two probability dice on $n \ge 2$ sides holds if
and only if the sum probabilities take the unique optimal values
$c_2 = c_{2n} = \frac{1}{3n-2}$, $c_{n+1} = \frac{2}{3n-2}$, and
$c_j = \frac{3}{2(3n-2)}$ for all $j \in \Omega$. -/
theorem twoDiceUniformDist_eq_min_iff_sumProb {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    twoDiceUniformDist n p q = 1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) ↔
      twoDiceSumProb n p q 2 = 1 / (3 * (n : ℝ) - 2) ∧
        twoDiceSumProb n p q (2 * n) = 1 / (3 * (n : ℝ) - 2) ∧
        twoDiceSumProb n p q (n + 1) = 2 / (3 * (n : ℝ) - 2) ∧
        ∀ j ∈ omegaSet n, twoDiceSumProb n p q j = 3 / (2 * (3 * (n : ℝ) - 2)) := by
  have hn1 : 1 ≤ n := by omega
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := h3n2_pos.ne'
  have hid_D :
      twoDiceUniformDist n p q =
        (∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2) - 1 / (2 * (n : ℝ) - 1) :=
    twoDiceUniformDist_eq_sum_sq_sub hn1 hp.sum_eq_one hq.sum_eq_one
  have hid_min :
      3 / (2 * (3 * (n : ℝ) - 2)) - 1 / (2 * (n : ℝ) - 1) =
        1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) := by
    field_simp [h2n1_ne, h3n2_ne]
    ring
  set c2 := twoDiceSumProb n p q 2
  set c2n := twoDiceSumProb n p q (2 * n)
  set cn1 := twoDiceSumProb n p q (n + 1)
  set s := c2 + cn1 + c2n
  have hc2_nn : 0 ≤ c2 := twoDiceSumProb_nonneg hp.nonneg hq.nonneg 2
  have hc2n_nn : 0 ≤ c2n := twoDiceSumProb_nonneg hp.nonneg hq.nonneg (2 * n)
  have ham : 2 * Real.sqrt (c2 * c2n) ≤ cn1 :=
    twoDiceSumProb_succ_ge_two_sqrt hn hp.nonneg hq.nonneg
  have hpar : 3 / 8 * s ^ 2 ≤ c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 := by
    have h := sum_sq_ge_three_eighths_sq hc2_nn hc2n_nn ham
    have hs_eq : c2 + c2n + cn1 = s := by ring
    linarith
  have hsplit :
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
        c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 + ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 :=
    sum_Icc_eq_three_add_omegaSet hn (fun j ↦ (twoDiceSumProb n p q j) ^ 2)
  have hcs :
      (1 - s) ^ 2 ≤ (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
    simpa [s, c2, c2n, cn1] using
      two_mul_sub_four_mul_sum_sq_omegaSet_ge hn hp.sum_eq_one hq.sum_eq_one
  have hcard : ((omegaSet n).card : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [card_omegaSet hn]
    have h4 : 4 ≤ 2 * n := by omega
    rw [Nat.cast_sub h4]
    push_cast
    ring
  constructor
  · intro heq
    have hsum_sq :
        ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
          3 / (2 * (3 * (n : ℝ) - 2)) := by
      linarith
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have homega_empty : omegaSet 2 = ∅ := by decide
      have hs1 : s = 1 := by
        have := sum_omegaSet_twoDiceSumProb hn hp.sum_eq_one hq.sum_eq_one
        rw [homega_empty, Finset.sum_empty] at this
        dsimp [s, c2, c2n, cn1]
        linarith
      have hsum_omega0 : ∑ j ∈ omegaSet 2, (twoDiceSumProb 2 p q j) ^ 2 = 0 := by
        rw [homega_empty, Finset.sum_empty]
      have hpar_eq : c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 = 3 / 8 * (c2 + c2n + cn1) ^ 2 := by
        rw [hsplit, hsum_omega0, add_zero] at hsum_sq
        have hs_eq : c2 + c2n + cn1 = 1 := by linarith
        rw [hs_eq]
        norm_num at hsum_sq ⊢
        exact hsum_sq
      have hxyz := (sum_sq_eq_three_eighths_sq_iff hc2_nn hc2n_nn
        (show c2 + c2n + cn1 = 1 by linarith) ham).mp hpar_eq
      rcases hxyz with ⟨hc2_val, hc2n_val, hcn1_val⟩
      refine ⟨?_, ?_, ?_, fun j hj ↦ ?_⟩
      · linarith
      · linarith
      · linarith
      · rw [homega_empty] at hj
        exact absurd hj (Finset.notMem_empty j)
    · have h2n4_pos : (0 : ℝ) < 2 * (n : ℝ) - 4 := by
        have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
        linarith
      have hcomb_eq :
          (2 * (n : ℝ) - 4) *
              ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
            3 / 2 * (2 * (n : ℝ) - 4) / (3 * (n : ℝ) - 2) := by
        rw [hsum_sq]
        field_simp [h3n2_ne]
      have hcomb_ge :
          3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2 ≤
            (2 * (n : ℝ) - 4) *
              ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 := by
        rw [hsplit]
        nlinarith
      have hquad_eq :
          (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) -
              3 / 2 * (2 * (n : ℝ) - 4) =
            ((3 * (n : ℝ) - 2) * s - 4) ^ 2 / 4 :=
        parabolic_quadratic_identity n s
      have hle0 :
          (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) ≤
            3 / 2 * (2 * (n : ℝ) - 4) := by
        have hm1 :
            (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) ≤
              (3 * (n : ℝ) - 2) * ((2 * (n : ℝ) - 4) *
                ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb_ge h3n2_pos.le
        rw [hcomb_eq] at hm1
        have hm2 :
            (3 * (n : ℝ) - 2) * (3 / 2 * (2 * (n : ℝ) - 4) / (3 * (n : ℝ) - 2)) =
              3 / 2 * (2 * (n : ℝ) - 4) := by
          field_simp [h3n2_ne]
        linarith
      have hs_sq0 : ((3 * (n : ℝ) - 2) * s - 4) ^ 2 = 0 := by
        have hnonneg : 0 ≤ ((3 * (n : ℝ) - 2) * s - 4) ^ 2 := sq_nonneg _
        linarith
      have hs_eq : s = 4 / (3 * (n : ℝ) - 2) := by
        have hlin : (3 * (n : ℝ) - 2) * s - 4 = 0 := sq_eq_zero_iff.mp hs_sq0
        exact eq_div_of_mul_eq h3n2_ne (by linarith)
      have hcomb_eq' :
          3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2 =
            3 / 2 * (2 * (n : ℝ) - 4) / (3 * (n : ℝ) - 2) := by
        have hlin : (3 * (n : ℝ) - 2) * s - 4 = 0 := sq_eq_zero_iff.mp hs_sq0
        have hzero :
            (3 * (n : ℝ) - 2) * (3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2) -
                3 / 2 * (2 * (n : ℝ) - 4) = 0 := by
          rw [hquad_eq, hlin]
          norm_num
        exact eq_div_of_mul_eq h3n2_ne (by linarith)
      have hpar_eq : c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 = 3 / 8 * (c2 + c2n + cn1) ^ 2 := by
        have hs_sum : c2 + c2n + cn1 = s := by ring
        rw [hs_sum]
        have hboth :
            (2 * (n : ℝ) - 4) * (c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) +
                (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
              (2 * (n : ℝ) - 4) * (3 / 8 * s ^ 2) + (1 - s) ^ 2 := by
          rw [← mul_add, ← hsplit, hcomb_eq, ← hcomb_eq']
          ring
        have hmul_le :
            (2 * (n : ℝ) - 4) * ((c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) - 3 / 8 * s ^ 2) ≤ 0 := by
          linarith
        have hmul_ge :
            0 ≤ (2 * (n : ℝ) - 4) * ((c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) - 3 / 8 * s ^ 2) :=
          mul_nonneg h2n4_pos.le (by linarith)
        have ht1_zero :
            (2 * (n : ℝ) - 4) * ((c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) - 3 / 8 * s ^ 2) = 0 :=
          le_antisymm hmul_le hmul_ge
        have hsub0 : (c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) - 3 / 8 * s ^ 2 = 0 :=
          (mul_eq_zero.mp ht1_zero).resolve_left h2n4_pos.ne'
        linarith
      have hcs_eq :
          (∑ j ∈ omegaSet n, twoDiceSumProb n p q j) ^ 2 =
            ((omegaSet n).card : ℝ) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 := by
        rw [hcard, sum_omegaSet_twoDiceSumProb hn hp.sum_eq_one hq.sum_eq_one]
        have hsum_s :
            twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
                twoDiceSumProb n p q (2 * n) = s := rfl
        rw [hsum_s]
        have hpar_mul :
            (2 * (n : ℝ) - 4) * (c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) =
              3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) := by
          have : c2 ^ 2 + c2n ^ 2 + cn1 ^ 2 = 3 / 8 * s ^ 2 := by
            have : c2 + c2n + cn1 = s := by ring
            linarith
          rw [this]
          ring
        have htot_mul :
            (2 * (n : ℝ) - 4) * (c2 ^ 2 + c2n ^ 2 + cn1 ^ 2) +
                (2 * (n : ℝ) - 4) * ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
              3 / 8 * s ^ 2 * (2 * (n : ℝ) - 4) + (1 - s) ^ 2 := by
          rw [← mul_add, ← hsplit, hcomb_eq, ← hcomb_eq']
        linarith
      have hxyz := (sum_sq_eq_three_eighths_sq_iff hc2_nn hc2n_nn
        (show c2 + c2n + cn1 = s by ring) ham).mp hpar_eq
      rcases hxyz with ⟨hc2_val, hc2n_val, hcn1_val⟩
      have hc2_opt : c2 = 1 / (3 * (n : ℝ) - 2) := by
        rw [hc2_val, hs_eq]
        field_simp [h3n2_ne]
      have hc2n_opt : c2n = 1 / (3 * (n : ℝ) - 2) := by
        rw [hc2n_val, hs_eq]
        field_simp [h3n2_ne]
      have hcn1_opt : cn1 = 2 / (3 * (n : ℝ) - 2) := by
        rw [hcn1_val, hs_eq]
        field_simp [h3n2_ne]
        ring
      have hconst := (sq_sum_eq_card_mul_sum_sq_iff (omegaSet n) (twoDiceSumProb n p q)).mp hcs_eq
      refine ⟨hc2_opt, hc2n_opt, hcn1_opt, fun j hj ↦ ?_⟩
      have hsum_omega :
          ∑ k ∈ omegaSet n, twoDiceSumProb n p q k =
            (2 * (n : ℝ) - 4) * (3 / (2 * (3 * (n : ℝ) - 2))) := by
        rw [sum_omegaSet_twoDiceSumProb hn hp.sum_eq_one hq.sum_eq_one]
        have hs_val :
            twoDiceSumProb n p q 2 + twoDiceSumProb n p q (n + 1) +
                twoDiceSumProb n p q (2 * n) = 4 / (3 * (n : ℝ) - 2) := by
          change c2 + cn1 + c2n = 4 / (3 * (n : ℝ) - 2)
          rw [hc2_opt, hcn1_opt, hc2n_opt]
          ring
        rw [hs_val]
        field_simp [h3n2_ne]
        ring
      have hsum_const :
          ∑ k ∈ omegaSet n, twoDiceSumProb n p q k =
            (2 * (n : ℝ) - 4) * twoDiceSumProb n p q j := by
        rw [Finset.sum_congr rfl fun k hk ↦ hconst k hk j hj, Finset.sum_const, nsmul_eq_mul,
          hcard]
      exact (mul_left_cancel₀ h2n4_pos.ne' (hsum_const.symm.trans hsum_omega))
  · rintro ⟨hc2_opt, hc2n_opt, hcn1_opt, homega_opt⟩
    have hsum_omega :
        ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
          (2 * (n : ℝ) - 4) * (3 / (2 * (3 * (n : ℝ) - 2))) ^ 2 := by
      have hcongr :
          ∑ j ∈ omegaSet n, (twoDiceSumProb n p q j) ^ 2 =
            ∑ _j ∈ omegaSet n, (3 / (2 * (3 * (n : ℝ) - 2))) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [homega_opt j hj]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
    have hsum_sq :
        ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2 =
          3 / (2 * (3 * (n : ℝ) - 2)) := by
      rw [hsplit]
      rw [show c2 = 1 / (3 * (n : ℝ) - 2) from hc2_opt,
        show c2n = 1 / (3 * (n : ℝ) - 2) from hc2n_opt,
        show cn1 = 2 / (3 * (n : ℝ) - 2) from hcn1_opt,
        hsum_omega]
      field_simp [h3n2_ne]
      ring
    linarith

end CombinedLowerBound

end Papers.arxiv_2304_08501
