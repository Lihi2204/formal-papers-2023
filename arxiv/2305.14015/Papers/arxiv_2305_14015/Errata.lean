module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedict Bauer, Stefan Gerhold, "The
   Fan-Taussky-Todd inequalities and the Lumer-Phillips theorem", arXiv:2305.14015,
   https://arxiv.org/abs/2305.14015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14015.JordanDissipative
public import Papers.arxiv_2305_14015.StrictLumerPhillips

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Source Discrepancy Witnesses and Intended-Domain Benchmarks

This module formalizes under standard Lean axioms concrete and parametric counterexamples
documenting the printed statement discrepancies in `arXiv:2305.14015v1`, together with a
non-degenerate `3 × 3` intended-domain benchmark for the dissipativity, strict contraction, and
corner-perturbation results of the paper.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2305_14015`:

* `forall_ge_two_exists_counterexample_milovanovic_converse_second_printed`,
  `forall_ge_two_exists_counterexample_milovanovic_converse_second_printed_fin`,
  `milovanovic_converse_second_printed_holds_one`: parametric counterexample for every `n ≥ 2`
  showing that the printed constant `2 (1 - cos(2π / (2n + 1)))` is violated in both sequence and
  `Fin n → ℝ` form, together with verification that `n = 1` satisfies the printed bound
  non-sharply.
* `exp_four_mul_cos_two_pi_div_five_lt_four`,
  `counterexample_generalized_ftt_second_printed`,
  `not_forall_generalized_ftt_second_printed`,
  `counterexample_bessel_partial_second_printed`,
  `not_forall_bessel_partial_second_printed`,
  `bessel_partial_second_printed_holds_one`: algebraic cosine and exponential bound
  `exp(4 cos(2π / 5)) < 4` yielding explicit counterexamples at `n = 2`, `x = 2` to the printed
  generalized second inequality and its Bessel partial-sum specialization, while verifying that
  `n = 1` holds with equality.
* `isometrySubspace_upperJordanBlock_eq_bot`,
  `forall_pos_norm_exp_smul_upperJordanBlock_lt_one_of_isDissipative`,
  `upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero`,
  `counterexample_strict_lumer_phillips_upperJordanBlock_fin_two`: proof that for every `n ≥ 2`,
  every dissipative upper Jordan block has trivial isometric subspace and generates a strict `L^2`
  semigroup contraction, yielding a family of counterexamples to the converse direction of the
  strict Lumer-Phillips statement on the paper's own critical Jordan blocks
  `J_n(-cos(π / (n + 1)))` (including `J_2(-1 / 2)` with vector `(1, 1)`).
* `intended_domain_benchmark_fin_three`,
  `upperJordanBlock_fin_three_non_normal_and_non_nilpotent_sq`: joint non-degenerate `3 × 3`
  benchmark verifying critical dissipativity, strict semigroup contraction, perturbed Jordan block
  dissipativity, non-normality, and non-vanishing square of the superdiagonal shift.

## Source correspondence

Corresponds to the statement discrepancies in Bauer and Gerhold, `arXiv:2305.14015v1`:
* Section 1, Theorem 1.4 (`ftt_ineq_04.tex`, line 126):
  `forall_ge_two_exists_counterexample_milovanovic_converse_second_printed`.
* Section 3, Theorem 3.3 (`ftt_ineq_04.tex`, lines 413–418):
  `counterexample_generalized_ftt_second_printed`.
* Section 3, Equation (3.4) (`ftt_ineq_04.tex`, lines 431–435):
  `counterexample_bessel_partial_second_printed`.
* Section 4, Theorem 4.1 (`ftt_ineq_04.tex`, lines 451–457 and 515–520):
  `upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero`,
  `counterexample_strict_lumer_phillips_upperJordanBlock_fin_two`.

## Mathematical notes

In `arXiv:2305.14015v1`, four printed statements require adjustment to hold in the generality
stated:

1. In Theorem 1.4 (line 126), the printed constant `2 (1 - cos(2π / (2n + 1)))` has
   a minus sign instead of `+`, matching the sign appearing in Theorem 1.2 rather than
   the bound `2 (1 + cos(2π / (2n + 1)))` arising from Lemma 2.5(i). Because
   `cos(2π / (2n + 1)) > 0` for all `n ≥ 2`, the printed inequality fails for every `n ≥ 2`
   (`forall_ge_two_exists_counterexample_milovanovic_converse_second_printed`), while holding
   non-sharply at `n = 1` where `cos(2π / 3) = -1 / 2`
   (`milovanovic_converse_second_printed_holds_one`).
2. In Theorem 3.3 (lines 413–418), the left-hand side replaces the `j = 0` term by
   `e^{-x} a_n^2`, treating `exp(x J̃_n(α))` as agreeing with
   `exp(x J_n(α))` outside its bottom-right entry. At `n = 2`, `x = 2`, and `a = (0, 1)`,
   the printed right-hand side is `exp(4 cos(2π / 5)) < 4` whereas the printed left-hand side
   is `4 + e^{-2} > 4` (`counterexample_generalized_ftt_second_printed`).
3. In Equation (3.4) (lines 431–435), specializing Theorem 3.3 to
   `a = (0, ..., 0, 1)` produces `∑_{j=0}^{n-1} x^{2j} / j!^2 ≤ 1 - e^{-x} + exp(2x cos(2π
   / (2n + 1)))`, which already fails at `n = 2` and `x = 2` where the left-hand side equals `5`
   and the right-hand side is below `1 + 4 = 5` (`counterexample_bessel_partial_second_printed`).
4. In Theorem 4.1 (lines 451–457 and 515–520), the converse `(i) ⇒ (ii)` asserts
   that strict contraction `‖exp(x Q)‖_{op} < 1` for all `x > 0` forces
   `⟨Q a, a⟩ < 0` for every nonzero `a`. In fact, on the paper's own critical
   dissipative Jordan blocks `J_n(-cos(π / (n + 1)))` for every `n ≥ 2`, the isometric
   subspace vanishes so `‖exp(x J_n(-cos(π / (n + 1))))‖_{op} < 1` for all `x > 0`,
   even though `det(J_n(-cos(π / (n + 1))) + J_n(-cos(π / (n + 1)))ᵀ) = 0` yields a
   nonzero vector `a` with `⟨J_n(-cos(π / (n + 1))) a, a⟩ = 0`
   (`upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero`).
-/

public section

noncomputable section

open Filter NormedSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_14015

/-! ### 1. Discrepancy in the Second Milovanović–Milovanović Converse -/

private def milovanovicWitness (k : ℕ) : ℝ :=
  if k = 1 then 1 else if k = 2 then -1 else 0

private lemma milovanovicWitness_zero : milovanovicWitness 0 = 0 := by simp [milovanovicWitness]

private lemma milovanovicWitness_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    milovanovicWitness k = 0 := by
  have hk1 : k ≠ 1 := by omega
  have hk2 : k ≠ 2 := by omega
  simp [milovanovicWitness, hk1, hk2]

private lemma milovanovicWitness_sum_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (milovanovicWitness k) ^ 2 = 2 := by
  have hIcc : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Icc 3 n, (milovanovicWitness k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [milovanovicWitness_of_three_le (Finset.mem_Icc.mp hk).1, sq_eq_zero_iff]
  rw [htail]
  norm_num [milovanovicWitness]

private lemma five_le_milovanovicWitness_sum_diff {n : ℕ} (hn : 2 ≤ n) :
    5 ≤ ∑ k ∈ Finset.Icc 1 n, (milovanovicWitness k - milovanovicWitness (k - 1)) ^ 2 := by
  have hle :
      ∑ k ∈ Finset.Icc 1 2, (milovanovicWitness k - milovanovicWitness (k - 1)) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, (milovanovicWitness k - milovanovicWitness (k - 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (a := 1) hn)
      fun _ _ _ ↦ sq_nonneg _
  have h12 :
      ∑ k ∈ Finset.Icc 1 2, (milovanovicWitness k - milovanovicWitness (k - 1)) ^ 2 = 5 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [milovanovicWitness]
  linarith

private lemma cos_two_pi_div_two_mul_add_one_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 2 * Real.pi / (2 * (n : ℝ) + 1) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]

private lemma sum_Icc_one_eq_sum_fin (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k : Fin n, f (k.1 + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- For every `n ≥ 2`, the sequence `(0, 1, -1, 0, ...)` violates the printed minus-sign bound
`2 (1 - cos(2π / (2n + 1))) ∑_{k=1}^n a_k^2 ≥ ∑_{k=1}^n (a_k - a_{k-1})^2` in the second
Milovanović-Milovanović converse inequality. -/
theorem forall_ge_two_exists_counterexample_milovanovic_converse_second_printed
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧
      2 * (1 - Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
          (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) <
        ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) ^ 2 := by
  refine ⟨milovanovicWitness, milovanovicWitness_zero, ?_⟩
  rw [milovanovicWitness_sum_sq hn]
  have hcos := cos_two_pi_div_two_mul_add_one_pos hn
  have hdiff := five_le_milovanovicWitness_sum_diff hn
  linarith

/-- Unconstrained `Fin n → ℝ` counterpart of
`forall_ge_two_exists_counterexample_milovanovic_converse_second_printed` for every `n ≥ 2`. -/
theorem forall_ge_two_exists_counterexample_milovanovic_converse_second_printed_fin
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Fin n → ℝ,
      2 * (1 - Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) <
        ∑ k : Fin n,
          (v k - if _ : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0) ^ 2 := by
  let v : Fin n → ℝ := fun k ↦ milovanovicWitness (k.1 + 1)
  refine ⟨v, ?_⟩
  have hIcc_sq :
      (∑ k : Fin n, (v k) ^ 2) = ∑ k ∈ Finset.Icc 1 n, (milovanovicWitness k) ^ 2 := by
    rw [sum_Icc_one_eq_sum_fin]
  have hIcc_diff :
      (∑ k : Fin n, (v k - if _ : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n, (milovanovicWitness k - milovanovicWitness (k - 1)) ^ 2 := by
    rw [sum_Icc_one_eq_sum_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · dsimp [v]
      rw [show k.1 - 1 + 1 = k.1 by omega]
    · have hk0 : k.1 = 0 := by omega
      simp [v, hk0, milovanovicWitness_zero]
  rw [hIcc_sq, hIcc_diff, milovanovicWitness_sum_sq hn]
  have hcos := cos_two_pi_div_two_mul_add_one_pos hn
  have hdiff := five_le_milovanovicWitness_sum_diff hn
  linarith

/-- At `n = 1`, the printed inequality in the second Milovanović-Milovanović converse happens to
hold non-sharply because `2 (1 - cos(2π / 3)) = 3 ≥ 1`. -/
theorem milovanovic_converse_second_printed_holds_one (a : ℕ → ℝ) (ha₀ : a 0 = 0) :
    ∑ k ∈ Finset.Icc 1 1, (a k - a (k - 1)) ^ 2 ≤
      2 * (1 - Real.cos (2 * Real.pi / (2 * (1 : ℝ) + 1))) *
        (∑ k ∈ Finset.Icc 1 1, (a k) ^ 2) := by
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Nat.sub_self, ha₀, sub_zero]
  have harg : 2 * Real.pi / (2 * (1 : ℝ) + 1) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  nlinarith [sq_nonneg (a 1)]

/-! ### 2. Discrepancies in the Generalized Second Inequality and Bessel Bound -/

private lemma cos_two_pi_div_five_lt_five_div_sixteen :
    Real.cos (2 * Real.pi / 5) < 5 / 16 := by
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos θ
  have hcos_eq : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    have harg : 3 * θ = 2 * Real.pi - 2 * θ := by dsimp [θ]; ring
    rw [harg, Real.cos_two_pi_sub]
  have h3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
  have h2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
  have hpoly : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hc_lt_one : c < 1 := by
    simpa [c, Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hc_lt_one.ne)
  by_contra! hge
  nlinarith [sq_nonneg (c - 5 / 16)]

/-- Elementary rational-polynomial bound `exp(4 cos(2π / 5)) < 4` obtained from the minimal
quadratic `4 cos²(2π / 5) + 2 cos(2π / 5) - 1 = 0` and `(exp 1)^5 < 3^5 < 4^4`. -/
theorem exp_four_mul_cos_two_pi_div_five_lt_four :
    Real.exp (4 * Real.cos (2 * Real.pi / 5)) < 4 := by
  have hc : Real.cos (2 * Real.pi / 5) < 5 / 16 := cos_two_pi_div_five_lt_five_div_sixteen
  have h16 : 16 * Real.cos (2 * Real.pi / 5) < 5 := by linarith
  have hpow : (Real.exp (4 * Real.cos (2 * Real.pi / 5))) ^ 4 < (4 : ℝ) ^ 4 := by
    calc
      (Real.exp (4 * Real.cos (2 * Real.pi / 5))) ^ 4
          = Real.exp (4 * (4 * Real.cos (2 * Real.pi / 5))) := by
              rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (16 * Real.cos (2 * Real.pi / 5)) := by ring_nf
      _ < Real.exp 5 := Real.exp_lt_exp.mpr h16
      _ = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
      _ < (4 : ℝ) ^ 4 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow

/-- Explicit counterexample at `n = 2`, `x = 2`, and `a = (0, 1)` to the printed generalized
second inequality: the right-hand side is `exp(4 cos(2π / 5)) < 4`, whereas the left-hand side is
`4 + exp(-2) > 4`. -/
theorem counterexample_generalized_ftt_second_printed :
    let x : ℝ := 2
    let a : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (2 : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 2, (a j) ^ 2) <
      (∑ j ∈ Finset.Ico 1 2,
          (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (2 - j + k)) ^ 2) +
        Real.exp (-x) * (a 2) ^ 2 := by
  dsimp only
  have hIcc : (∑ j ∈ Finset.Icc 1 2, (if j = 2 then (1 : ℝ) else 0) ^ 2) = 1 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hIco :
      (∑ j ∈ Finset.Ico 1 2,
          (∑ k ∈ Finset.range (j + 1),
            (2 : ℝ) ^ k / (k.factorial : ℝ) * (if 2 - j + k = 2 then (1 : ℝ) else 0)) ^ 2) =
        4 := by
    rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hIcc, hIco]
  have harg : 2 * (2 : ℝ) * Real.cos (2 * Real.pi / (2 * (2 : ℝ) + 1)) =
      4 * Real.cos (2 * Real.pi / 5) := by
    ring_nf
  have h2 : (if (2 : ℕ) = 2 then (1 : ℝ) else 0) = 1 := by norm_num
  rw [harg, mul_one, h2, one_pow, mul_one]
  linarith [exp_four_mul_cos_two_pi_div_five_lt_four, Real.exp_pos (-2)]

/-- Existential negation of the universally quantified printed generalized second inequality for
`1 ≤ n` and `0 ≤ x`. -/
theorem not_forall_generalized_ftt_second_printed :
    ∃ (n : ℕ) (x : ℝ) (a : ℕ → ℝ), 1 ≤ n ∧ 0 ≤ x ∧
      Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
          (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) <
        (∑ j ∈ Finset.Ico 1 n,
            (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2) +
          Real.exp (-x) * (a n) ^ 2 :=
  ⟨2, 2, fun k ↦ if k = 2 then 1 else 0, by decide, by norm_num,
    counterexample_generalized_ftt_second_printed⟩

/-- Explicit counterexample at `n = 2` and `x = 2` to the printed Bessel partial-sum bound: the
right-hand side `1 - exp(-2) + exp(4 cos(2π / 5))` is strictly below `1 + 4 = 5`, while the
partial sum equals `5`. -/
theorem counterexample_bessel_partial_second_printed :
    let x : ℝ := 2
    1 - Real.exp (-x) + Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (2 : ℝ) + 1))) <
      ∑ j ∈ Finset.range 2, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := by
  dsimp only
  have hsum : (∑ j ∈ Finset.range 2, (2 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) = 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have harg : 2 * (2 : ℝ) * Real.cos (2 * Real.pi / (2 * (2 : ℝ) + 1)) =
      4 * Real.cos (2 * Real.pi / 5) := by
    ring_nf
  rw [hsum, harg]
  linarith [exp_four_mul_cos_two_pi_div_five_lt_four, Real.exp_pos (-2)]

/-- Existential negation of the universally quantified printed Bessel partial-sum bound for
`1 ≤ n` and `0 ≤ x`. -/
theorem not_forall_bessel_partial_second_printed :
    ∃ (n : ℕ) (x : ℝ), 1 ≤ n ∧ 0 ≤ x ∧
      1 - Real.exp (-x) + Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) <
        ∑ j ∈ Finset.range n, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) :=
  ⟨2, 2, by decide, by norm_num, counterexample_bessel_partial_second_printed⟩

/-- At `n = 1`, the printed Bessel partial-sum bound reduces to the identity `1 ≤ 1` for every
`x : ℝ`, confirming that `n = 2` is the minimal counterexample size. -/
theorem bessel_partial_second_printed_holds_one (x : ℝ) :
    ∑ j ∈ Finset.range 1, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) ≤
      1 - Real.exp (-x) + Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (1 : ℝ) + 1))) := by
  rw [Finset.sum_range_one]
  have harg : 2 * Real.pi / (2 * (1 : ℝ) + 1) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num
  have hmul : -(2 * x * (1 / 2)) = -x := by ring
  rw [hmul]
  linarith

/-! ### 3. Strict Lumer-Phillips Converse on Critical Upper Jordan Blocks -/

private lemma add_transpose_mulVec_eq_zero_of_inner_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQdiss : Q.IsDissipative)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ⟪Q.toEuclideanLin v, v⟫_ℝ = 0) :
    (Q + Qᵀ) *ᵥ v.ofLp = 0 := by
  have hpsd : (-(Q + Qᵀ)).PosSemidef := by
    have heq : -(Q + Qᵀ) = (2 : ℝ) • (-Q.infinitesimalStrain) := by
      rw [Matrix.infinitesimalStrain_def, smul_neg, smul_smul]
      norm_num
    rw [heq]
    exact (Matrix.isDissipative_iff_neg_infinitesimalStrain_posSemidef.mp hQdiss).smul zero_le_two
  have hdot : star v.ofLp ⬝ᵥ (-(Q + Qᵀ)) *ᵥ v.ofLp = 0 := by
    have hinner := Matrix.inner_toEuclideanCLM (-(Q + Qᵀ)) v v
    rw [Matrix.toEuclideanCLM_apply, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply,
      inner_neg_right, inner_add_right] at hinner
    have h1 : ⟪v, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin v, v⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪v, Qᵀ.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin v, v⟫_ℝ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [star_trivial, ← hinner, h1, h2, hv]
    ring
  have hneg : (-(Q + Qᵀ)) *ᵥ v.ofLp = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hdot
  rwa [Matrix.neg_mulVec, neg_eq_zero] at hneg

private lemma upperJordanBlock_mulVec_apply {n : ℕ} (α : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (Matrix.upperJordanBlock n α *ᵥ v) i =
      α * v i + if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin n, Matrix.upperJordanBlock n α i j * v j) =
        ∑ j : Fin n, ((if i = j then α * v j else 0) +
          if (j : ℕ) = i.1 + 1 then v j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.upperJordanBlock_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, add_right_inj]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin n)]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ i.1 + 1 from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjlt : (j : ℕ) < n := j.2
    simp [show (j : ℕ) ≠ i.1 + 1 by omega]

private lemma transpose_add_upperJordanBlock_mulVec_apply {n : ℕ} (α : ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    ((Matrix.upperJordanBlock n α + (Matrix.upperJordanBlock n α)ᵀ) *ᵥ v) i =
      2 * α * v i + (if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0) +
        if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.add_mulVec, Pi.add_apply, upperJordanBlock_mulVec_apply]
  have htr :
      ((Matrix.upperJordanBlock n α)ᵀ *ᵥ v) i =
        α * v i + if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hsum :
        (∑ j : Fin n, (Matrix.upperJordanBlock n α)ᵀ i j * v j) =
          ∑ j : Fin n, ((if j = i then α * v j else 0) +
            if (i : ℕ) = j.1 + 1 then v j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.upperJordanBlock_apply]
      by_cases hji : j = i <;> simp [hji]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, add_right_inj]
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin n)]
      · have hiff : (⟨i.1 - 1, by omega⟩ : Fin n).1 + 1 = i.1 := by dsimp; omega
        simp [hiff]
      · intro j _ hj; simp [show (i : ℕ) ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show (i : ℕ) ≠ j.1 + 1 by omega]
  rw [htr]
  ring

private lemma eq_zero_of_transpose_add_upperJordanBlock_mulVec {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {v : Fin n → ℝ}
    (hv0 : (Matrix.upperJordanBlock n α + (Matrix.upperJordanBlock n α)ᵀ) *ᵥ v = 0)
    (hv1 : (Matrix.upperJordanBlock n α + (Matrix.upperJordanBlock n α)ᵀ) *ᵥ
      (Matrix.upperJordanBlock n α *ᵥ v) = 0) :
    v = 0 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let penultIdx : Fin n := ⟨n - 2, Nat.sub_lt (by omega) (by omega)⟩
  have h0 : 2 * α * v lastIdx + v penultIdx = 0 := by
    have h := congrFun hv0 lastIdx
    rw [transpose_add_upperJordanBlock_mulVec_apply] at h
    simpa [lastIdx, penultIdx, show ¬ (n - 1 + 1 < n) by omega, show 0 < n - 1 by omega,
      show n - 1 - 1 = n - 2 by omega] using h
  have h1 : 2 * α * (α * v lastIdx) + (α * v penultIdx + v lastIdx) = 0 := by
    have h := congrFun hv1 lastIdx
    rw [transpose_add_upperJordanBlock_mulVec_apply] at h
    simp only [lastIdx, show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte, add_zero,
      show 0 < n - 1 by omega, show n - 1 - 1 = n - 2 by omega] at h
    rw [upperJordanBlock_mulVec_apply, upperJordanBlock_mulVec_apply] at h
    simpa [penultIdx, show ¬ (n - 1 + 1 < n) by omega, show n - 2 + 1 < n by omega,
      show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ from
        Fin.ext (by dsimp; omega)] using h
  have hv_last : v lastIdx = 0 := by linear_combination h1 - α * h0
  have hback : ∀ k : ℕ, k < n → v ⟨n - 1 - k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | d
      · simpa [lastIdx] using hv_last
      · let r : Fin n := ⟨n - 1 - d, by omega⟩
        have hr_val : r.1 = n - 1 - d := rfl
        have hr := congrFun hv0 r
        rw [transpose_add_upperJordanBlock_mulVec_apply] at hr
        have hr_zero : v r = 0 := ih d (by omega) (by omega)
        have hpos : 0 < r.1 := by omega
        have hnext : (if h : r.1 + 1 < n then v ⟨r.1 + 1, h⟩ else 0) = 0 := by
          split_ifs with hlt
          · have hfin : (⟨n - 1 - (d - 1), by omega⟩ : Fin n) = ⟨r.1 + 1, hlt⟩ :=
              Fin.ext (by dsimp; omega)
            simpa only [hfin] using ih (d - 1) (by omega) (by omega)
          · rfl
        simp only [hr_zero, mul_zero, zero_add, hnext, hpos, ↓reduceDIte] at hr
        have hfin : (⟨r.1 - 1, by omega⟩ : Fin n) = ⟨n - 1 - (d + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at hr
  ext i
  have hfin : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i :=
    Fin.ext (by change n - 1 - (n - 1 - i.1) = i.1; omega)
  simpa only [hfin, Pi.zero_apply] using hback (n - 1 - i.1) (by omega)

open scoped Matrix.Norms.L2Operator in
/-- For every `n ≥ 2` and every real `α` for which `J_n(α)` generates a contractive semigroup,
its isometric subspace `W_{J_n(α)}` is trivial. -/
theorem isometrySubspace_upperJordanBlock_eq_bot {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x →
      ‖NormedSpace.exp (x • Matrix.upperJordanBlock n α)‖ ≤ 1) :
    isometrySubspace (Matrix.upperJordanBlock n α) hQ = ⊥ := by
  have hQdiss : (Matrix.upperJordanBlock n α).IsDissipative :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mpr hQ
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hw_inner : ⟪(Matrix.upperJordanBlock n α).toEuclideanLin w, w⟫_ℝ = 0 := by
    have h0 := mem_isometrySubspace_iff_forall_pow_inner_eq_zero.mp hw 0
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using h0
  have hQw_mem : (Matrix.upperJordanBlock n α).toEuclideanLin w ∈
      isometrySubspace (Matrix.upperJordanBlock n α) hQ :=
    toEuclideanLin_mem_isometrySubspace hw
  have hQw_inner :
      ⟪(Matrix.upperJordanBlock n α).toEuclideanLin
          ((Matrix.upperJordanBlock n α).toEuclideanLin w),
        (Matrix.upperJordanBlock n α).toEuclideanLin w⟫_ℝ = 0 := by
    have h0 := mem_isometrySubspace_iff_forall_pow_inner_eq_zero.mp hQw_mem 0
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using h0
  have hv0 : (Matrix.upperJordanBlock n α + (Matrix.upperJordanBlock n α)ᵀ) *ᵥ w.ofLp = 0 :=
    add_transpose_mulVec_eq_zero_of_inner_eq_zero hQdiss hw_inner
  have hv1 :
      (Matrix.upperJordanBlock n α + (Matrix.upperJordanBlock n α)ᵀ) *ᵥ
          (Matrix.upperJordanBlock n α *ᵥ w.ofLp) = 0 := by
    have hofLp :
        ((Matrix.upperJordanBlock n α).toEuclideanLin w).ofLp =
          Matrix.upperJordanBlock n α *ᵥ w.ofLp := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]
    rw [← hofLp]
    exact add_transpose_mulVec_eq_zero_of_inner_eq_zero hQdiss hQw_inner
  exact WithLp.ofLp_injective 2
    (eq_zero_of_transpose_add_upperJordanBlock_mulVec hn α hv0 hv1)

open scoped Matrix.Norms.L2Operator in
/-- Every dissipative upper Jordan block `J_n(α)` of size `n ≥ 2` (i.e., with
`α ≤ -cos(π / (n + 1))`) generates a strictly contractive semigroup `‖exp(x J_n(α))‖ < 1` for
all `x > 0`. -/
theorem forall_pos_norm_exp_smul_upperJordanBlock_lt_one_of_isDissipative
    {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ≤ -Real.cos (Real.pi / ((n : ℝ) + 1))) :
    ∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Matrix.upperJordanBlock n α)‖ < 1 := by
  have hQdiss : (Matrix.upperJordanBlock n α).IsDissipative :=
    (isDissipative_upperJordanBlock_iff (by omega) α).mpr hα
  have hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Matrix.upperJordanBlock n α)‖ ≤ 1 :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp hQdiss
  exact (forall_pos_norm_exp_smul_lt_one_iff_isometrySubspace_eq_bot _).mpr
    ⟨hQ, isometrySubspace_upperJordanBlock_eq_bot hn α hQ⟩

private lemma exists_ne_zero_inner_eq_zero_of_det_transpose_add_eq_zero {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hdet : (Qᵀ + Q).det = 0) :
    ∃ a : EuclideanSpace ℝ (Fin n), a ≠ 0 ∧ ⟪Q.toEuclideanLin a, a⟫_ℝ = 0 := by
  let B : Matrix (Fin n) (Fin n) ℝ := Qᵀ + Q
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  rw [hB.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
  rcases hdet with ⟨i₀, _, hi₀⟩
  let a : EuclideanSpace ℝ (Fin n) := hB.eigenvectorBasis i₀
  have ha_norm : ‖a‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i₀
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha_norm
  have ha_mul : B *ᵥ a.ofLp = 0 := by
    have hmul := hB.mulVec_eigenvectorBasis i₀
    have hi₀' : hB.eigenvalues i₀ = 0 := by exact_mod_cast hi₀
    rw [hi₀', zero_smul] at hmul
    exact hmul
  have ha_inner : ⟪Q.toEuclideanLin a, a⟫_ℝ = 0 := by
    have hinner := Matrix.inner_toEuclideanCLM B a a
    rw [ha_mul, dotProduct_zero, Matrix.toEuclideanCLM_apply, map_add, LinearMap.add_apply,
      inner_add_right] at hinner
    have h1 : ⟪a, Qᵀ.toEuclideanLin a⟫_ℝ = ⟪Q.toEuclideanLin a, a⟫_ℝ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have h2 : ⟪a, Q.toEuclideanLin a⟫_ℝ = ⟪Q.toEuclideanLin a, a⟫_ℝ := real_inner_comm _ _
    linarith
  exact ⟨a, ha_ne, ha_inner⟩

open scoped Matrix.Norms.L2Operator in
/-- For every `n ≥ 2`, the critical upper Jordan block `Q = J_n(-cos(π / (n + 1)))` is
dissipative and generates a strictly contractive semigroup `‖exp(x Q)‖ < 1` for all `x > 0`, yet
possesses a nonzero vector `a` with `⟨Q a, a⟩ = 0`, refuting the unqualified converse direction of
the strict Lumer-Phillips statement across every dimension `n ≥ 2`. -/
theorem upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero
    {n : ℕ} (hn : 2 ≤ n) :
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.upperJordanBlock n (-Real.cos (Real.pi / ((n : ℝ) + 1)))
    Q.IsDissipative ∧
      (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ∧
      ∃ a : EuclideanSpace ℝ (Fin n), a ≠ 0 ∧ ⟪Q.toEuclideanLin a, a⟫_ℝ = 0 := by
  dsimp only
  let α : ℝ := -Real.cos (Real.pi / ((n : ℝ) + 1))
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.upperJordanBlock n α
  have hQdiss : Q.IsDissipative := (isDissipative_upperJordanBlock_iff (by omega) α).mpr le_rfl
  have hstrict : ∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1 :=
    forall_pos_norm_exp_smul_upperJordanBlock_lt_one_of_isDissipative hn le_rfl
  have hdet : (Qᵀ + Q).det = 0 := by
    rw [det_transpose_add_upperJordanBlock, eval_chebyshevU_eq_zero_iff]
    refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    have harg : (n : ℝ) * Real.pi / ((n : ℝ) + 1) = Real.pi - Real.pi / ((n : ℝ) + 1) := by
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [harg, Real.cos_pi_sub]
  exact ⟨hQdiss, hstrict, exists_ne_zero_inner_eq_zero_of_det_transpose_add_eq_zero Q hdet⟩

open scoped Matrix.Norms.L2Operator in
/-- Concrete `2 × 2` specialization of
`upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero`: `J_2(-1 / 2)` is
dissipative and satisfies `‖exp(x J_2(-1 / 2))‖ < 1` for all `x > 0`, while `a = (1, 1)` is a
nonzero vector with `⟨J_2(-1 / 2) a, a⟩ = 0`. -/
theorem counterexample_strict_lumer_phillips_upperJordanBlock_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.upperJordanBlock 2 (-1 / 2)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Q.IsDissipative ∧
      (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ∧
      a ≠ 0 ∧ ⟪Q.toEuclideanLin a, a⟫_ℝ = 0 := by
  dsimp only
  have hα : (-1 / 2 : ℝ) = -Real.cos (Real.pi / ((2 : ℕ) + 1)) := by
    norm_num [Real.cos_pi_div_three]
  have hcrit := upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero (n := 2)
    (by decide)
  dsimp only at hcrit
  rw [← hα] at hcrit
  refine ⟨hcrit.1, hcrit.2.1, ?_, ?_⟩
  · intro h0
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp at h00
  · rw [inner_upperJordanBlock_toEuclideanLin]; simp [Fin.sum_univ_two]; norm_num

/-! ### 4. Non-Degenerate Intended-Domain Joint Benchmark (`n = 3`) -/

open scoped Matrix.Norms.L2Operator in
/-- Joint non-degenerate `3 × 3` intended-domain benchmark simultaneously verifying critical
dissipativity and strict semigroup contraction for `J_3(-√2 / 2)`, together with dissipativity
of the critical corner-perturbed Jordan blocks `J̃_3(-cos(2π / 7))` and `-J̃_3(cos(π / 7))`. -/
theorem intended_domain_benchmark_fin_three :
    (Matrix.upperJordanBlock 3 (-Real.sqrt 2 / 2)).IsDissipative ∧
      (∀ x : ℝ, 0 < x →
        ‖NormedSpace.exp (x • Matrix.upperJordanBlock 3 (-Real.sqrt 2 / 2))‖ < 1) ∧
      (perturbedJordanBlock 3 (-Real.cos (2 * Real.pi / 7))).IsDissipative ∧
      (-perturbedJordanBlock 3 (Real.cos (Real.pi / 7))).IsDissipative := by
  have hα : (-Real.sqrt 2 / 2 : ℝ) = -Real.cos (Real.pi / ((3 : ℕ) + 1)) := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four, neg_div]
  have hcrit := upperJordanBlock_critical_strict_contraction_and_exists_inner_eq_zero (n := 3)
    (by decide)
  dsimp only at hcrit; rw [← hα] at hcrit
  refine ⟨hcrit.1, hcrit.2.1, ?_, ?_⟩
  · rw [isDissipative_perturbedJordanBlock_iff (by decide : 1 ≤ 3)]; norm_num
  · rw [isDissipative_neg_perturbedJordanBlock_iff (by decide : 1 ≤ 3)]; norm_num

/-- Non-degeneracy witness for the `3 × 3` intended-domain benchmark: the superdiagonal shift has
nonzero square, and neither `J_3(-√2 / 2)` nor `J̃_3(-cos(2π / 7))` commutes with its transpose.
-/
theorem upperJordanBlock_fin_three_non_normal_and_non_nilpotent_sq :
    (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 ≠ 0 ∧
      ¬ Commute (Matrix.upperJordanBlock 3 (-Real.sqrt 2 / 2))
          (Matrix.upperJordanBlock 3 (-Real.sqrt 2 / 2))ᵀ ∧
      ¬ Commute (perturbedJordanBlock 3 (-Real.cos (2 * Real.pi / 7)))
          (perturbedJordanBlock 3 (-Real.cos (2 * Real.pi / 7)))ᵀ := by
  refine ⟨PaperLib.Matrix.superdiagonalShift_fin_three_sq_ne_zero, ?_, ?_⟩
  · intro hcomm
    have h00 := congrFun (congrFun hcomm.eq 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.upperJordanBlock_apply] at h00; norm_num at h00
  · intro hcomm
    have h00 := congrFun (congrFun hcomm.eq 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      perturbedJordanBlock_apply] at h00; norm_num at h00

end Papers.arxiv_2305_14015
