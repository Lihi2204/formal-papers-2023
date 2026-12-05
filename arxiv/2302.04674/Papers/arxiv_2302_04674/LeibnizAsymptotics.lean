module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04674.FutureTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete Leibniz Rules, Asymptotic Equivalence, and Benchmark Weights

This module formalizes the current-instant integer-order sum collapse, the discrete Leibniz
product rules for untempered and `w`-tempered nabla fractional operators, the asymptotic
equivalence between `w`-tempered Riemann--Liouville and Caputo fractional differences as
`k → +∞` and `a → -∞` (together with unbounded-weight sharpness counterexamples), and the
analytical kernel-sign and benchmark-weight properties from Section 3.2 and Section 4 of Yiheng
Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered
fractional calculus"* (`arXiv:2302.04674v1`, lines 1021--1228 and 1500--1627 of `TEquation.tex`).

## Main declarations

* `Papers.arxiv_2302_04674.temperedNablaDiff_current_series_collapse`: collapse of the
  current-instant backward Taylor double sum and rising-factorial boundary bracket for integer
  orders to the single `n`-th `w`-tempered nabla difference `temperedNablaDiff n w x k`.
* `Papers.arxiv_2302_04674.backwardDiff_iter_mul`,
  `Papers.arxiv_2302_04674.temperedNablaDiff_mul`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_mul`,
  `Papers.arxiv_2302_04674.temperedRLNabla_mul`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_mul`,
  `Papers.arxiv_2302_04674.tempered_leibniz_rules`: untempered and `w`-tempered discrete Leibniz
  product rules for integer-order, Grünwald--Letnikov, Riemann--Liouville, and Caputo operators.
* `Papers.arxiv_2302_04674.tendsto_risingPow_neg_atTop`,
  `Papers.arxiv_2302_04674.tendsto_temperedRL_sub_Caputo_atTop`,
  `Papers.arxiv_2302_04674.tendsto_temperedRL_sub_Caputo_base_atBot`,
  `Papers.arxiv_2302_04674.tendsto_expRL_sub_Caputo_atTop`,
  `Papers.arxiv_2302_04674.errata_theorem3_12_eq3_81_unbounded_weight_counterexample`,
  `Papers.arxiv_2302_04674.errata_theorem3_12_eq3_82_unbounded_weight_counterexample`:
  asymptotic decay of negative-exponent rising powers, vanishing discrepancy between `w`-tempered
  Riemann--Liouville and Caputo differences as `k → +∞` and `a → -∞` under boundedness,
  exponential specialization, and unbounded-weight sharpness counterexamples.
* `Papers.arxiv_2302_04674.risingPow_kernel_zero_eq_one`,
  `Papers.arxiv_2302_04674.risingPow_kernel_neg_of_mem_Ioo_zero_one`,
  `Papers.arxiv_2302_04674.risingPow_kernel_pos_of_mem_Ioo_neg_one_zero`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_half_pow_eq_sum`: Grünwald--Letnikov
  rising-factorial kernel sign laws on `(0, 1)` and `(-1, 0)` and geometric-weight expansion for
  `w(k) = (1 / 2)^{k - a}`.
* `Papers.arxiv_2302_04674.benchmarkWeight_sqrt_two_properties`,
  `Papers.arxiv_2302_04674.benchmarkWeight_neg_pi_properties`,
  `Papers.arxiv_2302_04674.benchmarkWeight_alternating_properties`,
  `Papers.arxiv_2302_04674.benchmarkWeight_sin_quarter_properties`: nonvanishing on
  `discreteGrid a`, sign/monotonicity/oscillation laws, and uniform inverse bounds for the four
  benchmark tempering weights, together with asymptotic Caputo equivalence on the oscillatory sine
  weight.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Eq3.72}`: `temperedNablaDiff_current_series_collapse`.
  - `\label{Theorem3.11}`, `\label{Eq3.73}`--`\label{Eq3.76}`: `backwardDiff_iter_mul`,
    `temperedNablaDiff_mul`, `temperedGrunwaldNabla_mul`, `temperedRLNabla_mul`,
    `temperedCaputoNabla_mul`, `tempered_leibniz_rules`.
  - `\label{Theorem3.12}`, `\label{Eq3.81}`--`\label{Eq3.82}`: `tendsto_risingPow_neg_atTop`,
    `tendsto_temperedRL_sub_Caputo_atTop`, `tendsto_temperedRL_sub_Caputo_base_atBot`,
    `tendsto_expRL_sub_Caputo_atTop`,
    `errata_theorem3_12_eq3_81_unbounded_weight_counterexample`,
    `errata_theorem3_12_eq3_82_unbounded_weight_counterexample`.
  - `\label{Section4}` (lines 1500--1532 and 1619--1626):
    `risingPow_kernel_zero_eq_one`, `risingPow_kernel_neg_of_mem_Ioo_zero_one`,
    `risingPow_kernel_pos_of_mem_Ioo_neg_one_zero`, `temperedGrunwaldNabla_half_pow_eq_sum`,
    `benchmarkWeight_sqrt_two_properties`, `benchmarkWeight_neg_pi_properties`,
    `benchmarkWeight_alternating_properties`, `benchmarkWeight_sin_quarter_properties`.

## Formalization Notes

* In `Theorem3.12` (`Eq3.81`--`Eq3.82`) of `arXiv:2302.04674v1`, the proof on line 1215 of
  `TEquation.tex` explicitly uses boundedness of the weight and initial-difference factors,
  whereas the theorem statement allows an arbitrary nonvanishing weight
  `w : \mathbb{N}_{a+1} \to \mathbb{R} \setminus \{0\}`. For `w(t) = 2^{-t}` and `x(t) = 1`
  (`n = 1`, `α = 1 / 2`), the ratio `w(a) / w(k) = 2^{k - a}` outpaces `(k - a)^{-1/2}` so both
  differences remain bounded below by `2`
  (`errata_theorem3_12_eq3_81_unbounded_weight_counterexample` and
  `errata_theorem3_12_eq3_82_unbounded_weight_counterexample`). Including the boundedness
  hypotheses used in the authors' proof restores both limits.
* In `Section4` (line 1501 of `TEquation.tex` in `arXiv:2302.04674v1`), the prose states that for
  `α ∈ (0, 1)`, `(i + 1)^{\overline{-α - 1}} / Γ(-α) < 0` for `i ∈ \mathbb{N}_0^{k - a - 1}`. At
  `i = 0`, `1^{\overline{-α - 1}} / Γ(-α) = Γ(-α) / (Γ(1) Γ(-α)) = 1 > 0`
  (`risingPow_kernel_zero_eq_one`); the strict negativity holds for all `1 ≤ i`
  (`risingPow_kernel_neg_of_mem_Ioo_zero_one`).
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Current-instant integer-order sum collapse -/

private lemma sum_neg_one_pow_mul_choose (d : ℕ) :
    (∑ s ∈ Finset.range (d + 1), (-1 : ℝ) ^ s * (d.choose s : ℝ)) =
      if d = 0 then 1 else 0 := by
  induction d with
  | zero => simp
  | succ d _ =>
    simp only [Nat.succ_ne_zero d, ↓reduceIte]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid :
        (∑ s ∈ Finset.range d, (-1 : ℝ) ^ (s + 1) * ((d + 1).choose (s + 1) : ℝ)) =
          (∑ s ∈ Finset.range d, (-1 : ℝ) ^ (s + 1) * (d.choose (s + 1) : ℝ)) -
            ∑ s ∈ Finset.range d, (-1 : ℝ) ^ s * (d.choose s : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hch : (((d + 1).choose (s + 1) : ℕ) : ℝ) =
          (d.choose s : ℝ) + (d.choose (s + 1) : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [hch, pow_succ]
      ring
    rw [hmid]
    have hsplit1 := Finset.sum_range_succ' (fun s ↦ (-1 : ℝ) ^ s * (d.choose s : ℝ)) d
    have hsplit2 := Finset.sum_range_succ (fun s ↦ (-1 : ℝ) ^ s * (d.choose s : ℝ)) d
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
      at hsplit1 hsplit2 ⊢
    have hpow : (-1 : ℝ) ^ (d + 1) = -((-1 : ℝ) ^ d) := by rw [pow_succ]; ring
    linarith

private lemma sum_range_triangle (M : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1), F j i) =
      ∑ i ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M - i + 1), F (s + i) i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := M + 1)]
    symm
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one, Nat.zero_add]
    have hsplit :
        (∑ i ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1 - i + 1), F (s + i) i) =
          (∑ i ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M - i + 1), F (s + i) i) +
            ∑ i ∈ Finset.range (M + 1), F (M + 1) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : M + 1 - i = M - i + 1 := Nat.succ_sub hi'
      have hadd : M - i + 1 + i = M + 1 := by omega
      rw [hsub, Finset.sum_range_succ, hadd]
    rw [hsplit, add_assoc]

private lemma sum_range_sub_eq_sum_Icc_local {i n : ℕ} (hin : i ≤ n) (G : ℕ → ℝ) :
    (∑ s ∈ Finset.range (n - i + 1), G (s + i)) = ∑ j ∈ Finset.Icc i n, G j := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hij, hjn⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_Icc.mp hj₁).1
    have h2 := (Finset.mem_Icc.mp hj₂).1
    omega
  · intro s hs
    have hs' : s ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact ⟨s + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s i⟩
  · intro j hj
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]

private lemma inner_current_integer_coeff {i n : ℕ} (hin : i ≤ n) :
    (∑ j ∈ Finset.Icc i n,
      (-1 : ℝ) ^ j * (n.choose j : ℝ) *
        ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ))) =
      if i = n then 1 else 0 := by
  rw [← sum_range_sub_eq_sum_Icc_local hin (fun j ↦
    (-1 : ℝ) ^ j * (n.choose j : ℝ) *
      ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ)))]
  have hrew :
      (∑ s ∈ Finset.range (n - i + 1),
        (-1 : ℝ) ^ (s + i) * (n.choose (s + i) : ℝ) *
          ((ascPochhammer ℝ i).eval (-((s + i : ℕ) : ℝ)) / (i.factorial : ℝ))) =
        (n.choose i : ℝ) *
          ∑ s ∈ Finset.range (n - i + 1), (-1 : ℝ) ^ s * ((n - i).choose s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ascPochhammer_eval_neg_natCast_div_factorial]
    have hch := Ring.choose_smul_choose (n : ℝ) (Nat.le_add_left i s)
    have hsub_cast : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := by rw [Nat.cast_sub hin]
    rw [nsmul_eq_mul, Nat.add_sub_cancel, hsub_cast, Ring.choose_natCast, Ring.choose_natCast,
      Ring.choose_natCast] at hch
    have hsign : (-1 : ℝ) ^ (s + i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ s := by
      rw [pow_add, mul_assoc, ← mul_pow]
      simp
    calc
      (-1 : ℝ) ^ (s + i) * (n.choose (s + i) : ℝ) *
          ((-1 : ℝ) ^ i * ((s + i).choose i : ℝ)) =
          ((-1 : ℝ) ^ (s + i) * (-1 : ℝ) ^ i) *
            (((s + i).choose i : ℝ) * (n.choose (s + i) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ s * ((n.choose i : ℝ) * ((n - i).choose s : ℝ)) := by rw [hsign, hch]
      _ = (n.choose i : ℝ) * ((-1 : ℝ) ^ s * ((n - i).choose s : ℝ)) := by ring
  rw [hrew, sum_neg_one_pow_mul_choose (n - i)]
  by_cases heq : i = n
  · subst heq
    simp
  · have hne : n - i ≠ 0 := by omega
    simp [heq, hne]

private lemma inner_current_risingPow_bracket {i n : ℕ} (hin : i ≤ n) :
    (n.choose i : ℝ) *
        (Real.risingPow (1 - (i : ℝ) + (n : ℝ)) ((i : ℝ) - (n : ℝ)) /
            Real.Gamma ((i : ℝ) - (n : ℝ) + 1) -
          Real.risingPow 0 ((i : ℝ) - (n : ℝ)) /
            Real.Gamma ((i : ℝ) - (n : ℝ) + 1)) =
      if i = n then 1 else 0 := by
  rw [Real.risingPow_zero_eq_zero, zero_div, sub_zero]
  by_cases heq : i = n
  · subst heq
    have harg1 : 1 - (i : ℝ) + (i : ℝ) = 1 := by ring
    have harg2 : (i : ℝ) - (i : ℝ) = 0 := by ring
    have hg1 : Real.Gamma (1 : ℝ) ≠ 0 := by rw [Real.Gamma_one]; exact one_ne_zero
    simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, harg1, harg2, zero_add,
      Real.risingPow_zero 1 hg1, Real.Gamma_one, div_one, mul_one]
  · have hlt : i + 1 ≤ n := Nat.lt_of_le_of_ne hin heq
    have harg : (i : ℝ) - (n : ℝ) + 1 = -(((n - (i + 1) : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]
      ring
    simp only [heq, ↓reduceIte, harg, Real.Gamma_neg_nat_eq_zero, div_zero, mul_zero]

/-- Expanding the `n`-th `w`-tempered backward difference via the current-instant backward Taylor
polynomial of `w * x` collapses identically to the single `i = n` term, both in alternating
rising-factorial double-sum form and in rising-factorial boundary-bracket form. -/
theorem temperedNablaDiff_current_series_collapse (n : ℕ) (w x : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w x k =
        (∑ i ∈ Finset.range (n + 1),
          temperedNablaDiff i w x k *
            ∑ j ∈ Finset.Icc i n,
              (-1 : ℝ) ^ j * (n.choose j : ℝ) *
                ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ))) ∧
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * temperedNablaDiff i w x k *
          (Real.risingPow (1 - (i : ℝ) + (n : ℝ)) ((i : ℝ) - (n : ℝ)) /
              Real.Gamma ((i : ℝ) - (n : ℝ) + 1) -
            Real.risingPow 0 ((i : ℝ) - (n : ℝ)) /
              Real.Gamma ((i : ℝ) - (n : ℝ) + 1))) =
        temperedNablaDiff n w x k := by
  let z : ℝ → ℝ := fun m ↦ w m * x m
  have hfirst :
      temperedNablaDiff n w x k =
        ∑ i ∈ Finset.range (n + 1),
          temperedNablaDiff i w x k *
            ∑ j ∈ Finset.Icc i n,
              (-1 : ℝ) ^ j * (n.choose j : ℝ) *
                ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ)) := by
    rw [temperedNablaDiff_def, backwardDiff_iter_eq_sum_range_ring]
    have hexp :
        (w k)⁻¹ *
            (∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ j * (n.choose j : ℝ) * z (k - (j : ℝ) * 1)) =
          ∑ j ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (j + 1),
              temperedNablaDiff i w x k *
                ((-1 : ℝ) ^ j * (n.choose j : ℝ) *
                  ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_one, sub_natCast_eq_sum_ascPochhammer_backwardDiff j z k, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [temperedNablaDiff_def]
      dsimp only [z]
      ring
    change (w k)⁻¹ *
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (n.choose j : ℝ) * z (k - (j : ℝ) * 1)) = _
    rw [hexp, sum_range_triangle]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.mul_sum,
      sum_range_sub_eq_sum_Icc_local hin (fun j ↦
        (-1 : ℝ) ^ j * (n.choose j : ℝ) *
          ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ)))]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff :
      (n.choose i : ℝ) *
          (Real.risingPow (1 - (i : ℝ) + (n : ℝ)) ((i : ℝ) - (n : ℝ)) /
              Real.Gamma ((i : ℝ) - (n : ℝ) + 1) -
            Real.risingPow 0 ((i : ℝ) - (n : ℝ)) /
              Real.Gamma ((i : ℝ) - (n : ℝ) + 1)) =
        ∑ j ∈ Finset.Icc i n,
          (-1 : ℝ) ^ j * (n.choose j : ℝ) *
            ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ)) :=
    (inner_current_risingPow_bracket hin).trans (inner_current_integer_coeff hin).symm
  calc
    (n.choose i : ℝ) * temperedNablaDiff i w x k *
        (Real.risingPow (1 - (i : ℝ) + (n : ℝ)) ((i : ℝ) - (n : ℝ)) /
            Real.Gamma ((i : ℝ) - (n : ℝ) + 1) -
          Real.risingPow 0 ((i : ℝ) - (n : ℝ)) /
            Real.Gamma ((i : ℝ) - (n : ℝ) + 1)) =
        temperedNablaDiff i w x k *
          ((n.choose i : ℝ) *
            (Real.risingPow (1 - (i : ℝ) + (n : ℝ)) ((i : ℝ) - (n : ℝ)) /
                Real.Gamma ((i : ℝ) - (n : ℝ) + 1) -
              Real.risingPow 0 ((i : ℝ) - (n : ℝ)) /
                Real.Gamma ((i : ℝ) - (n : ℝ) + 1))) := by ring
    _ = temperedNablaDiff i w x k *
          ∑ j ∈ Finset.Icc i n,
            (-1 : ℝ) ^ j * (n.choose j : ℝ) *
              ((ascPochhammer ℝ i).eval (-(j : ℝ)) / (i.factorial : ℝ)) := by rw [hcoeff]

/-! ### Discrete Leibniz product rules -/

/-- Untempered discrete nabla Leibniz rule of integer order `n : ℕ`:
`\nabla^n (f g)(k) = \sum_{i = 0}^n \binom{n}{i} \nabla^i f(k) \nabla^{n - i} g(k - i)`. -/
theorem backwardDiff_iter_mul (n : ℕ) (f g : ℝ → ℝ) :
    ∀ k : ℝ,
      (backwardDiff (1 : ℝ))^[n] (fun m ↦ f m * g m) k =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f k *
            (backwardDiff (1 : ℝ))^[n - i] g (k - (i : ℝ)) := by
  induction n with
  | zero =>
    intro k
    simp
  | succ n ih =>
    intro k
    rw [Function.iterate_succ_apply', backwardDiff_apply, ih k, ih (k - 1),
      ← Finset.sum_sub_distrib]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f k *
              (backwardDiff (1 : ℝ))^[n - i] g (k - (i : ℝ)) -
            (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f (k - 1) *
              (backwardDiff (1 : ℝ))^[n - i] g (k - 1 - (i : ℝ)))) =
          (∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f k *
              (backwardDiff (1 : ℝ))^[n + 1 - i] g (k - (i : ℝ))) +
            ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
                (backwardDiff (1 : ℝ))^[n - i] g (k - ((i + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n + 1 - i = n - i + 1 := Nat.succ_sub hi'
      have hshift1 : k - 1 - (i : ℝ) = k - (i : ℝ) - 1 := by ring
      have hshift2 : k - ((i + 1 : ℕ) : ℝ) = k - (i : ℝ) - 1 := by push_cast; ring
      rw [hsub, Function.iterate_succ_apply' _ (n - i), backwardDiff_apply,
        Function.iterate_succ_apply' _ i, backwardDiff_apply, hshift1, hshift2]
      ring
    rw [hsplit]
    rw [Finset.sum_range_succ' (f := fun i ↦
      (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f k *
        (backwardDiff (1 : ℝ))^[n + 1 - i] g (k - (i : ℝ)))]
    rw [Finset.sum_range_succ (f := fun i ↦
      (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
        (backwardDiff (1 : ℝ))^[n - i] g (k - ((i + 1 : ℕ) : ℝ)))]
    rw [Finset.sum_range_succ' (f := fun i ↦
      ((n + 1).choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] f k *
        (backwardDiff (1 : ℝ))^[n + 1 - i] g (k - (i : ℝ)))]
    rw [Finset.sum_range_succ (f := fun i ↦
      ((n + 1).choose (i + 1) : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
        (backwardDiff (1 : ℝ))^[n + 1 - (i + 1)] g (k - ((i + 1 : ℕ) : ℝ)))]
    have hmid :
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
            (backwardDiff (1 : ℝ))^[n + 1 - (i + 1)] g (k - ((i + 1 : ℕ) : ℝ))) +
          (∑ i ∈ Finset.range n,
            (n.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
              (backwardDiff (1 : ℝ))^[n - i] g (k - ((i + 1 : ℕ) : ℝ))) =
          ∑ i ∈ Finset.range n,
            ((n + 1).choose (i + 1) : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] f k *
              (backwardDiff (1 : ℝ))^[n + 1 - (i + 1)] g (k - ((i + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hch : (((n + 1).choose (i + 1) : ℕ) : ℝ) =
          (n.choose i : ℝ) + (n.choose (i + 1) : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [Nat.succ_sub_succ_eq_sub, hch]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
    linarith [hmid]

/-- Integer-order `w`-tempered discrete Leibniz rule expanding the `n`-th `w`-tempered nabla
difference of `f * g` into `w`-tempered nabla differences of `f` and untempered backward
differences of `g`. -/
theorem temperedNablaDiff_mul (n : ℕ) (w f g : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w (fun m ↦ f m * g m) k =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * temperedNablaDiff i w f k *
          (backwardDiff (1 : ℝ))^[n - i] g (k - (i : ℝ)) := by
  have hassoc : (fun m ↦ w m * (f m * g m)) = fun m ↦ (w m * f m) * g m := by
    ext m; ring
  rw [temperedNablaDiff_def, hassoc, backwardDiff_iter_mul n (fun m ↦ w m * f m) g k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [temperedNablaDiff_def]
  ring

private lemma sub_natCast_notMem_posInts {α : ℝ} (hα : α ∉ posInts) (i : ℕ) :
    α - (i : ℝ) ∉ posInts := by
  intro hmem
  rcases mem_posInts_iff.mp hmem with ⟨m, hm, heq⟩
  apply hα
  rw [mem_posInts_iff]
  refine ⟨m + i, by omega, ?_⟩
  push_cast
  linarith

/-- Discrete Leibniz product rule for the `w`-tempered Grünwald--Letnikov fractional operator at
`k ∈ discreteRay (a + 1)` whenever `α ∉ posInts`. -/
theorem temperedGrunwaldNabla_mul {a α k : ℝ} (hα : α ∉ posInts) (hk : k ∈ discreteRay (a + 1))
    (w f g : ℝ → ℝ) :
    temperedGrunwaldNabla a α w (fun m ↦ f m * g m) k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose α i * temperedNablaDiff i w f k *
          grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ)) := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨M, rfl⟩
  have hfl : Nat.floor (a + 1 + (M : ℝ) - (a + 1)) = M := by
    have hsub : a + 1 + (M : ℝ) - (a + 1) = (M : ℝ) := by ring
    rw [hsub, Nat.floor_natCast]
  rw [temperedGrunwaldNabla_current_series hα hk w (fun m ↦ f m * g m), hfl]
  have hexpand :
      (∑ j ∈ Finset.range (M + 1),
        Ring.choose α j *
          (Real.risingPow (a + 1 + (M : ℝ) - a - (j : ℝ)) ((j : ℝ) - α) /
            Real.Gamma ((j : ℝ) - α + 1)) *
          temperedNablaDiff j w (fun m ↦ f m * g m) (a + 1 + (M : ℝ))) =
        ∑ j ∈ Finset.range (M + 1),
          ∑ i ∈ Finset.range (j + 1),
            Ring.choose α j * (j.choose i : ℝ) *
              (Real.risingPow (a + 1 + (M : ℝ) - a - (j : ℝ)) ((j : ℝ) - α) /
                Real.Gamma ((j : ℝ) - α + 1)) *
              temperedNablaDiff i w f (a + 1 + (M : ℝ)) *
              (backwardDiff (1 : ℝ))^[j - i] g (a + 1 + (M : ℝ) - (i : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [temperedNablaDiff_mul j w f g (a + 1 + (M : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexpand, sum_range_triangle]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk_sub : a + 1 + (M : ℝ) - (i : ℝ) ∈ discreteRay (a + 1) := by
    refine ⟨M - i, ?_⟩
    dsimp only
    rw [Nat.cast_sub hi']
    ring
  have hfl_sub : Nat.floor (a + 1 + (M : ℝ) - (i : ℝ) - (a + 1)) = M - i := by
    have hsub : a + 1 + (M : ℝ) - (i : ℝ) - (a + 1) = ((M - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hi']
      ring
    rw [hsub, Nat.floor_natCast]
  rw [grunwaldNabla_current_series_untempered (sub_natCast_notMem_posInts hα i) hk_sub g,
    hfl_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hch := Ring.choose_add_smul_choose (α - (i : ℝ)) s i
  have hadd_α : α - (i : ℝ) + (i : ℝ) = α := by ring
  rw [hadd_α, nsmul_eq_mul] at hch
  have hch' : Ring.choose α (s + i) * ((s + i).choose i : ℝ) =
      Ring.choose α i * Ring.choose (α - (i : ℝ)) s := by
    linarith [hch]
  rw [hch', Nat.add_sub_cancel]
  have harg1 :
      a + 1 + (M : ℝ) - a - ((s + i : ℕ) : ℝ) =
        a + 1 + (M : ℝ) - (i : ℝ) - a - (s : ℝ) := by
    push_cast; ring
  have harg2 : ((s + i : ℕ) : ℝ) - α = (s : ℝ) - (α - (i : ℝ)) := by push_cast; ring
  rw [harg1, harg2]
  ring

/-- Discrete Leibniz product rule for the `w`-tempered Riemann--Liouville fractional difference of
order `α ∈ (n - 1, n)` (`1 ≤ n`) at `k ∈ discreteRay (a + 1)`. -/
theorem temperedRLNabla_mul {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (w f g : ℝ → ℝ) :
    temperedRLNabla a α w (fun m ↦ f m * g m) k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose α i * temperedNablaDiff i w f k *
          grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ)) := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  exact temperedGrunwaldNabla_mul (notMem_posInts_of_mem_Ioo hα) hk w f g

private lemma sum_range_Ico_swap (n : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), G i j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico j n, G i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n)]
    symm
    rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hsplit :
        (∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico j (n + 1), G i j) =
          (∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico j n, G i j) +
            ∑ j ∈ Finset.range n, G n j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp hj)
      rw [Finset.sum_Ico_succ_top hjn]
    rw [hsplit, add_assoc]

/-- Discrete Leibniz product rule for the `w`-tempered Caputo fractional difference of order
`α ∈ (n - 1, n)` (`1 ≤ n`) at `k ∈ discreteRay (a + 1)` with `w a ≠ 0`, subtracting the double-sum
initial-value correction at `a`. -/
theorem temperedCaputoNabla_mul {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ} (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (f g : ℝ → ℝ) :
    temperedCaputoNabla a α w (fun m ↦ f m * g m) k =
      (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose α i * temperedNablaDiff i w f k *
          grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ))) -
        ∑ j ∈ Finset.range n,
          ∑ i ∈ Finset.Ico j n,
            (i.choose j : ℝ) *
              (Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1)) *
              (w a / w k) *
              (temperedNablaDiff j w f a * (backwardDiff (1 : ℝ))^[i - j] g (a - (j : ℝ))) := by
  have hrel := temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk (fun m ↦ f m * g m)
  have hcap :
      temperedCaputoNabla a α w (fun m ↦ f m * g m) k =
        temperedRLNabla a α w (fun m ↦ f m * g m) k -
          ∑ i ∈ Finset.range n,
            Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w a / w k) * temperedNablaDiff i w (fun m ↦ f m * g m) a := by
    linarith [hrel]
  rw [hcap, temperedRLNabla_mul hn hα hk w f g]
  congr 1
  rw [← sum_range_Ico_swap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [temperedNablaDiff_mul i w f g a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Combined discrete Leibniz product rules for integer-order, Grünwald--Letnikov,
Riemann--Liouville, and Caputo `w`-tempered nabla operators of order `α ∈ (n - 1, n)`
(`1 ≤ n`). -/
theorem tempered_leibniz_rules {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ} (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (f g : ℝ → ℝ) :
    temperedNablaDiff n w (fun m ↦ f m * g m) k =
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * temperedNablaDiff i w f k *
            (backwardDiff (1 : ℝ))^[n - i] g (k - (i : ℝ))) ∧
      temperedGrunwaldNabla a α w (fun m ↦ f m * g m) k =
        (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          Ring.choose α i * temperedNablaDiff i w f k *
            grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ))) ∧
      temperedRLNabla a α w (fun m ↦ f m * g m) k =
        (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          Ring.choose α i * temperedNablaDiff i w f k *
            grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ))) ∧
      temperedCaputoNabla a α w (fun m ↦ f m * g m) k =
        (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          Ring.choose α i * temperedNablaDiff i w f k *
            grunwaldNabla a (α - (i : ℝ)) g (k - (i : ℝ))) -
          ∑ j ∈ Finset.range n,
            ∑ i ∈ Finset.Ico j n,
              (i.choose j : ℝ) *
                (Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1)) *
                (w a / w k) *
                (temperedNablaDiff j w f a *
                  (backwardDiff (1 : ℝ))^[i - j] g (a - (j : ℝ))) :=
  ⟨temperedNablaDiff_mul n w f g k,
    temperedGrunwaldNabla_mul (notMem_posInts_of_mem_Ioo hα) hk w f g,
    temperedRLNabla_mul hn hα hk w f g,
    temperedCaputoNabla_mul hn hα hwa hk f g⟩

/-! ### Asymptotic equivalence of Riemann--Liouville and Caputo differences and sharpness -/

private lemma gamma_div_gamma_eq_prod {δ : ℝ} (hδ1 : δ ≤ 1) {p : ℕ} (hp : 1 ≤ p) :
    Real.Gamma ((p : ℝ) + 1 - δ) / Real.Gamma ((p : ℝ) + 1) =
      Real.Gamma (2 - δ) * ∏ j ∈ Finset.Ico 1 p, (1 - δ / ((j : ℝ) + 1)) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Nat.cast_one]
    have hg2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    have harg : (1 : ℝ) + 1 - δ = 2 - δ := by ring
    rw [harg, hg2, div_one, Finset.Ico_self, Finset.prod_empty, mul_one]
  | succ p hp ih =>
    have hpos1 : (0 : ℝ) < (p : ℝ) + 1 - δ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hpos2 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have harg1 : ((p + 1 : ℕ) : ℝ) + 1 - δ = ((p : ℝ) + 1 - δ) + 1 := by push_cast; ring
    have harg2 : ((p + 1 : ℕ) : ℝ) + 1 = ((p : ℝ) + 1) + 1 := by push_cast; ring
    rw [harg1, harg2, Real.Gamma_add_one hpos1.ne', Real.Gamma_add_one hpos2.ne',
      Finset.prod_Ico_succ_top hp]
    calc
      ((p : ℝ) + 1 - δ) * Real.Gamma ((p : ℝ) + 1 - δ) /
          (((p : ℝ) + 1) * Real.Gamma ((p : ℝ) + 1)) =
          (Real.Gamma ((p : ℝ) + 1 - δ) / Real.Gamma ((p : ℝ) + 1)) *
            (((p : ℝ) + 1 - δ) / ((p : ℝ) + 1)) := by
              field_simp [hpos2.ne']
      _ = Real.Gamma (2 - δ) * (∏ j ∈ Finset.Ico 1 p, (1 - δ / ((j : ℝ) + 1))) *
            (1 - δ / ((p : ℝ) + 1)) := by
              rw [ih]
              congr 1
              field_simp [hpos2.ne']
      _ = Real.Gamma (2 - δ) *
            ((∏ j ∈ Finset.Ico 1 p, (1 - δ / ((j : ℝ) + 1))) *
              (1 - δ / ((p : ℝ) + 1))) := by ring

private lemma log_div_two_le_harmonic_Ico {p : ℕ} (hp : 1 ≤ p) :
    Real.log (((p : ℝ) + 1) / 2) ≤ ∑ j ∈ Finset.Ico 1 p, (1 / ((j : ℝ) + 1)) := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp
  | succ p hp ih =>
    rw [Finset.sum_Ico_succ_top hp]
    have hpos1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((p : ℝ) + 2) / ((p : ℝ) + 1) := by positivity
    have hstep := Real.log_le_sub_one_of_pos hpos2
    have hsub : ((p : ℝ) + 2) / ((p : ℝ) + 1) - 1 = 1 / ((p : ℝ) + 1) := by
      field_simp [hpos1.ne']
      ring
    rw [hsub] at hstep
    have hmul :
        (((p + 1 : ℕ) : ℝ) + 1) / 2 =
          (((p : ℝ) + 1) / 2) * (((p : ℝ) + 2) / ((p : ℝ) + 1)) := by
      push_cast
      field_simp [hpos1.ne']
      ring
    have hlog :
        Real.log ((((p + 1 : ℕ) : ℝ) + 1) / 2) =
          Real.log (((p : ℝ) + 1) / 2) + Real.log (((p : ℝ) + 2) / ((p : ℝ) + 1)) := by
      rw [hmul, Real.log_mul (by positivity) hpos2.ne']
    linarith [ih, hstep, hlog]

private lemma finset_prod_le_prod (s : Finset ℕ) {f g : ℕ → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    (∏ j ∈ s, f j) ≤ ∏ j ∈ s, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact mul_le_mul hag
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      hs0 (ha0.trans hag)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert has] using ha.add hs

/-- For every negative exponent `q < 0`, the discrete rising factorial power
`((m : ℝ) + 1)^{\overline{q}}` converges to `0` as `m → ∞`. -/
theorem tendsto_risingPow_neg_atTop {q : ℝ} (hq : q < 0) :
    Filter.Tendsto (fun m : ℕ ↦ Real.risingPow ((m : ℝ) + 1) q) Filter.atTop (nhds 0) := by
  have hnq : 0 < -q := by linarith
  let N := Nat.ceil (-q)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hnq).ne'
  let r := N - 1
  let δ := -q - (r : ℝ)
  have hr_cast : (r : ℝ) = (N : ℝ) - 1 := by
    dsimp [r]
    rw [Nat.cast_sub hN1, Nat.cast_one]
  have hN_lt : (N : ℝ) - 1 < -q := by
    by_cases hN_gt : 1 < N
    · have hsub : ((N - 1 : ℕ) : ℝ) < -q :=
        (Nat.lt_ceil).mp (by omega)
      rwa [Nat.cast_sub hN1, Nat.cast_one] at hsub
    · have hNeq : N = 1 := by omega
      rw [hNeq, Nat.cast_one, sub_self]
      exact hnq
  have hN_ge : -q ≤ (N : ℝ) := Nat.le_ceil (-q)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hr_cast, hN_lt]
  have hδ_le : δ ≤ 1 := by dsimp [δ]; linarith [hr_cast, hN_ge]
  have hq_eq : q = -(r : ℝ) - δ := by dsimp [δ]; ring
  have hupper_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.Gamma (2 - δ) * ((((m - r : ℕ) : ℝ) + 1) / 2) ^ (-δ))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ m - r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h r)
        fun b ↦ ⟨b + r, by omega⟩
    have h2 : Filter.Tendsto (fun p : ℕ ↦ (((p : ℝ) + 1) / 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by positivity)
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have h3 : Filter.Tendsto (fun p : ℕ ↦ (((p : ℝ) + 1) / 2) ^ (-δ)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp h2
    simpa [mul_zero] using (h3.comp h1).const_mul (Real.Gamma (2 - δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (r + 1)] with m hm
    rw [Real.risingPow_def, hq_eq]
    have hnum_pos : 0 < (m : ℝ) + 1 + (-(r : ℝ) - δ) := by
      have hm' : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact div_nonneg (Real.Gamma_pos_of_pos hnum_pos).le
      (Real.Gamma_pos_of_pos (by positivity)).le
  · filter_upwards [Filter.eventually_ge_atTop (r + 1)] with m hm
    let p := m - r
    have hp1 : 1 ≤ p := by dsimp [p]; omega
    have hpm : p ≤ m := Nat.sub_le m r
    have harg : (m : ℝ) + 1 + q = (p : ℝ) + 1 - δ := by
      dsimp [p]
      rw [hq_eq, Nat.cast_sub (by omega : r ≤ m)]
      ring
    rw [Real.risingPow_def, harg]
    have hnum_pos : 0 < Real.Gamma ((p : ℝ) + 1 - δ) := by
      have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      exact Real.Gamma_pos_of_pos (by linarith)
    have hden_le : Real.Gamma ((p : ℝ) + 1) ≤ Real.Gamma ((m : ℝ) + 1) := by
      rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      exact_mod_cast Nat.factorial_le hpm
    have hdiv_le :
        Real.Gamma ((p : ℝ) + 1 - δ) / Real.Gamma ((m : ℝ) + 1) ≤
          Real.Gamma ((p : ℝ) + 1 - δ) / Real.Gamma ((p : ℝ) + 1) :=
      div_le_div_of_nonneg_left hnum_pos.le (Real.Gamma_pos_of_pos (by positivity)) hden_le
    rw [gamma_div_gamma_eq_prod hδ_le hp1] at hdiv_le
    have hprod_le :
        (∏ j ∈ Finset.Ico 1 p, (1 - δ / ((j : ℝ) + 1))) ≤
          (((p : ℝ) + 1) / 2) ^ (-δ) := by
      have hterm_le :
          (∏ j ∈ Finset.Ico 1 p, (1 - δ / ((j : ℝ) + 1))) ≤
            ∏ j ∈ Finset.Ico 1 p, Real.exp (-(δ / ((j : ℝ) + 1))) := by
        refine finset_prod_le_prod (Finset.Ico 1 p) (fun j hj ↦ ?_)
          (fun j _ ↦ Real.one_sub_le_exp_neg _)
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have hdiv1 : δ / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      rw [← Real.exp_sum] at hterm_le
      have hsum_eq :
          (∑ j ∈ Finset.Ico 1 p, -(δ / ((j : ℝ) + 1))) =
            -δ * ∑ j ∈ Finset.Ico 1 p, (1 / ((j : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq] at hterm_le
      have hexp_le :
          Real.exp (-δ * ∑ j ∈ Finset.Ico 1 p, (1 / ((j : ℝ) + 1))) ≤
            Real.exp (Real.log (((p : ℝ) + 1) / 2) * (-δ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog := log_div_two_le_harmonic_Ico hp1
        nlinarith [hδ_pos, hlog]
      rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((p : ℝ) + 1) / 2)] at hexp_le
      exact hterm_le.trans hexp_le
    have hg2 : 0 < Real.Gamma (2 - δ) := Real.Gamma_pos_of_pos (by linarith)
    exact hdiv_le.trans (mul_le_mul_of_nonneg_left hprod_le hg2.le)

/-- Asymptotic equivalence of `w`-tempered Riemann--Liouville and Caputo fractional differences of
order `α ∈ (n - 1, n)` (`1 ≤ n`) along `k = a + 1 + m` as `m → ∞` whenever `w a ≠ 0` and
`|(w (a + 1 + m))⁻¹|` is uniformly bounded. -/
theorem tendsto_temperedRL_sub_Caputo_atTop {a α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ} (hwa : w a ≠ 0)
    (hbdd : ∃ B : ℝ, ∀ m : ℕ, |(w (a + 1 + (m : ℝ)))⁻¹| ≤ B) (x : ℝ → ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        temperedRLNabla a α w x (a + 1 + (m : ℝ)) -
          temperedCaputoNabla a α w x (a + 1 + (m : ℝ)))
      Filter.atTop (nhds 0) := by
  rcases hbdd with ⟨B, hB⟩
  have hfn :
      (fun m : ℕ ↦
        temperedRLNabla a α w x (a + 1 + (m : ℝ)) -
          temperedCaputoNabla a α w x (a + 1 + (m : ℝ))) =
        fun m : ℕ ↦
          ∑ i ∈ Finset.range n,
            Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w a / w (a + 1 + (m : ℝ))) * temperedNablaDiff i w x a := by
    ext m
    have hk_mem : a + 1 + (m : ℝ) ∈ discreteRay (a + 1) := ⟨m, rfl⟩
    have hrel := temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk_mem x
    have hsub : a + 1 + (m : ℝ) - a = (m : ℝ) + 1 := by ring
    rw [hsub] at hrel
    linarith [hrel]
  rw [hfn]
  refine tendsto_finset_sum_zero (Finset.range n) fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hq : (i : ℝ) - α < 0 := by
    have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : i + 1 ≤ n := hi_lt
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    linarith [hα.1]
  let C := |w a * temperedNablaDiff i w x a / Real.Gamma ((i : ℝ) - α + 1)| * max B 0
  have hnorm_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ C * |Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α)|)
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_risingPow_neg_atTop hq).abs).const_mul C
  refine squeeze_zero_norm (fun m ↦ ?_) hnorm_tendsto
  rw [Real.norm_eq_abs]
  have hB0 : |(w (a + 1 + (m : ℝ)))⁻¹| ≤ max B 0 := (hB m).trans (le_max_left B 0)
  have hrew :
      Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w (a + 1 + (m : ℝ))) * temperedNablaDiff i w x a =
        (w a * temperedNablaDiff i w x a / Real.Gamma ((i : ℝ) - α + 1)) *
          (w (a + 1 + (m : ℝ)))⁻¹ * Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) := by
    rw [div_eq_mul_inv (w a)]
    ring
  rw [hrew, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB0 (abs_nonneg _)) (abs_nonneg _)

/-- Asymptotic equivalence of `w`-tempered Riemann--Liouville and Caputo fractional differences of
order `α ∈ (n - 1, n)` (`1 ≤ n`) at fixed `k` as the basepoint `a = k - 1 - m` tends to `-∞`,
provided `w (k - 1 - m) ≠ 0` and the weighted backward differences of order `< n` at `k - 1 - m`
are uniformly bounded. -/
theorem tendsto_temperedRL_sub_Caputo_base_atBot {k α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w x : ℝ → ℝ}
    (hw : ∀ m : ℕ, w (k - 1 - (m : ℝ)) ≠ 0)
    (hbdd :
      ∀ i < n, ∃ B : ℝ, ∀ m : ℕ,
        |(backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ))| ≤ B) :
    Filter.Tendsto
      (fun m : ℕ ↦
        temperedRLNabla (k - 1 - (m : ℝ)) α w x k -
          temperedCaputoNabla (k - 1 - (m : ℝ)) α w x k)
      Filter.atTop (nhds 0) := by
  have hfn :
      (fun m : ℕ ↦
        temperedRLNabla (k - 1 - (m : ℝ)) α w x k -
          temperedCaputoNabla (k - 1 - (m : ℝ)) α w x k) =
        fun m : ℕ ↦
          ∑ i ∈ Finset.range n,
            Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w k)⁻¹ * (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) := by
    ext m
    have hk_mem : k ∈ discreteRay (k - 1 - (m : ℝ) + 1) := ⟨m, by ring⟩
    have hrel := temperedRLNabla_eq_temperedCaputoNabla_add hn hα (hw m) hk_mem x
    have hsub : k - (k - 1 - (m : ℝ)) = (m : ℝ) + 1 := by ring
    rw [hsub] at hrel
    have hsum_eq :
        (∑ i ∈ Finset.range n,
          Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
            (w (k - 1 - (m : ℝ)) / w k) * temperedNablaDiff i w x (k - 1 - (m : ℝ))) =
          ∑ i ∈ Finset.range n,
            Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w k)⁻¹ * (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [temperedNablaDiff_def, div_eq_mul_inv (w (k - 1 - (m : ℝ)))]
      have hwm : w (k - 1 - (m : ℝ)) * (w (k - 1 - (m : ℝ)))⁻¹ = 1 := mul_inv_cancel₀ (hw m)
      calc
        Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
            (w (k - 1 - (m : ℝ)) * (w k)⁻¹) *
            ((w (k - 1 - (m : ℝ)))⁻¹ *
              (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ))) =
            Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w (k - 1 - (m : ℝ)) * (w (k - 1 - (m : ℝ)))⁻¹) * (w k)⁻¹ *
              (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) := by ring
        _ = Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
              (w k)⁻¹ *
              (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) := by
              rw [hwm]; ring
    linarith [hrel, hsum_eq]
  rw [hfn]
  refine tendsto_finset_sum_zero (Finset.range n) fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  rcases hbdd i hi_lt with ⟨B, hB⟩
  have hq : (i : ℝ) - α < 0 := by
    have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : i + 1 ≤ n := hi_lt
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    linarith [hα.1]
  let C := |(w k)⁻¹ / Real.Gamma ((i : ℝ) - α + 1)| * max B 0
  have hnorm_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ C * |Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α)|)
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_risingPow_neg_atTop hq).abs).const_mul C
  refine squeeze_zero_norm (fun m ↦ ?_) hnorm_tendsto
  rw [Real.norm_eq_abs]
  have hB0 :
      |(backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ))| ≤ max B 0 :=
    (hB m).trans (le_max_left B 0)
  have hrew :
      Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w k)⁻¹ * (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) =
        ((w k)⁻¹ / Real.Gamma ((i : ℝ) - α + 1)) *
          (backwardDiff (1 : ℝ))^[i] (fun t ↦ w t * x t) (k - 1 - (m : ℝ)) *
          Real.risingPow ((m : ℝ) + 1) ((i : ℝ) - α) := by
    ring
  rw [hrew, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB0 (abs_nonneg _)) (abs_nonneg _)

/-- Asymptotic equivalence as `m → ∞` for the exponentially tempered Riemann--Liouville and Caputo
fractional differences `expRLNabla a α lam` and `expCaputoNabla a α lam` whenever `1 ≤ |1 - lam|`.
-/
theorem tendsto_expRL_sub_Caputo_atTop {a α lam : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hlam : 1 ≤ |1 - lam|) (x : ℝ → ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        expRLNabla a α lam x (a + 1 + (m : ℝ)) -
          expCaputoNabla a α lam x (a + 1 + (m : ℝ)))
      Filter.atTop (nhds 0) := by
  simp only [expRLNabla_def, expCaputoNabla_def]
  refine tendsto_temperedRL_sub_Caputo_atTop hn hα ?_ ⟨1, fun m ↦ ?_⟩ x
  · rw [expWeight_self]
    exact one_ne_zero
  · have harg : a + 1 + (m : ℝ) = a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast : ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℤ) : ℝ) := by simp
    rw [harg, hcast, expWeight_add_intCast, zpow_natCast, abs_inv, abs_pow]
    have hpow : (1 : ℝ) ≤ |1 - lam| ^ (m + 1) := one_le_pow₀ hlam
    exact inv_le_one_of_one_le₀ hpow

private lemma risingPow_neg_half_mul_two_pow_ge_two (m : ℕ) :
    2 ≤ Real.risingPow ((m : ℝ) + 1) (-1 / 2) / Real.Gamma (1 / 2) * (2 : ℝ) ^ (m + 1) := by
  have hg_half : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hmain :
      ∀ s : ℕ,
        (1 / 2 : ℝ) ^ s ≤
          Real.Gamma ((s : ℝ) + 1 / 2) / (Real.Gamma ((s : ℝ) + 1) * Real.Gamma (1 / 2)) := by
    intro s
    induction s with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_add, zero_add, Real.Gamma_one, one_mul,
        div_self hg_half.ne']
    | succ s ih =>
      have hpos1 : (0 : ℝ) < (s : ℝ) + 1 / 2 := by positivity
      have hpos2 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have harg1 : ((s + 1 : ℕ) : ℝ) + 1 / 2 = ((s : ℝ) + 1 / 2) + 1 := by push_cast; ring
      have harg2 : ((s + 1 : ℕ) : ℝ) + 1 = ((s : ℝ) + 1) + 1 := by push_cast; ring
      rw [pow_succ, harg1, harg2, Real.Gamma_add_one hpos1.ne', Real.Gamma_add_one hpos2.ne']
      have hrat : (1 / 2 : ℝ) ≤ ((s : ℝ) + 1 / 2) / ((s : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) hpos2]
        linarith [Nat.cast_nonneg (α := ℝ) s]
      have hrew :
          ((s : ℝ) + 1 / 2) * Real.Gamma ((s : ℝ) + 1 / 2) /
              (((s : ℝ) + 1) * Real.Gamma ((s : ℝ) + 1) * Real.Gamma (1 / 2)) =
            (Real.Gamma ((s : ℝ) + 1 / 2) / (Real.Gamma ((s : ℝ) + 1) * Real.Gamma (1 / 2))) *
              (((s : ℝ) + 1 / 2) / ((s : ℝ) + 1)) := by
        field_simp [hpos2.ne', hg_half.ne']
      rw [hrew]
      exact mul_le_mul ih hrat (by norm_num)
        (div_nonneg (Real.Gamma_pos_of_pos hpos1).le
          (mul_pos (Real.Gamma_pos_of_pos hpos2) hg_half).le)
  have hm := hmain m
  have harg : (m : ℝ) + 1 + (-1 / 2 : ℝ) = (m : ℝ) + 1 / 2 := by ring
  rw [Real.risingPow_def, harg, div_div]
  have hmul := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
  have hcancel : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) = 2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  linarith [hmul, hcancel]

private lemma not_tendsto_nhds_zero_of_ge_two {u : ℕ → ℝ} (hu : ∀ m : ℕ, 2 ≤ u m) :
    ¬ Filter.Tendsto u Filter.atTop (nhds 0) := by
  intro ht
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rcases hev.exists with ⟨m, hm⟩
  linarith [hu m, hm]

/-- For the nonvanishing weight `w(t) = 2^{-t}`, constant sequence `x(t) = 1`, fractional order
`α = 1 / 2 ∈ (0, 1)` (`n = 1`), and basepoint `a = 0`, the discrepancy between the `w`-tempered
Riemann--Liouville and Caputo fractional differences at `k = 1 + m` is at least `2` for every
`m : ℕ` and therefore does not converge to `0` as `m → ∞`, demonstrating sharpness of the
boundedness hypothesis on `|(w k)⁻¹|`. -/
theorem errata_theorem3_12_eq3_81_unbounded_weight_counterexample :
    let w : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t)
    let x : ℝ → ℝ := fun _ ↦ 1
    1 ≤ (1 : ℕ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (∀ t : ℝ, w t ≠ 0) ∧
      ¬ Filter.Tendsto
          (fun m : ℕ ↦
            temperedRLNabla 0 (1 / 2) w x (0 + 1 + (m : ℝ)) -
              temperedCaputoNabla 0 (1 / 2) w x (0 + 1 + (m : ℝ)))
          Filter.atTop (nhds 0) := by
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩,
    fun t ↦ (Real.rpow_pos_of_pos zero_lt_two (-t)).ne', ?_⟩
  refine not_tendsto_nhds_zero_of_ge_two fun m ↦ ?_
  let w : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t)
  let x : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hw0 : w 0 ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (-0)).ne'
  have hk_mem : 0 + 1 + (m : ℝ) ∈ discreteRay (0 + 1) := ⟨m, rfl⟩
  have hrel := temperedRLNabla_eq_temperedCaputoNabla_add (a := 0) (α := 1 / 2)
    (k := 0 + 1 + (m : ℝ)) (n := 1) le_rfl ⟨by norm_num, by norm_num⟩ hw0 hk_mem x
  rw [Finset.sum_range_one] at hrel
  have hdiff :
      temperedRLNabla 0 (1 / 2) w x (0 + 1 + (m : ℝ)) -
          temperedCaputoNabla 0 (1 / 2) w x (0 + 1 + (m : ℝ)) =
        Real.risingPow ((m : ℝ) + 1) (-1 / 2) / Real.Gamma (1 / 2) * (2 : ℝ) ^ (m + 1) := by
    have h0 : w 0 = 1 := by simp [w]
    have hm_w : w (0 + 1 + (m : ℝ)) = ((2 : ℝ) ^ (m + 1))⁻¹ := by
      dsimp [w]
      have harg : -(0 + 1 + (m : ℝ)) = -(((m + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [harg, Real.rpow_neg zero_lt_two.le, Real.rpow_natCast]
    have ht0 : temperedNablaDiff 0 w x 0 = 1 := temperedNablaDiff_zero hw0 x
    have harg1 : 0 + 1 + (m : ℝ) - 0 = (m : ℝ) + 1 := by ring
    have harg2 : ((0 : ℕ) : ℝ) - (1 / 2 : ℝ) = -1 / 2 := by norm_num
    have harg3 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [harg1, harg2, harg3, h0, hm_w, ht0, div_inv_eq_mul, mul_one] at hrel
    linarith [hrel]
  rw [hdiff]
  exact risingPow_neg_half_mul_two_pow_ge_two m

/-- For the nonvanishing weight `w(t) = 2^{-t}`, constant sequence `x(t) = 1`, fractional order
`α = 1 / 2 ∈ (0, 1)` (`n = 1`), and fixed evaluation instant `k = 0`, the discrepancy between the
`w`-tempered Riemann--Liouville and Caputo fractional differences with basepoint `a = -1 - m` is
at least `2` for every `m : ℕ` and therefore does not converge to `0` as `m → ∞`, demonstrating
sharpness of the boundedness hypothesis on the initial weighted differences. -/
theorem errata_theorem3_12_eq3_82_unbounded_weight_counterexample :
    let w : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t)
    let x : ℝ → ℝ := fun _ ↦ 1
    1 ≤ (1 : ℕ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (∀ t : ℝ, w t ≠ 0) ∧
      ¬ Filter.Tendsto
          (fun m : ℕ ↦
            temperedRLNabla (0 - 1 - (m : ℝ)) (1 / 2) w x 0 -
              temperedCaputoNabla (0 - 1 - (m : ℝ)) (1 / 2) w x 0)
          Filter.atTop (nhds 0) := by
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩,
    fun t ↦ (Real.rpow_pos_of_pos zero_lt_two (-t)).ne', ?_⟩
  refine not_tendsto_nhds_zero_of_ge_two fun m ↦ ?_
  let w : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t)
  let x : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  let am : ℝ := 0 - 1 - (m : ℝ)
  have hwam : w am ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (-am)).ne'
  have hk_mem : (0 : ℝ) ∈ discreteRay (am + 1) := ⟨m, by dsimp [am]; ring⟩
  have hrel := temperedRLNabla_eq_temperedCaputoNabla_add (a := am) (α := 1 / 2) (k := 0) (n := 1)
    le_rfl ⟨by norm_num, by norm_num⟩ hwam hk_mem x
  rw [Finset.sum_range_one] at hrel
  have hdiff :
      temperedRLNabla am (1 / 2) w x 0 - temperedCaputoNabla am (1 / 2) w x 0 =
        Real.risingPow ((m : ℝ) + 1) (-1 / 2) / Real.Gamma (1 / 2) * (2 : ℝ) ^ (m + 1) := by
    have h0 : w 0 = 1 := by simp [w]
    have hm_w : w am = (2 : ℝ) ^ (m + 1) := by
      dsimp [w, am]
      have harg : -(0 - 1 - (m : ℝ)) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg, Real.rpow_natCast]
    have htam : temperedNablaDiff 0 w x am = 1 := temperedNablaDiff_zero hwam x
    have harg1 : 0 - am = (m : ℝ) + 1 := by dsimp [am]; ring
    have harg2 : ((0 : ℕ) : ℝ) - (1 / 2 : ℝ) = -1 / 2 := by norm_num
    have harg3 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [harg1, harg2, harg3, h0, hm_w, htam, div_one, mul_one] at hrel
    linarith [hrel]
  exact hdiff ▸ risingPow_neg_half_mul_two_pow_ge_two m

/-! ### Analytical kernel-sign laws and benchmark tempering weights -/

/-- At lag `i = 0`, the Grünwald--Letnikov rising-factorial kernel
`((0 : ℝ) + 1)^{\overline{-α - 1}} / Γ(-α)` evaluates to `1` whenever `Γ(-α) ≠ 0` (in particular
for every `α ∈ (0, 1)`). -/
theorem risingPow_kernel_zero_eq_one {α : ℝ} (hα : Real.Gamma (-α) ≠ 0) :
    Real.risingPow ((0 : ℝ) + 1) (-α - 1) / Real.Gamma (-α) = 1 := by
  have harg : (0 : ℝ) + 1 + (-α - 1) = -α := by ring
  rw [Real.risingPow_def, harg, zero_add, Real.Gamma_one, div_one, div_self hα]

/-- For fractional order `α ∈ (0, 1)` and every positive integer lag `1 ≤ i`, the
Grünwald--Letnikov rising-factorial kernel `((i : ℝ) + 1)^{\overline{-α - 1}} / Γ(-α)` is strictly
negative. -/
theorem risingPow_kernel_neg_of_mem_Ioo_zero_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {i : ℕ}
    (hi : 1 ≤ i) :
    Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) < 0 := by
  have hnα_ne : -α ≠ 0 := by linarith [hα.1]
  have hg1_pos : 0 < Real.Gamma (-α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  have hg_step : Real.Gamma (-α + 1) = -α * Real.Gamma (-α) := Real.Gamma_add_one hnα_ne
  have hg_neg : Real.Gamma (-α) < 0 := by nlinarith [hα.1, hg1_pos, hg_step]
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hnum_pos : 0 < Real.risingPow ((i : ℝ) + 1) (-α - 1) := by
    rw [Real.risingPow_def]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith [hα.2, hi_real]))
      (Real.Gamma_pos_of_pos (by positivity))
  exact div_neg_of_pos_of_neg hnum_pos hg_neg

/-- For fractional order `α ∈ (-1, 0)` and every nonnegative integer lag `i : ℕ`, the
Grünwald--Letnikov rising-factorial kernel `((i : ℝ) + 1)^{\overline{-α - 1}} / Γ(-α)` is strictly
positive. -/
theorem risingPow_kernel_pos_of_mem_Ioo_neg_one_zero {α : ℝ} (hα : α ∈ Set.Ioo (-1) 0) (i : ℕ) :
    0 < Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) := by
  have hg_pos : 0 < Real.Gamma (-α) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hnum_pos : 0 < Real.risingPow ((i : ℝ) + 1) (-α - 1) := by
    rw [Real.risingPow_def]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith [hα.2, hi_nonneg]))
      (Real.Gamma_pos_of_pos (by positivity))
  exact div_pos hnum_pos hg_pos

/-- For the geometric tempering weight `w(k) = (1 / 2)^{k - a}` and `Γ(-α) ≠ 0`, the `w`-tempered
Grünwald--Letnikov operator at `k ∈ discreteRay (a + 1)` expands as the weighted rising-factorial
sum `\sum_{i = 0}^{⌊k - (a + 1)⌋₊} ((i + 1)^{\overline{-α - 1}} / Γ(-α)) * 2^i * x(k - i)`. -/
theorem temperedGrunwaldNabla_half_pow_eq_sum {a α k : ℝ} (hα : Real.Gamma (-α) ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a α (fun m ↦ (1 / 2 : ℝ) ^ (m - a)) x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) *
          (2 : ℝ) ^ i * x (k - (i : ℝ)) := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨M, rfl⟩
  have hfl : Nat.floor (a + 1 + (M : ℝ) - (a + 1)) = M := by
    have hsub : a + 1 + (M : ℝ) - (a + 1) = (M : ℝ) := by ring
    rw [hsub, Nat.floor_natCast]
  rw [temperedGrunwaldNabla_def, grunwaldNabla_add_one_add_natCast, hfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_one_pow_mul_choose_eq_multichoose, ← Real.risingPow_natCast_sub_one_div_Gamma hα i]
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hw_inv : (((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - a)))⁻¹ = (2 : ℝ) ^ (M + 1) := by
    have hexp : a + 1 + (M : ℝ) - a = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, one_div, inv_pow, inv_inv]
  have hw_sub :
      ((2 : ℝ) ^ (M + 1)) * ((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - (i : ℝ) - a)) = (2 : ℝ) ^ i := by
    have hexp1 : ((2 : ℝ) ^ (M + 1)) = (1 / 2 : ℝ) ^ (-(M + 1 : ℝ)) := by
      have hcast : (-(M + 1 : ℝ)) = -(((M + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hcast, Real.rpow_neg hhalf_pos.le, Real.rpow_natCast, one_div, inv_pow, inv_inv]
    rw [hexp1, ← Real.rpow_add hhalf_pos]
    have hexp2 : -(M + 1 : ℝ) + (a + 1 + (M : ℝ) - (i : ℝ) - a) = -((i : ℝ)) := by ring
    rw [hexp2, Real.rpow_neg hhalf_pos.le, Real.rpow_natCast, one_div, inv_pow, inv_inv]
  calc
    (((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - a)))⁻¹ *
        (Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) *
          ((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - (i : ℝ) - a) *
            x (a + 1 + (M : ℝ) - (i : ℝ)))) =
        Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) *
          ((((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - a)))⁻¹ *
            ((1 / 2 : ℝ) ^ (a + 1 + (M : ℝ) - (i : ℝ) - a))) *
          x (a + 1 + (M : ℝ) - (i : ℝ)) := by ring
    _ = Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α) *
          (2 : ℝ) ^ i * x (a + 1 + (M : ℝ) - (i : ℝ)) := by rw [hw_inv, hw_sub]

/-- Analytical properties of the first benchmark tempering weight `w₁(k) = (√2)^{k - a}`:
strict positivity on `ℝ`, nonvanishing across `discreteGrid a`, strict monotonicity on `ℝ`, and
uniform bound `|(w₁(a + 1 + m))⁻¹| ≤ 1` for `m : ℕ`. -/
theorem benchmarkWeight_sqrt_two_properties (a : ℝ) :
    let w : ℝ → ℝ := fun k ↦ (Real.sqrt 2) ^ (k - a)
    (∀ k : ℝ, 0 < w k) ∧
      (∀ k ∈ discreteGrid a, w k ≠ 0) ∧
      StrictMono w ∧
      (∀ m : ℕ, |(w (a + 1 + (m : ℝ)))⁻¹| ≤ 1) := by
  let w : ℝ → ℝ := fun k ↦ (Real.sqrt 2) ^ (k - a)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hw_pos : ∀ k : ℝ, 0 < w k := fun k ↦ Real.rpow_pos_of_pos hs2_pos (k - a)
  refine ⟨hw_pos, fun k _ ↦ (hw_pos k).ne',
    fun k₁ k₂ hlt ↦ Real.rpow_lt_rpow_of_exponent_lt hs2_gt1 (sub_lt_sub_right hlt a), fun m ↦ ?_⟩
  rw [abs_of_pos (inv_pos.mpr (hw_pos _))]
  refine inv_le_one_of_one_le₀ ?_
  have hexp : (0 : ℝ) ≤ a + 1 + (m : ℝ) - a := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  exact Real.one_le_rpow hs2_gt1.le hexp

/-- Analytical properties of the second benchmark tempering weight `w₂(k) = -π^{k - a}`:
strict negativity on `ℝ`, nonvanishing across `discreteGrid a`, strict antitonicity on `ℝ`, and
uniform bound `|(w₂(a + 1 + m))⁻¹| ≤ 1` for `m : ℕ`. -/
theorem benchmarkWeight_neg_pi_properties (a : ℝ) :
    let w : ℝ → ℝ := fun k ↦ -(Real.pi ^ (k - a))
    (∀ k : ℝ, w k < 0) ∧
      (∀ k ∈ discreteGrid a, w k ≠ 0) ∧
      StrictAnti w ∧
      (∀ m : ℕ, |(w (a + 1 + (m : ℝ)))⁻¹| ≤ 1) := by
  let w : ℝ → ℝ := fun k ↦ -(Real.pi ^ (k - a))
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hw_neg : ∀ k : ℝ, w k < 0 := fun k ↦
    neg_lt_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos (k - a))
  refine ⟨hw_neg, fun k _ ↦ (hw_neg k).ne,
    fun k₁ k₂ hlt ↦
      neg_lt_neg (Real.rpow_lt_rpow_of_exponent_lt hpi (sub_lt_sub_right hlt a)),
    fun m ↦ ?_⟩
  rw [abs_inv, abs_neg, abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _)]
  refine inv_le_one_of_one_le₀ ?_
  have hexp : (0 : ℝ) ≤ a + 1 + (m : ℝ) - a := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  exact Real.one_le_rpow hpi.le hexp

/-- Analytical properties of the third benchmark tempering weight `w₃ = expWeight a 2`, which
realizes `(-1)^{k - a}` across `discreteGrid a`: integer-shift evaluation `(-1)^m`, nonvanishing
on `discreteGrid a`, and sign alternation between even and odd grid steps. -/
theorem benchmarkWeight_alternating_properties (a : ℝ) :
    let w : ℝ → ℝ := expWeight a 2
    (∀ m : ℤ, w (a + (m : ℝ)) = (-1 : ℝ) ^ m) ∧
      (∀ k ∈ discreteGrid a, w k ≠ 0) ∧
      (∀ q : ℤ, 0 < w (a + ((2 * q : ℤ) : ℝ)) ∧ w (a + ((2 * q + 1 : ℤ) : ℝ)) < 0) := by
  have heval : ∀ m : ℤ, expWeight a 2 (a + (m : ℝ)) = (-1 : ℝ) ^ m := by
    intro m
    rw [expWeight_add_intCast]
    norm_num
  refine ⟨heval, fun k hk ↦ expWeight_ne_zero_of_mem_discreteGrid (by norm_num) hk, fun q ↦ ?_⟩
  rw [heval (2 * q), heval (2 * q + 1), zpow_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    zpow_mul]
  norm_num

private lemma abs_sin_cos_int_half_pi_add_quarter_pi :
    (∀ n : ℕ,
      |Real.sin ((n : ℝ) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2 ∧
        |Real.cos ((n : ℝ) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2) ∧
    (∀ n : ℕ,
      |Real.sin ((-((n + 1 : ℕ) : ℝ)) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2 ∧
        |Real.cos ((-((n + 1 : ℕ) : ℝ)) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2) := by
  have hs2_nonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hbase :
      |Real.sin (Real.pi / 4)| = Real.sqrt 2 / 2 ∧
        |Real.cos (Real.pi / 4)| = Real.sqrt 2 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, abs_of_nonneg hs2_nonneg]
    exact ⟨rfl, rfl⟩
  have hpos : ∀ n : ℕ,
      |Real.sin ((n : ℝ) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2 ∧
        |Real.cos ((n : ℝ) * (Real.pi / 2) + Real.pi / 4)| = Real.sqrt 2 / 2 := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      let θ : ℝ := (n : ℝ) * (Real.pi / 2) + Real.pi / 4
      have harg : ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 4 = θ + Real.pi / 2 := by
        dsimp [θ]; push_cast; ring
      have hs : Real.sin (θ + Real.pi / 2) = Real.cos θ := by
        rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      have hc : Real.cos (θ + Real.pi / 2) = -Real.sin θ := by
        rw [Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [harg, hs, hc, abs_neg]
      exact ⟨ih.2, ih.1⟩
  refine ⟨hpos, fun n ↦ ?_⟩
  induction n with
  | zero =>
    have harg : (-((0 + 1 : ℕ) : ℝ)) * (Real.pi / 2) + Real.pi / 4 =
        Real.pi / 4 - Real.pi / 2 := by push_cast; ring
    have hs : Real.sin (Real.pi / 4 - Real.pi / 2) = -Real.cos (Real.pi / 4) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hc : Real.cos (Real.pi / 4 - Real.pi / 2) = Real.sin (Real.pi / 4) := by
      rw [Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [harg, hs, hc, abs_neg]
    exact ⟨hbase.2, hbase.1⟩
  | succ n ih =>
    let θ : ℝ := (-((n + 1 : ℕ) : ℝ)) * (Real.pi / 2) + Real.pi / 4
    have harg : (-((n + 1 + 1 : ℕ) : ℝ)) * (Real.pi / 2) + Real.pi / 4 = θ - Real.pi / 2 := by
      dsimp [θ]; push_cast; ring
    have hs : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hc : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
      rw [Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [harg, hs, hc, abs_neg]
    exact ⟨ih.2, ih.1⟩

private lemma sin_cos_four_mul_int (q : ℤ) :
    Real.sin ((q : ℝ) * (2 * Real.pi)) = 0 ∧ Real.cos ((q : ℝ) * (2 * Real.pi)) = 1 := by
  have hnat : ∀ n : ℕ,
      Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 ∧ Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
      exact ih
  cases q with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) * (2 * Real.pi) =
        -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by push_cast; ring
    rw [hcast, Real.sin_neg, Real.cos_neg, (hnat (n + 1)).1, (hnat (n + 1)).2, neg_zero]
    exact ⟨rfl, rfl⟩

/-- Analytical properties of the fourth benchmark tempering weight
`w₄(k) = sin(k π / 2 - a π / 2 + π / 4)`: constant modulus `√2 / 2` (hence nonvanishing) across
`discreteGrid a`, four-step `(+ , + , - , -)` sign pattern along `discreteGrid a`, exact agreement
of `temperedRLNabla` and `temperedGrunwaldNabla`, and asymptotic vanishing of the
`Riemann--Liouville` minus `Caputo` discrepancy as `k → +∞`. -/
theorem benchmarkWeight_sin_quarter_properties (a : ℝ) {α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (x : ℝ → ℝ) :
    let w : ℝ → ℝ := fun k ↦ Real.sin (k * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4)
    (∀ k ∈ discreteGrid a, |w k| = Real.sqrt 2 / 2) ∧
      (∀ k ∈ discreteGrid a, w k ≠ 0) ∧
      (∀ q : ℤ,
        0 < w (a + ((4 * q : ℤ) : ℝ)) ∧
          0 < w (a + ((4 * q + 1 : ℤ) : ℝ)) ∧
          w (a + ((4 * q + 2 : ℤ) : ℝ)) < 0 ∧
          w (a + ((4 * q + 3 : ℤ) : ℝ)) < 0) ∧
      (∀ k ∈ discreteRay (a + 1), temperedRLNabla a α w x k = temperedGrunwaldNabla a α w x k) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          temperedRLNabla a α w x (a + 1 + (m : ℝ)) -
            temperedCaputoNabla a α w x (a + 1 + (m : ℝ)))
        Filter.atTop (nhds 0) := by
  dsimp only
  let w : ℝ → ℝ := fun k ↦ Real.sin (k * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4)
  have hs2_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have habs : ∀ k ∈ discreteGrid a, |w k| = Real.sqrt 2 / 2 := by
    intro k hk
    rcases mem_discreteGrid_iff.mp hk with ⟨m, rfl⟩
    dsimp [w]
    have harg :
        (a + (m : ℝ)) * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4 =
          (m : ℝ) * (Real.pi / 2) + Real.pi / 4 := by ring
    rw [harg]
    cases m with
    | ofNat r =>
      simpa using (abs_sin_cos_int_half_pi_add_quarter_pi.1 r).1
    | negSucc r =>
      have hneg : ((Int.negSucc r : ℤ) : ℝ) = -((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hneg]
      exact (abs_sin_cos_int_half_pi_add_quarter_pi.2 r).1
  have hne : ∀ k ∈ discreteGrid a, w k ≠ 0 := by
    intro k hk h0
    have h := habs k hk
    rw [h0, abs_zero] at h
    linarith [hs2_pos, h]
  refine ⟨habs, hne, ?_,
    fun k hk ↦ temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk w x, ?_⟩
  · intro q
    obtain ⟨hsinq, hcosq⟩ := sin_cos_four_mul_int q
    have h0 : w (a + ((4 * q : ℤ) : ℝ)) = Real.sqrt 2 / 2 := by
      dsimp [w]
      have harg :
          (a + ((4 * q : ℤ) : ℝ)) * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4 =
            (q : ℝ) * (2 * Real.pi) + Real.pi / 4 := by push_cast; ring
      rw [harg, Real.sin_add, hsinq, hcosq, zero_mul, one_mul, zero_add, Real.sin_pi_div_four]
    have h1 : w (a + ((4 * q + 1 : ℤ) : ℝ)) = Real.sqrt 2 / 2 := by
      dsimp [w]
      have harg :
          (a + ((4 * q + 1 : ℤ) : ℝ)) * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4 =
            ((q : ℝ) * (2 * Real.pi) + Real.pi / 4) + Real.pi / 2 := by push_cast; ring
      rw [harg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, mul_one,
        zero_add, Real.cos_add, hsinq, hcosq, one_mul, zero_mul, sub_zero, Real.cos_pi_div_four]
    have h2 : w (a + ((4 * q + 2 : ℤ) : ℝ)) = -(Real.sqrt 2 / 2) := by
      dsimp [w]
      have harg :
          (a + ((4 * q + 2 : ℤ) : ℝ)) * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4 =
            ((q : ℝ) * (2 * Real.pi) + Real.pi / 4) + Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_pi, Real.sin_add, hsinq, hcosq, zero_mul, one_mul, zero_add,
        Real.sin_pi_div_four]
    have h3 : w (a + ((4 * q + 3 : ℤ) : ℝ)) = -(Real.sqrt 2 / 2) := by
      dsimp [w]
      have harg :
          (a + ((4 * q + 3 : ℤ) : ℝ)) * Real.pi / 2 - a * Real.pi / 2 + Real.pi / 4 =
            (((q : ℝ) * (2 * Real.pi) + Real.pi / 4) + Real.pi / 2) + Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_add_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
        mul_zero, mul_one, zero_add, Real.cos_add, hsinq, hcosq, one_mul, zero_mul, sub_zero,
        Real.cos_pi_div_four]
    change 0 < w (a + ((4 * q : ℤ) : ℝ)) ∧ 0 < w (a + ((4 * q + 1 : ℤ) : ℝ)) ∧
      w (a + ((4 * q + 2 : ℤ) : ℝ)) < 0 ∧ w (a + ((4 * q + 3 : ℤ) : ℝ)) < 0
    rw [h0, h1, h2, h3]
    exact ⟨hs2_pos, hs2_pos, neg_lt_zero.mpr hs2_pos, neg_lt_zero.mpr hs2_pos⟩
  · refine tendsto_temperedRL_sub_Caputo_atTop hn hα (hne a (self_mem_discreteGrid a))
      ⟨(Real.sqrt 2 / 2)⁻¹, fun m ↦ ?_⟩ x
    have hmem : a + 1 + (m : ℝ) ∈ discreteGrid a :=
      discreteRay_succ_subset_discreteGrid a (add_natCast_mem_discreteRay (a + 1) m)
    change |(w (a + 1 + (m : ℝ)))⁻¹| ≤ (Real.sqrt 2 / 2)⁻¹
    rw [abs_inv, habs _ hmem]

end Papers.arxiv_2302_04674
