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

public import Papers.arxiv_2302_04674.BasicRelationship

/-!
# Future-Instant and Current-Instant Nabla Taylor Formulas

This module formalizes the backward nabla Taylor expansions at future and current instants and the
resulting truncated and exact current-instant series representations for `w`-tempered Grünwald--
Letnikov, Riemann--Liouville, and Caputo fractional nabla operators from Section 3.2 of Yiheng
Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered
fractional calculus"* (`arXiv:2302.04674v1`, lines 770--1020 of `TEquation.tex`).

## Main declarations

* `Papers.arxiv_2302_04674.ascPochhammer_eval_neg_natCast_div_factorial`,
  `Papers.arxiv_2302_04674.sub_natCast_eq_sum_ascPochhammer_backwardDiff`,
  `Papers.arxiv_2302_04674.nablaTaylor_future_exact`,
  `Papers.arxiv_2302_04674.hasFutureNablaTaylorSeriesOn_of_mem_discreteRay`: signed-binomial
  evaluation of rising factorials at nonpositive integers, exact finite backward nabla Taylor
  polynomial expansion, and universal convergence of the future nabla Taylor series on
  `discreteInterval (a + 1) b`.
* `Papers.arxiv_2302_04674.nablaTaylor_future_formula`: truncated nabla Taylor formula expanded
  at a future instant `b` with explicit summation remainder.
* `Papers.arxiv_2302_04674.temperedGrunwaldNabla_future_taylor`,
  `Papers.arxiv_2302_04674.temperedRLNabla_future_taylor`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_future_taylor`,
  `Papers.arxiv_2302_04674.tempered_future_taylor_formulas`: current-instant Taylor expansions
  with explicit double-sum remainder for `w`-tempered Grünwald--Letnikov, Riemann--Liouville, and
  Caputo fractional operators.
* `Papers.arxiv_2302_04674.grunwaldNabla_current_series_untempered`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_current_series`,
  `Papers.arxiv_2302_04674.temperedRLNabla_current_series`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_current_series`,
  `Papers.arxiv_2302_04674.tempered_current_taylor_series`: exact finite current-instant Taylor
  series representations for untempered and `w`-tempered fractional nabla operators.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Lemma3.2}`, `\label{Eq3.53}`: `nablaTaylor_future_formula`.
  - `\label{Theorem3.9}`, `\label{Eq3.54}`--`\label{Eq3.56}`:
    `temperedGrunwaldNabla_future_taylor`, `temperedRLNabla_future_taylor`,
    `temperedCaputoNabla_future_taylor`, `tempered_future_taylor_formulas`.
  - `\label{Definition3.2}`,
    `\label{Eq3.65}`: `ascPochhammer_eval_neg_natCast_div_factorial`,
    `sub_natCast_eq_sum_ascPochhammer_backwardDiff`, `nablaTaylor_future_exact`,
    `hasFutureNablaTaylorSeriesOn_of_mem_discreteRay`.
  - `\label{Theorem3.10}`, `\label{Eq3.66}`--`\label{Eq3.68}`:
    `grunwaldNabla_current_series_untempered`, `temperedGrunwaldNabla_current_series`,
    `temperedRLNabla_current_series`, `temperedCaputoNabla_current_series`,
    `tempered_current_taylor_series`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Exact backward nabla Taylor expansion and future Taylor series convergence -/

private lemma ascPochhammer_eval_neg_natCast (m i : ℕ) :
    (ascPochhammer ℝ i).eval (-(m : ℝ)) = (-1 : ℝ) ^ i * (m.descFactorial i : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.descFactorial_succ, pow_succ]
    by_cases him : i ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub him]
      ring
    · have hlt : m < i := Nat.lt_of_not_ge him
      simp [Nat.descFactorial_of_lt hlt]

/-- Evaluating the `i`-th rising-factorial polynomial at a nonpositive integer `-(m : ℝ)` and
dividing by `i!` yields the signed binomial coefficient `(-1)^i * m.choose i`. -/
theorem ascPochhammer_eval_neg_natCast_div_factorial (m i : ℕ) :
    (ascPochhammer ℝ i).eval (-(m : ℝ)) / (i.factorial : ℝ) =
      (-1 : ℝ) ^ i * (m.choose i : ℝ) := by
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [ascPochhammer_eval_neg_natCast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  calc
    (-1 : ℝ) ^ i * ((i.factorial : ℝ) * (m.choose i : ℝ)) / (i.factorial : ℝ) =
        (-1 : ℝ) ^ i * (m.choose i : ℝ) * (i.factorial : ℝ) / (i.factorial : ℝ) := by ring
    _ = (-1 : ℝ) ^ i * (m.choose i : ℝ) := mul_div_cancel_right₀ _ hfac

private lemma sub_natCast_eq_sum_choose_backwardDiff (m : ℕ) :
    ∀ (x : ℝ → ℝ) (k : ℝ),
      x (k - (m : ℝ)) =
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] x k := by
  induction m with
  | zero =>
    intro x k
    simp
  | succ m ih =>
    intro x k
    have hstep :
        x (k - ((m + 1 : ℕ) : ℝ)) =
          x (k - (m : ℝ)) - backwardDiff (1 : ℝ) x (k - (m : ℝ)) := by
      rw [backwardDiff_apply, Nat.cast_add, Nat.cast_one]
      have harg : k - (m : ℝ) - 1 = k - ((m : ℝ) + 1) := by ring
      rw [harg]
      ring
    rw [hstep, ih x k, ih (backwardDiff (1 : ℝ) x) k]
    have hiter :
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) *
            (backwardDiff (1 : ℝ))^[i] (backwardDiff (1 : ℝ) x) k) =
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ i * (m.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] x k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Function.iterate_succ_apply]
    rw [hiter]
    rw [Finset.sum_range_succ' (f := fun i ↦
      (-1 : ℝ) ^ i * (m.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] x k)]
    rw [Finset.sum_range_succ (f := fun i ↦
      (-1 : ℝ) ^ i * (m.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] x k)]
    rw [Finset.sum_range_succ' (f := fun i ↦
      (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] x k)]
    rw [Finset.sum_range_succ (f := fun i ↦
      (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) *
        (backwardDiff (1 : ℝ))^[i + 1] x k)]
    have hmid :
        (∑ i ∈ Finset.range m,
          (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) *
            (backwardDiff (1 : ℝ))^[i + 1] x k) -
          (∑ i ∈ Finset.range m,
            (-1 : ℝ) ^ i * (m.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i + 1] x k) =
          ∑ i ∈ Finset.range m,
            (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) *
              (backwardDiff (1 : ℝ))^[i + 1] x k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
      Function.iterate_zero_apply]
    have htop :
        -((-1 : ℝ) ^ m * (backwardDiff (1 : ℝ))^[m + 1] x k) =
          (-1 : ℝ) ^ (m + 1) * (backwardDiff (1 : ℝ))^[m + 1] x k := by
      rw [pow_succ]
      ring
    linarith [hmid, htop]

/-- Exact finite backward expansion of `x (k - m)` for `m : ℕ` in terms of rising-factorial
coefficients and iterated unit backward differences of `x` at `k`. -/
theorem sub_natCast_eq_sum_ascPochhammer_backwardDiff (m : ℕ) (x : ℝ → ℝ) (k : ℝ) :
    x (k - (m : ℝ)) =
      ∑ i ∈ Finset.range (m + 1),
        (ascPochhammer ℝ i).eval (-(m : ℝ)) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x k := by
  rw [sub_natCast_eq_sum_choose_backwardDiff m x k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ascPochhammer_eval_neg_natCast_div_factorial]

/-- For any `k, j ∈ discreteRay (a + 1)` with `j ≤ k` and any `x : ℝ → ℝ`, `x j` equals its
finite backward nabla Taylor polynomial of degree `⌊k - j⌋₊` expanded at `k`. -/
theorem nablaTaylor_future_exact {a k j : ℝ} (hk : k ∈ discreteRay (a + 1))
    (hj : j ∈ discreteRay (a + 1)) (hjk : j ≤ k) (x : ℝ → ℝ) :
    x j =
      ∑ i ∈ Finset.range (Nat.floor (k - j) + 1),
        (ascPochhammer ℝ i).eval (j - k) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨mk, rfl⟩
  rcases (mem_discreteRay_iff (a + 1) j).mp hj with ⟨mj, rfl⟩
  have hle_real : (mj : ℝ) ≤ (mk : ℝ) := by linarith
  have hle : mj ≤ mk := Nat.cast_le.mp hle_real
  have hdiff : a + 1 + (mk : ℝ) - (a + 1 + (mj : ℝ)) = ((mk - mj : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]
    ring
  have hneg : a + 1 + (mj : ℝ) - (a + 1 + (mk : ℝ)) = -(((mk - mj : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hle]
    ring
  have hj_eq : a + 1 + (mj : ℝ) = a + 1 + (mk : ℝ) - ((mk - mj : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]
    ring
  rw [hdiff, Nat.floor_natCast, hneg]
  conv_lhs => rw [hj_eq]
  exact sub_natCast_eq_sum_ascPochhammer_backwardDiff (mk - mj) x (a + 1 + (mk : ℝ))

/-- Every function `x : ℝ → ℝ` admits a convergent future nabla Taylor series on
`discreteInterval (a + 1) b` whenever `b ∈ discreteRay (a + 1)`, because all terms of degree
exceeding `b - k` vanish identically. -/
theorem hasFutureNablaTaylorSeriesOn_of_mem_discreteRay {a b : ℝ}
    (hb : b ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    HasFutureNablaTaylorSeriesOn a b x := by
  rw [hasFutureNablaTaylorSeriesOn_iff]
  intro k hk
  rcases mem_discreteInterval_iff.mp hk with ⟨hk_ray, hkb⟩
  rw [nablaTaylor_future_exact hb hk_ray hkb x]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rcases (mem_discreteRay_iff (a + 1) b).mp hb with ⟨mb, rfl⟩
  rcases (mem_discreteRay_iff (a + 1) k).mp hk_ray with ⟨mk, rfl⟩
  have hle_real : (mk : ℝ) ≤ (mb : ℝ) := by linarith
  have hle : mk ≤ mb := Nat.cast_le.mp hle_real
  have hdiff : a + 1 + (mb : ℝ) - (a + 1 + (mk : ℝ)) = ((mb - mk : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]
    ring
  have hneg : a + 1 + (mk : ℝ) - (a + 1 + (mb : ℝ)) = -(((mb - mk : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hle]
    ring
  rw [hdiff, Nat.floor_natCast, Finset.mem_range, not_lt] at hi
  have hlt : mb - mk < i := hi
  rw [hneg, ascPochhammer_eval_neg_natCast_div_factorial, Nat.choose_eq_zero_of_lt hlt]
  simp

/-! ### Truncated nabla Taylor formula at a future instant -/

private lemma ascPochhammer_eval_add_one_sub (K : ℕ) (t : ℝ) :
    (ascPochhammer ℝ (K + 1)).eval (t + 1) - (ascPochhammer ℝ (K + 1)).eval t =
      ((K + 1 : ℕ) : ℝ) * (ascPochhammer ℝ K).eval (t + 1) := by
  have h := congr_arg (Polynomial.eval t) (ascPochhammer_succ_comp_X_add_one (S := ℝ) K)
  simp only [nsmul_eq_mul, eval_comp, eval_add, eval_mul, eval_natCast, eval_X, eval_one,
    Nat.cast_add, Nat.cast_one] at h
  push_cast
  linarith

private lemma nablaTaylor_future_ray (K : ℕ) {k b : ℝ} (hb : b ∈ discreteRay k)
    (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range (K + 1),
        (ascPochhammer ℝ i).eval (k - b) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x b) -
        raySum (k + 1) b
          (fun j ↦
            (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[K + 1] x j) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Function.iterate_zero_apply,
      Function.iterate_one]
    rw [raySum_backwardDiff_eq_sub hb x]
    ring
  | succ K ih =>
    let g : ℝ → ℝ := (backwardDiff (1 : ℝ))^[K + 1] x
    let H : ℝ → ℝ := fun j ↦
      (ascPochhammer ℝ (K + 1)).eval (k - j) / ((K + 1).factorial : ℝ) * g j
    have hfacK : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbd :
        ∀ j : ℝ,
          backwardDiff (1 : ℝ) H j =
            (ascPochhammer ℝ (K + 1)).eval (k - j + 1) / ((K + 1).factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[K + 1 + 1] x j -
              (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) * g j := by
      intro j
      have hpoly := ascPochhammer_eval_add_one_sub K (k - j)
      have hp_eq :
          (ascPochhammer ℝ (K + 1)).eval (k - j) =
            (ascPochhammer ℝ (K + 1)).eval (k - j + 1) -
              ((K + 1 : ℕ) : ℝ) * (ascPochhammer ℝ K).eval (k - j + 1) := by
        linarith
      have hshift : k - (j - 1) = k - j + 1 := by ring
      have hg_step : (backwardDiff (1 : ℝ))^[K + 1 + 1] x j = g j - g (j - 1) := by
        rw [Function.iterate_succ_apply', backwardDiff_apply]
      dsimp only [H]
      rw [backwardDiff_apply, hshift, hp_eq, hg_step, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfacK, hK1]
      ring
    have htel := raySum_backwardDiff_eq_sub hb H
    have hcongr :
        raySum (k + 1) b (backwardDiff (1 : ℝ) H) =
          raySum (k + 1) b
            (fun j ↦
              (ascPochhammer ℝ (K + 1)).eval (k - j + 1) / ((K + 1).factorial : ℝ) *
                (backwardDiff (1 : ℝ))^[K + 1 + 1] x j) -
            raySum (k + 1) b
              (fun j ↦
                (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) * g j) := by
      rw [← raySum_sub]
      exact raySum_congr fun j _ _ ↦ hbd j
    have hHk : H k = 0 := by
      dsimp only [H]
      rw [sub_self, ascPochhammer_succ_left, eval_mul, eval_X, zero_mul, zero_div, zero_mul]
    rw [hcongr, hHk, sub_zero] at htel
    rw [Finset.sum_range_succ]
    dsimp only [H, g] at htel
    linarith [ih, htel]

/-- Truncated nabla Taylor formula expanded at a future instant `b ∈ discreteRay a`: for every
truncation order `K : ℕ` and every `k ∈ discreteInterval a b`, `x k` equals its degree-`K`
backward Taylor polynomial at `b` minus the summation remainder over `discreteInterval (k + 1) b`.
-/
theorem nablaTaylor_future_formula (K : ℕ) {a b k : ℝ} (hb : b ∈ discreteRay a)
    (hk : k ∈ discreteInterval a b) (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range (K + 1),
        (ascPochhammer ℝ i).eval (k - b) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x b) -
        raySum (k + 1) b
          (fun j ↦
            (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[K + 1] x j) := by
  rcases (mem_discreteRay_iff a b).mp hb with ⟨mb, rfl⟩
  rcases mem_discreteInterval_iff.mp hk with ⟨hk_ray, hkb⟩
  rcases (mem_discreteRay_iff a k).mp hk_ray with ⟨mk, rfl⟩
  have hle_real : (mk : ℝ) ≤ (mb : ℝ) := by linarith
  have hle : mk ≤ mb := Nat.cast_le.mp hle_real
  have hbk : a + (mb : ℝ) ∈ discreteRay (a + (mk : ℝ)) := by
    refine ⟨mb - mk, ?_⟩
    dsimp only
    rw [Nat.cast_sub hle]
    ring
  exact nablaTaylor_future_ray K hbk x

/-! ### Current-instant Taylor expansions with remainder for tempered fractional operators -/

private lemma multichoose_one (m : ℕ) : Ring.multichoose (1 : ℝ) m = 1 := by
  have hg1 : Real.Gamma (1 : ℝ) ≠ 0 := by
    rw [Real.Gamma_one]
    exact one_ne_zero
  have hgm : Real.Gamma ((m : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← Real.risingPow_natCast_sub_one_div_Gamma hg1 m, sub_self, Real.Gamma_one, div_one]
  exact Real.risingPow_zero _ hgm

private lemma sum_multichoose_eq (γ : ℝ) (N : ℕ) :
    (∑ s ∈ Finset.range (N + 1), Ring.multichoose γ s) = Ring.multichoose (γ + 1) N := by
  rw [Ring.multichoose_add_eq_sum_range γ 1 N]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [multichoose_one, mul_one]

private lemma risingPow_neg_natCast (s : ℕ) (β : ℝ) :
    Real.risingPow (-(s : ℝ)) β = 0 := by
  rw [Real.risingPow_def, Real.Gamma_neg_nat_eq_zero s, div_zero]

private lemma inner_future_taylor_coeff (M i : ℕ) {a β : ℝ} (hβ : β ∉ posInts) :
    (∑ r ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ r * Ring.choose β r *
        ((ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ))) =
      Ring.choose β i *
        (Real.risingPow (a + 1 + (M : ℝ) - a - (i : ℝ)) ((i : ℝ) - β) /
          Real.Gamma ((i : ℝ) - β + 1)) := by
  by_cases hiM : i ≤ M
  · have hsplit : M + 1 = i + (M - i + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hhead :
        (∑ r ∈ Finset.range i,
          (-1 : ℝ) ^ r * Ring.choose β r *
            ((ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ascPochhammer_eval_neg_natCast_div_factorial,
        Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      simp
    rw [hhead, zero_add]
    have htail :
        (∑ s ∈ Finset.range (M - i + 1),
          (-1 : ℝ) ^ (i + s) * Ring.choose β (i + s) *
            ((ascPochhammer ℝ i).eval (-((i + s : ℕ) : ℝ)) / (i.factorial : ℝ))) =
          Ring.choose β i *
            ∑ s ∈ Finset.range (M - i + 1), Ring.multichoose ((i : ℝ) - β) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ascPochhammer_eval_neg_natCast_div_factorial]
      have hch := Ring.choose_smul_choose β (Nat.le_add_right i s)
      rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at hch
      have hsign : (-1 : ℝ) ^ (i + s) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ s := by
        rw [pow_add, mul_comm ((-1 : ℝ) ^ i), mul_assoc, ← mul_pow]
        simp
      have hmch :
          (-1 : ℝ) ^ s * Ring.choose (β - (i : ℝ)) s =
            Ring.multichoose ((i : ℝ) - β) s := by
        have h := neg_one_pow_mul_choose_eq_multichoose (β - (i : ℝ)) s
        have hneg : -(β - (i : ℝ)) = (i : ℝ) - β := by ring
        rwa [hneg] at h
      calc
        (-1 : ℝ) ^ (i + s) * Ring.choose β (i + s) *
            ((-1 : ℝ) ^ i * ((i + s).choose i : ℝ)) =
            ((-1 : ℝ) ^ (i + s) * (-1 : ℝ) ^ i) *
              (((i + s).choose i : ℝ) * Ring.choose β (i + s)) := by ring
        _ = (-1 : ℝ) ^ s * (Ring.choose β i * Ring.choose (β - (i : ℝ)) s) := by
          rw [hsign, hch]
        _ = Ring.choose β i * ((-1 : ℝ) ^ s * Ring.choose (β - (i : ℝ)) s) := by ring
        _ = Ring.choose β i * Ring.multichoose ((i : ℝ) - β) s := by rw [hmch]
    rw [htail, sum_multichoose_eq]
    have hgam := gamma_sub_add_one_ne_zero_of_notMem_posInts hβ i
    rw [← Real.risingPow_natCast_sub_one_div_Gamma hgam (M - i)]
    have harg : ((M - i : ℕ) : ℝ) + 1 = a + 1 + (M : ℝ) - a - (i : ℝ) := by
      rw [Nat.cast_sub hiM]
      ring
    have hexp : (i : ℝ) - β + 1 - 1 = (i : ℝ) - β := by ring
    rw [harg, hexp]
  · have hlt : M < i := Nat.lt_of_not_ge hiM
    have hlhs :
        (∑ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * Ring.choose β r *
            ((ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hri : r < i := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hlt
      rw [ascPochhammer_eval_neg_natCast_div_factorial, Nat.choose_eq_zero_of_lt hri]
      simp
    have hle1 : M + 1 ≤ i := hlt
    have harg : a + 1 + (M : ℝ) - a - (i : ℝ) = -(((i - (M + 1) : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hlhs, harg, risingPow_neg_natCast, zero_div, mul_zero]

private lemma sum_range_sub_swap (m : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m - r + 1), G r (r + t)) =
      ∑ s ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (s + 1), G r s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one, Nat.add_zero]
    have hsplit :
        (∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1 - r + 1), G r (r + t)) =
          (∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m - r + 1), G r (r + t)) +
            ∑ r ∈ Finset.range (m + 1), G r (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : m + 1 - r = m - r + 1 := Nat.succ_sub hr'
      have hadd : r + (m - r + 1) = m + 1 := by omega
      rw [hsub, Finset.sum_range_succ, hadd]
    rw [hsplit, ih, add_assoc]
    symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]

private lemma gamma_neg_ne_zero_of_notMem_posInts {β : ℝ} (hβ : β ∉ posInts) (hβ0 : β ≠ 0) :
    Real.Gamma (-β) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m hm ↦ ?_
  cases m with
  | zero =>
    apply hβ0
    simp only [Nat.cast_zero, neg_zero] at hm
    linarith
  | succ m =>
    apply hβ
    rw [mem_posInts_iff]
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
    linarith

private lemma grunwaldNabla_remainder_double_sum (M K : ℕ) {a β : ℝ} (hβ : β ∉ posInts)
    (z : ℝ → ℝ) :
    let k := a + 1 + (M : ℝ)
    grunwaldNabla a β
        (fun j ↦
          raySum (j + 1) k
            (fun u ↦
              (ascPochhammer ℝ K).eval (j - u + 1) / (K.factorial : ℝ) *
                (backwardDiff (1 : ℝ))^[K + 1] z u))
        k =
      raySum (a + 2) k
        (fun i ↦
          (backwardDiff (1 : ℝ))^[K + 1] z i *
            raySum (a + 2) i
              (fun j ↦
                Real.risingPow (k - j + 2) (-β - 1) / Real.Gamma (-β) *
                  ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) := by
  intro k
  have hk : k ∈ discreteRay (a + 1) := ⟨M, rfl⟩
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [grunwaldNabla_zero_order hk, raySum_of_lt (by linarith)]
    symm
    have hcongr :
        raySum (a + 2) k
            (fun i ↦
              (backwardDiff (1 : ℝ))^[K + 1] z i *
                raySum (a + 2) i
                   (fun j ↦
                    Real.risingPow (k - j + 2) (-0 - 1) / Real.Gamma (-0) *
                      ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) =
          raySum (a + 2) k (fun _ ↦ (0 : ℝ)) := by
      refine raySum_congr fun i _ _ ↦ ?_
      have hinner :
          raySum (a + 2) i
              (fun j ↦
                Real.risingPow (k - j + 2) (-0 - 1) / Real.Gamma (-0) *
                  ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ))) =
            raySum (a + 2) i (fun _ ↦ (0 : ℝ)) := by
        refine raySum_congr fun j _ _ ↦ ?_
        simp [Real.Gamma_zero]
      rw [hinner, raySum_zero, mul_zero]
    rw [hcongr, raySum_zero]
  · have hgam : Real.Gamma (-β) ≠ 0 := gamma_neg_ne_zero_of_notMem_posInts hβ hβ0
    rw [grunwaldNabla_eq_raySum_risingPow hgam hk]
    cases M with
    | zero =>
      have hk_eq : k = a + 1 := by dsimp [k]; ring
      rw [hk_eq, raySum_self, raySum_of_lt (by linarith), mul_zero, raySum_of_lt (by linarith)]
    | succ m =>
      have hk1 : k = a + 1 + ((m + 1 : ℕ) : ℝ) := rfl
      have hk2 : k = a + 2 + (m : ℝ) := by dsimp [k]; push_cast; ring
      rw [hk1, raySum_add_natCast (a + 1) (m + 1), Finset.sum_range_succ]
      have htop :
          Real.risingPow (a + 1 + ((m + 1 : ℕ) : ℝ) - (a + 1 + ((m + 1 : ℕ) : ℝ)) + 1)
              (-β - 1) / Real.Gamma (-β) *
            raySum (a + 1 + ((m + 1 : ℕ) : ℝ) + 1) (a + 1 + ((m + 1 : ℕ) : ℝ))
              (fun u ↦
                (ascPochhammer ℝ K).eval (a + 1 + ((m + 1 : ℕ) : ℝ) - u + 1) /
                  (K.factorial : ℝ) * (backwardDiff (1 : ℝ))^[K + 1] z u) = 0 := by
        rw [raySum_of_lt (by linarith), mul_zero]
      rw [htop, add_zero]
      have hlhs :
          (∑ r ∈ Finset.range (m + 1),
            Real.risingPow (a + 1 + ((m + 1 : ℕ) : ℝ) - (a + 1 + (r : ℝ)) + 1) (-β - 1) /
              Real.Gamma (-β) *
              raySum (a + 1 + (r : ℝ) + 1) (a + 1 + ((m + 1 : ℕ) : ℝ))
                (fun u ↦
                  (ascPochhammer ℝ K).eval (a + 1 + (r : ℝ) - u + 1) / (K.factorial : ℝ) *
                    (backwardDiff (1 : ℝ))^[K + 1] z u)) =
            ∑ r ∈ Finset.range (m + 1),
              ∑ t ∈ Finset.range (m - r + 1),
                (backwardDiff (1 : ℝ))^[K + 1] z (a + 2 + ((r + t : ℕ) : ℝ)) *
                  (Real.risingPow (k - (a + 2 + (r : ℝ)) + 2) (-β - 1) / Real.Gamma (-β) *
                    ((ascPochhammer ℝ K).eval
                      ((a + 2 + (r : ℝ)) - (a + 2 + ((r + t : ℕ) : ℝ))) /
                      (K.factorial : ℝ))) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hupper :
            a + 1 + ((m + 1 : ℕ) : ℝ) = (a + 1 + (r : ℝ) + 1) + ((m - r : ℕ) : ℝ) := by
          rw [Nat.cast_sub hr']
          push_cast
          ring
        conv_lhs =>
          arg 2
          rw [hupper, raySum_add_natCast]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hu : a + 1 + (r : ℝ) + 1 + (t : ℝ) = a + 2 + ((r + t : ℕ) : ℝ) := by
          push_cast
          ring
        have harg1 :
            a + 1 + ((m + 1 : ℕ) : ℝ) - (a + 1 + (r : ℝ)) + 1 =
              k - (a + 2 + (r : ℝ)) + 2 := by
          dsimp [k]
          ring
        have harg2 :
            a + 1 + (r : ℝ) - (a + 2 + ((r + t : ℕ) : ℝ)) + 1 =
              (a + 2 + (r : ℝ)) - (a + 2 + ((r + t : ℕ) : ℝ)) := by
          ring
        rw [hu, harg1, harg2]
        ring
      rw [hlhs,
        sum_range_sub_swap m (fun r s ↦
          (backwardDiff (1 : ℝ))^[K + 1] z (a + 2 + (s : ℝ)) *
            (Real.risingPow (k - (a + 2 + (r : ℝ)) + 2) (-β - 1) / Real.Gamma (-β) *
              ((ascPochhammer ℝ K).eval ((a + 2 + (r : ℝ)) - (a + 2 + (s : ℝ))) /
                (K.factorial : ℝ))))]
      symm
      conv_lhs =>
        rw [← hk1, hk2, raySum_add_natCast (a + 2) m]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [raySum_add_natCast (a + 2) s, Finset.mul_sum, ← hk2]

private lemma grunwaldNabla_future_taylor_untempered (K : ℕ) {a β k : ℝ} (hβ : β ∉ posInts)
    (hk : k ∈ discreteRay (a + 1)) (z : ℝ → ℝ) :
    grunwaldNabla a β z k =
      (∑ i ∈ Finset.range (K + 1),
        Ring.choose β i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - β) /
            Real.Gamma ((i : ℝ) - β + 1)) *
          (backwardDiff (1 : ℝ))^[i] z k) -
        raySum (a + 2) k
          (fun i ↦
            (backwardDiff (1 : ℝ))^[K + 1] z i *
              raySum (a + 2) i
                (fun j ↦
                  Real.risingPow (k - j + 2) (-β - 1) / Real.Gamma (-β) *
                    ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let T : ℝ → ℝ := fun j ↦
    ∑ i ∈ Finset.range (K + 1),
      (ascPochhammer ℝ i).eval (j - k) / (i.factorial : ℝ) *
        (backwardDiff (1 : ℝ))^[i] z k
  let R : ℝ → ℝ := fun j ↦
    raySum (j + 1) k
      (fun u ↦
        (ascPochhammer ℝ K).eval (j - u + 1) / (K.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[K + 1] z u)
  have hcongr : grunwaldNabla a β z k = grunwaldNabla a β (fun j ↦ T j - R j) k := by
    refine grunwaldNabla_congr hk_grid fun j hj hjk ↦ ?_
    exact nablaTaylor_future_formula K hk (mem_discreteInterval_iff.mpr ⟨hj, hjk⟩) z
  rw [hcongr, grunwaldNabla_sub]
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨M, rfl⟩
  rw [grunwaldNabla_remainder_double_sum M K hβ z]
  congr 1
  dsimp only [T]
  rw [grunwaldNabla_add_one_add_natCast]
  have hcomm :
      (∑ r ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ r * Ring.choose β r *
          ∑ i ∈ Finset.range (K + 1),
            (ascPochhammer ℝ i).eval (a + 1 + (M : ℝ) - (r : ℝ) - (a + 1 + (M : ℝ))) /
              (i.factorial : ℝ) * (backwardDiff (1 : ℝ))^[i] z (a + 1 + (M : ℝ))) =
        ∑ i ∈ Finset.range (K + 1),
          (∑ r ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ r * Ring.choose β r *
              ((ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ))) *
            (backwardDiff (1 : ℝ))^[i] z (a + 1 + (M : ℝ)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have harg : a + 1 + (M : ℝ) - (r : ℝ) - (a + 1 + (M : ℝ)) = -(r : ℝ) := by ring
    rw [harg]
    ring
  rw [hcomm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_future_taylor_coeff M i hβ]

private lemma inv_mul_mul_eq_div_mul_inv_mul {wi wk B S : ℝ} (hwi : wi ≠ 0) :
    wk⁻¹ * (B * S) = (wi / wk) * (wi⁻¹ * B) * S := by
  have h : wi * wi⁻¹ = 1 := mul_inv_cancel₀ hwi
  rw [div_eq_mul_inv]
  calc
    wk⁻¹ * (B * S) = (wi * wi⁻¹) * wk⁻¹ * B * S := by rw [h]; ring
    _ = (wi * wk⁻¹) * (wi⁻¹ * B) * S := by ring

/-- Current-instant Taylor expansion of truncation order `K` with explicit double-sum remainder
for the `w`-tempered Grünwald--Letnikov fractional operator at `k ∈ discreteRay (a + 1)` whenever
`α ∉ posInts` and `w` is nonvanishing on `discreteRay (a + 1)`. -/
theorem temperedGrunwaldNabla_future_taylor (K : ℕ) {a α k : ℝ} (hα : α ∉ posInts)
    {w : ℝ → ℝ} (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Ring.choose α i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k) -
        raySum (a + 2) k
          (fun i ↦
            (w i / w k) * temperedNablaDiff (K + 1) w x i *
              raySum (a + 2) i
                (fun j ↦
                  Real.risingPow (k - j + 2) (-α - 1) / Real.Gamma (-α) *
                    ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) := by
  rw [temperedGrunwaldNabla_def,
    grunwaldNabla_future_taylor_untempered K hα hk (fun m ↦ w m * x m), mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [temperedNablaDiff_def]
    ring
  · rw [← raySum_const_mul]
    refine raySum_congr fun i hi _ ↦ ?_
    have hi1 : i ∈ discreteRay (a + 1) := by
      have h2 : a + 2 = (a + 1) + 1 := by ring
      rw [h2] at hi
      exact discreteRay_add_one_subset (a + 1) hi
    rw [temperedNablaDiff_def]
    exact inv_mul_mul_eq_div_mul_inv_mul (hw i hi1)

/-- Current-instant Taylor expansion of truncation order `K` with explicit double-sum remainder
for the `w`-tempered Riemann--Liouville fractional difference of order `α ∈ (n - 1, n)` (`1 ≤ n`)
at `k ∈ discreteRay (a + 1)`. -/
theorem temperedRLNabla_future_taylor (K : ℕ) {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Ring.choose α i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k) -
        raySum (a + 2) k
          (fun i ↦
            (w i / w k) * temperedNablaDiff (K + 1) w x i *
              raySum (a + 2) i
                (fun j ↦
                  Real.risingPow (k - j + 2) (-α - 1) / Real.Gamma (-α) *
                    ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  exact temperedGrunwaldNabla_future_taylor K (notMem_posInts_of_mem_Ioo hα) hw hk x

private lemma sub_natCast_notMem_posInts_of_mem_Ioo {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) : α - (n : ℝ) ∉ posInts := by
  rw [mem_posInts_iff]
  rintro ⟨m, hm1, hm2⟩
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith [hα.2]

private lemma sum_range_sub_eq_sum_Icc {n K : ℕ} (hKn : n ≤ K) (F : ℕ → ℝ) :
    (∑ s ∈ Finset.range (K - n + 1), F (s + n)) = ∑ i ∈ Finset.Icc n K, F i := by
  symm
  refine Finset.sum_bij (fun i _ ↦ i - n) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hni, hiK⟩
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_Icc.mp hi₁).1
    have h2 := (Finset.mem_Icc.mp hi₂).1
    omega
  · intro s hs
    have hs' : s ≤ K - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact ⟨s + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s n⟩
  · intro i hi
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]

/-- Current-instant Taylor expansion of truncation order `K ≥ n` with explicit double-sum
remainder for the `w`-tempered Caputo fractional difference of order `α ∈ (n - 1, n)` (`1 ≤ n`)
at `k ∈ discreteRay (a + 1)`. -/
theorem temperedCaputoNabla_future_taylor (K : ℕ) {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hKn : n ≤ K) (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w x k =
      (∑ i ∈ Finset.Icc n K,
        Ring.choose (α - (n : ℝ)) (i - n) *
          (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k) -
        raySum (a + 2) k
          (fun i ↦
            (w i / w k) * temperedNablaDiff (K + 1) w x i *
              raySum (a + 2) i
                (fun j ↦
                  Real.risingPow (k - j + 2) ((n : ℝ) - α - 1) /
                    Real.Gamma ((n : ℝ) - α) *
                    ((ascPochhammer ℝ (K - n)).eval (j - i) / ((K - n).factorial : ℝ)))) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid,
    grunwaldNabla_future_taylor_untempered (K - n) (sub_natCast_notMem_posInts_of_mem_Ioo hα)
      hk ((backwardDiff (1 : ℝ))^[n] z),
    mul_sub]
  congr 1
  · rw [Finset.mul_sum,
      ← sum_range_sub_eq_sum_Icc hKn (fun i ↦
        Ring.choose (α - (n : ℝ)) (i - n) *
          (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.add_sub_cancel, ← Function.iterate_add_apply, temperedNablaDiff_def]
    have harg1 : k - a - (s : ℝ) = k - a - ((s + n : ℕ) : ℝ) + (n : ℝ) := by push_cast; ring
    have harg2 : (s : ℝ) - (α - (n : ℝ)) = ((s + n : ℕ) : ℝ) - α := by push_cast; ring
    rw [harg1, harg2]
    dsimp only [z]
    ring
  · rw [← raySum_const_mul]
    refine raySum_congr fun i hi _ ↦ ?_
    have hi1 : i ∈ discreteRay (a + 1) := by
      have h2 : a + 2 = (a + 1) + 1 := by ring
      rw [h2] at hi
      exact discreteRay_add_one_subset (a + 1) hi
    have hiter : K - n + 1 + n = K + 1 := by omega
    rw [← Function.iterate_add_apply, hiter, temperedNablaDiff_def]
    have hexp1 : -(α - (n : ℝ)) - 1 = (n : ℝ) - α - 1 := by ring
    have hexp2 : -(α - (n : ℝ)) = (n : ℝ) - α := by ring
    rw [hexp1, hexp2]
    exact inv_mul_mul_eq_div_mul_inv_mul (hw i hi1)

/-- Combined current-instant Taylor expansions with remainder of truncation order `K ≥ n` for the
`w`-tempered Grünwald--Letnikov, Riemann--Liouville, and Caputo fractional differences of order
`α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem tempered_future_taylor_formulas (K : ℕ) {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hKn : n ≤ K) (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a α w x k =
        (∑ i ∈ Finset.range (K + 1),
          Ring.choose α i *
            (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k) -
          raySum (a + 2) k
            (fun i ↦
              (w i / w k) * temperedNablaDiff (K + 1) w x i *
                raySum (a + 2) i
                  (fun j ↦
                    Real.risingPow (k - j + 2) (-α - 1) / Real.Gamma (-α) *
                      ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) ∧
      temperedRLNabla a α w x k =
        (∑ i ∈ Finset.range (K + 1),
          Ring.choose α i *
            (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k) -
          raySum (a + 2) k
            (fun i ↦
              (w i / w k) * temperedNablaDiff (K + 1) w x i *
                raySum (a + 2) i
                  (fun j ↦
                    Real.risingPow (k - j + 2) (-α - 1) / Real.Gamma (-α) *
                      ((ascPochhammer ℝ K).eval (j - i) / (K.factorial : ℝ)))) ∧
      temperedCaputoNabla a α w x k =
        (∑ i ∈ Finset.Icc n K,
          Ring.choose (α - (n : ℝ)) (i - n) *
            (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k) -
          raySum (a + 2) k
            (fun i ↦
              (w i / w k) * temperedNablaDiff (K + 1) w x i *
                raySum (a + 2) i
                  (fun j ↦
                    Real.risingPow (k - j + 2) ((n : ℝ) - α - 1) /
                      Real.Gamma ((n : ℝ) - α) *
                      ((ascPochhammer ℝ (K - n)).eval (j - i) / ((K - n).factorial : ℝ)))) :=
  ⟨temperedGrunwaldNabla_future_taylor K (notMem_posInts_of_mem_Ioo hα) hw hk x,
    temperedRLNabla_future_taylor K hn hα hw hk x,
    temperedCaputoNabla_future_taylor K hn hKn hα hw hk x⟩

/-! ### Exact current-instant finite Taylor series for fractional operators -/

private lemma current_remainder_eq_zero (M : ℕ) (a β : ℝ) (z : ℝ → ℝ) :
    let k := a + 1 + (M : ℝ)
    raySum (a + 2) k
      (fun i ↦
        (backwardDiff (1 : ℝ))^[M + 1] z i *
          raySum (a + 2) i
            (fun j ↦
              Real.risingPow (k - j + 2) (-β - 1) / Real.Gamma (-β) *
                ((ascPochhammer ℝ M).eval (j - i) / (M.factorial : ℝ)))) = 0 := by
  intro k
  cases M with
  | zero =>
    have hk : k = a + 1 := by dsimp [k]; ring
    rw [hk, raySum_of_lt (by linarith)]
  | succ m =>
    have hk2 : k = a + 2 + (m : ℝ) := by dsimp [k]; push_cast; ring
    have hcongr :
        raySum (a + 2) k
            (fun i ↦
              (backwardDiff (1 : ℝ))^[m + 1 + 1] z i *
                raySum (a + 2) i
                  (fun j ↦
                    Real.risingPow (k - j + 2) (-β - 1) / Real.Gamma (-β) *
                      ((ascPochhammer ℝ (m + 1)).eval (j - i) / ((m + 1).factorial : ℝ)))) =
          raySum (a + 2) k (fun _ ↦ (0 : ℝ)) := by
      refine raySum_congr fun i hi hik ↦ ?_
      rcases (mem_discreteRay_iff (a + 2) i).mp hi with ⟨si, rfl⟩
      have hsi_real : (si : ℝ) ≤ (m : ℝ) := by linarith [hik, hk2]
      have hsi : si ≤ m := Nat.cast_le.mp hsi_real
      have hinner :
          raySum (a + 2) (a + 2 + (si : ℝ))
              (fun j ↦
                Real.risingPow (k - j + 2) (-β - 1) / Real.Gamma (-β) *
                  ((ascPochhammer ℝ (m + 1)).eval (j - (a + 2 + (si : ℝ))) /
                    ((m + 1).factorial : ℝ))) =
            raySum (a + 2) (a + 2 + (si : ℝ)) (fun _ ↦ (0 : ℝ)) := by
        refine raySum_congr fun j hj hji ↦ ?_
        rcases (mem_discreteRay_iff (a + 2) j).mp hj with ⟨sj, rfl⟩
        have hsj_real : (sj : ℝ) ≤ (si : ℝ) := by linarith [hji]
        have hsj : sj ≤ si := Nat.cast_le.mp hsj_real
        have hdiff : a + 2 + (sj : ℝ) - (a + 2 + (si : ℝ)) = -(((si - sj : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hsj]
          ring
        have hlt : si - sj < m + 1 := by omega
        rw [hdiff, ascPochhammer_eval_neg_natCast_div_factorial, Nat.choose_eq_zero_of_lt hlt]
        simp
      rw [hinner, raySum_zero, mul_zero]
    rw [hcongr, raySum_zero]

/-- Exact finite current-instant Taylor series representation for the untempered Grünwald--
Letnikov fractional operator at `k ∈ discreteRay (a + 1)` whenever `β ∉ posInts`. -/
theorem grunwaldNabla_current_series_untempered {a β k : ℝ} (hβ : β ∉ posInts)
    (hk : k ∈ discreteRay (a + 1)) (z : ℝ → ℝ) :
    grunwaldNabla a β z k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose β i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - β) /
            Real.Gamma ((i : ℝ) - β + 1)) *
          (backwardDiff (1 : ℝ))^[i] z k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨M, rfl⟩
  have hfl : Nat.floor (a + 1 + (M : ℝ) - (a + 1)) = M := by
    have hsub : a + 1 + (M : ℝ) - (a + 1) = (M : ℝ) := by ring
    rw [hsub, Nat.floor_natCast]
  rw [hfl, grunwaldNabla_future_taylor_untempered M hβ hk z,
    current_remainder_eq_zero M a β z, sub_zero]

/-- Exact finite current-instant Taylor series representation for the `w`-tempered Grünwald--
Letnikov fractional operator at `k ∈ discreteRay (a + 1)` whenever `α ∉ posInts`. -/
theorem temperedGrunwaldNabla_current_series {a α k : ℝ} (hα : α ∉ posInts)
    (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedGrunwaldNabla a α w x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose α i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k := by
  rw [temperedGrunwaldNabla_def,
    grunwaldNabla_current_series_untempered hα hk (fun m ↦ w m * x m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [temperedNablaDiff_def]
  ring

/-- Exact finite current-instant Taylor series representation for the `w`-tempered
Riemann--Liouville fractional difference of order `α ∈ (n - 1, n)` (`1 ≤ n`) at
`k ∈ discreteRay (a + 1)`. -/
theorem temperedRLNabla_current_series {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedRLNabla a α w x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        Ring.choose α i *
          (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  exact temperedGrunwaldNabla_current_series (notMem_posInts_of_mem_Ioo hα) hk w x

/-- Exact finite current-instant Taylor series representation for the `w`-tempered Caputo
fractional difference of order `α ∈ (n - 1, n)` (`1 ≤ n`) at `k ∈ discreteRay (a + 1)`. -/
theorem temperedCaputoNabla_current_series {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedCaputoNabla a α w x k =
      ∑ i ∈ Finset.Icc n (Nat.floor (k - (a + 1)) + n),
        Ring.choose (α - (n : ℝ)) (i - n) *
          (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
            Real.Gamma ((i : ℝ) - α + 1)) *
          temperedNablaDiff i w x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let M := Nat.floor (k - (a + 1))
  have hKn : n ≤ M + n := Nat.le_add_left n M
  have hsubM : M + n - n = M := Nat.add_sub_cancel M n
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid,
    grunwaldNabla_current_series_untempered (sub_natCast_notMem_posInts_of_mem_Ioo hα) hk
      ((backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * x m)),
    Finset.mul_sum]
  change (∑ s ∈ Finset.range (M + 1), _) = ∑ i ∈ Finset.Icc n (M + n), _
  have hsum := sum_range_sub_eq_sum_Icc hKn fun i ↦
    Ring.choose (α - (n : ℝ)) (i - n) *
      (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
        Real.Gamma ((i : ℝ) - α + 1)) *
      temperedNablaDiff i w x k
  rw [hsubM] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.add_sub_cancel, ← Function.iterate_add_apply, temperedNablaDiff_def]
  have harg1 : k - a - (s : ℝ) = k - a - ((s + n : ℕ) : ℝ) + (n : ℝ) := by push_cast; ring
  have harg2 : (s : ℝ) - (α - (n : ℝ)) = ((s + n : ℕ) : ℝ) - α := by push_cast; ring
  rw [harg1, harg2]
  ring

/-- Combined exact finite current-instant Taylor series representations for the `w`-tempered
Grünwald--Letnikov, Riemann--Liouville, and Caputo fractional differences of order
`α ∈ (n - 1, n)` (`1 ≤ n`) at `k ∈ discreteRay (a + 1)`. -/
theorem tempered_current_taylor_series {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedGrunwaldNabla a α w x k =
        (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          Ring.choose α i *
            (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k) ∧
      temperedRLNabla a α w x k =
        (∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          Ring.choose α i *
            (Real.risingPow (k - a - (i : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k) ∧
      temperedCaputoNabla a α w x k =
        ∑ i ∈ Finset.Icc n (Nat.floor (k - (a + 1)) + n),
          Ring.choose (α - (n : ℝ)) (i - n) *
            (Real.risingPow (k - a - (i : ℝ) + (n : ℝ)) ((i : ℝ) - α) /
              Real.Gamma ((i : ℝ) - α + 1)) *
            temperedNablaDiff i w x k :=
  ⟨temperedGrunwaldNabla_current_series (notMem_posInts_of_mem_Ioo hα) hk w x,
    temperedRLNabla_current_series hn hα hk w x,
    temperedCaputoNabla_current_series hn hα hk w x⟩

end Papers.arxiv_2302_04674
