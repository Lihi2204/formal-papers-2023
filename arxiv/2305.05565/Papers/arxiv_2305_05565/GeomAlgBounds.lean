module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

import Papers.arxiv_2305_05565.BinomialBounds
import Papers.arxiv_2305_05565.MaxDegree
import Papers.arxiv_2305_05565.ProgramBounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Geometric-Decay Binomial Lower Bounds in the Bernoulli Hitting-Set Model

Counterexamples and uniform sharp repairs for the geometric-decay binomial point-mass lower bound
in `arXiv:2305.05565v1`, Appendix B, proved under standard Lean axioms:

- **Counterexamples to literal `\label{lemma:geom_alg}`**:
  - `exists_bernoulliHSRegime_not_geom_alg_at_zero`: when `m p ≪ 1` (`m(n) = ⌈n ^ (1 / 4)⌉₊`,
    `p(n) = n ^ (-7 / 8)`, `δ = 7 / 8`), `IsBernoulliHSRegime` and `m p ≤ log n` hold, yet at
    `k = 0` and `mTilde = m n` the point mass `< n ^ (-1 / 2)` for every `τ > 0`, `1 < α < β`.
  - `exists_bernoulliHSRegime_not_geom_alg_large_k`: even when `m p = Θ(log n)`
    (`m(n) = ⌈n ^ (3 / 4)⌉₊`, `p(n) = min (1 / 2) (log n / n ^ (3 / 4))`, `δ = 4 / 5`),
    choosing `k n = ⌊(1 / (2 * log β)) * log n⌋₊ ≲ log n` without `β ^ k ≤ expectedDMax` forces
    the point mass `< n ^ (-1 / 4)` for every `τ > 0`, `1 < α < β`.
- **Uniform sharp repair**: `eventually_binomial_real_geom_alg_ge` establishes the uniform lower
  bound `(n : ℝ) ^ (-ε) ≤ Bin(mTilde, p n).real {⌈(α / β) ^ k * τ n * expectedDMax⌉₊}` under
  `M₀ ≤ expectedDMax`, `β ^ k ≤ expectedDMax`, `β ^ (-(k + 1)) * m ≤ mTilde ≤ β ^ (-k) * m`, and
  bounded `τ n ∈ [τ_min, τ_max]`.
- **Sparse constant-`τ` corollary**: `eventually_binomial_real_geom_alg_sparse_ge` specializes to a
  constant `τ > 0` when `m p / log n → 0`.

## Main declarations

- `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_geom_alg_at_zero`
- `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_geom_alg_large_k`
- `Papers.arxiv_2305_05565.eventually_binomial_real_geom_alg_ge`
- `Papers.arxiv_2305_05565.eventually_binomial_real_geom_alg_sparse_ge`

## Source correspondence & errata

- `arXiv:2305.05565v1`, Appendix B.
- Erratum: the unconditioned statement fails both when `expectedDMax` is bounded (`m p ≪ 1`) and
  when `k ≲ log n` exceeds `log expectedDMax / log β`; additionally the proof interpolates
  between two scaling choices of `τ`, yielding bounded `τ n ∈ [τ_min, τ_max]` in general and
  constant `τ > 0` when `m p / log n → 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Shared Analytic and Binomial Helpers -/

section Helpers

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma thirty_six_le_exp_ten : (36 : ℝ) ≤ Real.exp 10 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  rw [show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add]; nlinarith

private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) :=
  (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1)
    (exp_one_le_four.trans (by linarith [show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])))

private lemma log_pos_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen hn)

private lemma log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1; linarith [sq_nonneg (Real.sqrt y - 2), Real.sq_sqrt hy.le]

private lemma tendsto_const_mul_rpow_neg_atTop_zero (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ a * (n : ℝ) ^ (-c)) atTop (nhds 0) := by
  simpa using ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul a

private lemma tendsto_log_div_rpow_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ c) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_atTop_zero (2 / c) (half_pos hc)) (eventually_ge_atTop 1 |>.mono
      fun n hn ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (c / 2) / (c / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (c / 2))
    rw [Real.log_rpow hn_pos] at h1; rw [le_div_iff₀ (half_pos hc), mul_comm]; linarith
  exact (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq (by
    rw [div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le, mul_left_comm,
      ← Real.rpow_add hn_pos, show c / 2 + -c = -(c / 2) by ring, inv_div])

private lemma eventually_log_mul_log_le_mul_log {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.log (A * Real.log (n : ℝ)) ≤ η * Real.log (n : ℝ) := by
  have hdiv0 : Tendsto (fun y : ℝ ↦ |Real.log A| / y + 2 / Real.sqrt y) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop 16,
    (hdiv0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_le_const hη]
    with n hn hdiv
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have h1 : Real.log (A * Real.log (n : ℝ)) ≤
      |Real.log A| + 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.log_mul hA.ne' hlog_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hlog_pos.le,
      le_abs_self (Real.log A)]
  refine h1.trans ((div_le_iff₀ hlog_pos).mp ?_)
  dsimp only [Function.comp_apply] at hdiv
  rwa [add_div, show 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
      2 / Real.sqrt (Real.log (n : ℝ)) by
    field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hlog_pos.le]]

private lemma eventually_ceil_rpow_bounds {c : ℝ} (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ c ≤ (⌈(n : ℝ) ^ c⌉₊ : ℝ) ∧ (⌈(n : ℝ) ^ c⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3 := Real.rpow_le_rpow_of_exponent_le hn1 (hc1.trans one_le_two)
  have h4 := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨(mul_le_of_le_one_left (by positivity) hc1).trans (Nat.le_ceil _),
    by linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ c)).le]⟩

private lemma binomial_real_singleton_le_mul {m r : ℕ} {p : unitInterval} (hr : 1 ≤ r) :
    Bin(m, p).real {r} ≤ (m : ℝ) * (p : ℝ) := by
  have hle := measureReal_mono (μ := Bin(m, p))
    (fun k hk ↦ by simp only [Set.mem_singleton_iff, Set.mem_compl_iff] at hk ⊢; omega :
      ({r} : Set ℕ) ⊆ ({0} : Set ℕ)ᶜ) (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero] at hle
  linarith [show 1 - (m : ℝ) * (p : ℝ) ≤ (1 - (p : ℝ)) ^ m by
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (a := -(p : ℝ)) (by linarith [unitInterval.le_one p]) m]

end Helpers

/-! ### Section 1: Counterexamples to Literal `\label{lemma:geom_alg}` -/

section GeomAlgCounterexamples

private noncomputable def mQuarterCounter (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

private lemma two_le_rpow_seven_eighths {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn)
    (by norm_num))).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))

private noncomputable def pSevenEighthsWitness (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (7 / 8 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num)
        (two_le_rpow_seven_eighths (not_lt.mp hn))).trans (by norm_num)⟩⟩

private lemma pSevenEighthsWitness_of_ge {n : ℕ} (hn : 16 ≤ n) :
    (pSevenEighthsWitness n : ℝ) = 1 / (n : ℝ) ^ (7 / 8 : ℝ) :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt)

/-- Counterexample to `arXiv:2305.05565v1`, Appendix B at `k = 0`:
`m(n) = ⌈n ^ (1 / 4)⌉₊` and `p(n) = n ^ (-7 / 8)` (`δ = 7 / 8`) satisfy `IsBernoulliHSRegime`
and `m p ≤ log n`, yet for `ε = 1 / 2` and all `τ > 0`, `1 < α < β`, at `k = 0` and
`mTilde = m n` eventually `Bin(m n, p n).real {⌈(α / β) ^ 0 * τ * expectedDMax⌉₊} < n ^ (-ε)`.
-/
theorem exists_bernoulliHSRegime_not_geom_alg_at_zero :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ), IsBernoulliHSRegime m p δ ∧
      (∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ Real.log (n : ℝ)) ∧ ∃ ε > (0 : ℝ),
        ∀ (τ α β : ℝ), 0 < τ → 1 < α → α < β → ∀ᶠ n : ℕ in atTop,
          β ^ (-(0 + 1 : ℤ)) * (m n : ℝ) ≤ (m n : ℝ) ∧
            (m n : ℝ) ≤ β ^ (-(0 : ℤ)) * (m n : ℝ) ∧
            Bin(m n, p n).real {⌈(α / β) ^ (0 : ℕ) * τ * expectedDMax (m n) n (p n)⌉₊} <
              (n : ℝ) ^ (-ε) := by
  have hmp_le : ∀ᶠ n : ℕ in atTop,
      (mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ) ≤ 2 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_le : (mQuarterCounter n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [mQuarterCounter]
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le,
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [pSevenEighthsWitness_of_ge hn]
    exact (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by
      rw [one_div ((n : ℝ) ^ (7 / 8 : ℝ)), ← Real.rpow_neg hn_pos.le, mul_assoc,
        ← Real.rpow_add hn_pos]; norm_num)
  refine ⟨mQuarterCounter, pSevenEighthsWitness, 7 / 8, ?_, ?_, 1 / 2, by norm_num, ?_⟩
  · rw [isBernoulliHSRegime_def]
    refine ⟨⟨1 / 4, by norm_num, 2, by norm_num, eventually_ceil_rpow_bounds (by norm_num)⟩,
      by norm_num [Set.mem_Ioo], ?_⟩
    filter_upwards [eventually_ge_atTop 16] with n hn
    rw [pSevenEighthsWitness_of_ge hn]
    exact ⟨le_rfl, one_div_le_one_div_of_le (by norm_num) (two_le_rpow_seven_eighths hn)⟩
  · filter_upwards [eventually_ge_atTop 16, hmp_le, (tendsto_const_mul_rpow_neg_atTop_zero 2
        (by norm_num : (0 : ℝ) < 5 / 8)).eventually_le_const one_pos] with n hn hmp hle1
    exact hmp.trans (hle1.trans (one_le_log_of_ge_sixteen hn))
  · intro τ α β hτ _ hαβ
    have hβ1 : 1 < β := by linarith
    filter_upwards [eventually_ge_atTop 16, hmp_le, (tendsto_const_mul_rpow_neg_atTop_zero 2
        (by norm_num : (0 : ℝ) < 1 / 8)).eventually_lt_const one_pos] with n hn hmp_n hlt18
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine ⟨mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by rw [zero_add, zpow_neg_one]; exact inv_le_one_of_one_le₀ hβ1.le), by simp, ?_⟩
    have hr1 : 1 ≤ ⌈(α / β) ^ (0 : ℕ) * τ *
        expectedDMax (mQuarterCounter n) n (pSevenEighthsWitness n)⌉₊ := by
      refine Nat.ceil_pos.mpr ?_
      have hm_pos : (0 : ℝ) < (mQuarterCounter n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (Nat.le_ceil _)
      have hp_pos : 0 < (pSevenEighthsWitness n : ℝ) := by
        rw [pSevenEighthsWitness_of_ge hn]; positivity
      simpa using mul_pos hτ
        ((mul_pos hm_pos hp_pos).trans_le (mul_le_expectedDMax _ (by omega : 1 ≤ n) _))
    exact (binomial_real_singleton_le_mul hr1).trans_lt (hmp_n.trans_lt (lt_of_eq_of_lt
      (by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num)
      (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hn_pos _) hlt18)))

private noncomputable def mThreeQuarterCounter (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊

private noncomputable def pLogThreeQuarterWitness (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else min (1 / 2) (Real.log (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)), by
    split_ifs with hn
    · constructor <;> norm_num
    · have h16 := one_le_log_of_ge_sixteen (not_lt.mp hn)
      exact ⟨le_min (by norm_num) (div_nonneg (by linarith) (by positivity)),
        (min_le_left _ _).trans (by norm_num)⟩⟩

private lemma pLogThreeQuarterWitness_of_ge {n : ℕ} (hn : 16 ≤ n)
    (hle : Real.log (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 2) :
    (pLogThreeQuarterWitness n : ℝ) = Real.log (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by
  change (if n < 16 then _ else min (1 / 2) _) = _
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt), min_eq_right hle]

/-- Counterexample to `arXiv:2305.05565v1`, Appendix B for large `k`
even when `m p = Θ(log n)`: with `m(n) = ⌈n ^ (3 / 4)⌉₊` and `p(n) = log n / n ^ (3 / 4)`
(`δ = 4 / 5`), `IsBernoulliHSRegime` and `log n ≤ m p ≤ 2 log n` hold, yet for `ε = 1 / 4` and
all `τ > 0`, `1 < α < β`, choosing `k n = ⌊(1 / (2 * log β)) * log n⌋₊ ≲ log n` and
`mTilde n = ⌈β ^ (-(k n + 1)) * m n⌉₊` gives `Bin(mTilde n, p n).real {⌈...⌉₊} < n ^ (-ε)`. -/
theorem exists_bernoulliHSRegime_not_geom_alg_large_k :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ), IsBernoulliHSRegime m p δ ∧
      (∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
        (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ)) ∧
      ∃ ε > (0 : ℝ), ∀ (τ α β : ℝ), 0 < τ → 1 < α → α < β →
        ∃ (k mTilde : ℕ → ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          (k n : ℝ) ≤ C * Real.log (n : ℝ) ∧
            β ^ (-(k n + 1 : ℤ)) * (m n : ℝ) ≤ (mTilde n : ℝ) ∧
            (mTilde n : ℝ) ≤ β ^ (-(k n : ℤ)) * (m n : ℝ) ∧
            Bin(mTilde n, p n).real {⌈(α / β) ^ (k n) * τ * expectedDMax (m n) n (p n)⌉₊} <
              (n : ℝ) ^ (-ε) := by
  have hp_ev_half : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 2 :=
    (tendsto_log_div_rpow_atTop_zero (by norm_num : (0 : ℝ) < 3 / 4)).eventually_le_const
      (by norm_num)
  have hmp_theta : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (mThreeQuarterCounter n : ℝ) * (pLogThreeQuarterWitness n : ℝ) ∧
        (mThreeQuarterCounter n : ℝ) * (pLogThreeQuarterWitness n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hp_ev_half] with n hn hle
    have hr_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hceil_le : (mThreeQuarterCounter n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [mThreeQuarterCounter]
      linarith [(Nat.ceil_lt_add_one hr_pos.le).le, Real.one_le_rpow
        (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    rw [pLogThreeQuarterWitness_of_ge hn hle]
    have hp_nn := div_nonneg (log_pos_of_ge_sixteen hn).le hr_pos.le
    exact ⟨(by field_simp [hr_pos.ne'] : Real.log (n : ℝ) = _).le.trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hp_nn),
      (mul_le_mul_of_nonneg_right hceil_le hp_nn).trans_eq (by field_simp [hr_pos.ne'])⟩
  refine ⟨mThreeQuarterCounter, pLogThreeQuarterWitness, 4 / 5, ?_, hmp_theta,
    1 / 4, by norm_num, ?_⟩
  · rw [isBernoulliHSRegime_def]
    refine ⟨⟨3 / 4, by norm_num, 2, by norm_num, eventually_ceil_rpow_bounds (by norm_num)⟩,
      by norm_num [Set.mem_Ioo], ?_⟩
    filter_upwards [eventually_ge_atTop 16, hp_ev_half] with n hn hle
    rw [pLogThreeQuarterWitness_of_ge hn hle]
    exact ⟨(one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (by norm_num))).trans
      (div_le_div_of_nonneg_right (one_le_log_of_ge_sixteen hn) (by positivity)), hle⟩
  · intro τ α β hτ hα hαβ
    have ⟨hβ1, hβ_pos⟩ : 1 < β ∧ 0 < β := ⟨hα.trans hαβ, by linarith⟩
    have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
    let C_k : ℝ := 1 / (2 * Real.log β)
    let k : ℕ → ℕ := fun n ↦ ⌊C_k * Real.log (n : ℝ)⌋₊
    let mTilde : ℕ → ℕ := fun n ↦ ⌈β ^ (-(k n + 1 : ℤ)) * (mThreeQuarterCounter n : ℝ)⌉₊
    refine ⟨k, mTilde, C_k, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 16, hp_ev_half, hmp_theta,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (β / (β - 1)),
      (by simpa using (tendsto_log_div_rpow_atTop_zero
        (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * β) :
          Tendsto (fun n : ℕ ↦ 2 * β * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)))
            atTop (nhds 0)).eventually_lt_const one_pos] with n hn hp_le hmp h14_ge hsmall
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk_le : (k n : ℝ) ≤ C_k * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hβ_negk_ge : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ β ^ (-(k n : ℤ)) := by
      have hk_log := (mul_le_mul_of_nonneg_right hk_le hlogβ_pos.le).trans_eq
        (by dsimp [C_k]; field_simp [hlogβ_pos.ne'] :
          C_k * Real.log (n : ℝ) * Real.log β = 1 / 2 * Real.log (n : ℝ))
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos,
        Real.rpow_def_of_pos hn_pos, ← Real.exp_neg, mul_comm (Real.log β),
        mul_comm (Real.log (n : ℝ)), neg_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    have hβ_negk_le : β ^ (-(k n : ℤ)) ≤ β * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hmul : (1 / 2 : ℝ) * Real.log (n : ℝ) < ((k n : ℝ) + 1) * Real.log β :=
        (by dsimp [C_k]; field_simp [hlogβ_pos.ne'] :
            (1 / 2 : ℝ) * Real.log (n : ℝ) = C_k * Real.log (n : ℝ) * Real.log β).symm ▸
          mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hlogβ_pos
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos, ← Real.exp_neg,
        show β * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          Real.exp (Real.log β - (1 / 2 : ℝ) * Real.log (n : ℝ)) by
          rw [Real.exp_sub, Real.exp_log hβ_pos, Real.rpow_def_of_pos hn_pos, mul_neg,
            Real.exp_neg, mul_comm (Real.log (n : ℝ)), ← div_eq_mul_inv]]
      exact Real.exp_le_exp.mpr (by rw [mul_comm (Real.log β)]; linarith)
    have hmT_ub : (mTilde n : ℝ) ≤ β ^ (-(k n : ℤ)) * (mThreeQuarterCounter n : ℝ) := by
      have hstep : β ^ (-(k n : ℤ)) - β ^ (-(k n + 1 : ℤ)) =
          ((β - 1) / β) * β ^ (-(k n : ℤ)) := by
        rw [show -(k n + 1 : ℤ) = -(k n : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ hβ_pos.ne', zpow_neg_one]; field_simp [hβ_pos.ne']
      have hprod_ge := (mul_le_mul hβ_negk_ge (Nat.le_ceil _) (by positivity)
        (by positivity)).trans_eq' (by rw [← Real.rpow_add hn_pos]; norm_num :
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ))
      have hdiff_ge : 1 ≤ (β ^ (-(k n : ℤ)) - β ^ (-(k n + 1 : ℤ))) *
          (mThreeQuarterCounter n : ℝ) := by
        rw [hstep, mul_assoc]
        exact (by field_simp [hβ_pos.ne', (by linarith : β - 1 ≠ 0)] :
          (1 : ℝ) = ((β - 1) / β) * (β / (β - 1))).trans_le
          (mul_le_mul_of_nonneg_left (h14_ge.trans hprod_ge) (div_pos (by linarith) hβ_pos).le)
      linarith [Nat.ceil_lt_add_one (by positivity :
        0 ≤ β ^ (-(k n + 1 : ℤ)) * (mThreeQuarterCounter n : ℝ))]
    have hr1 : 1 ≤ ⌈(α / β) ^ (k n) * τ *
        expectedDMax (mThreeQuarterCounter n) n (pLogThreeQuarterWitness n)⌉₊ := by
      have hm_pos : (0 : ℝ) < (mThreeQuarterCounter n : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (Nat.le_ceil _)
      have hp_pos : 0 < (pLogThreeQuarterWitness n : ℝ) := by
        rw [pLogThreeQuarterWitness_of_ge hn hp_le]
        exact div_pos (log_pos_of_ge_sixteen hn) (by positivity)
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos (pow_pos (div_pos (by linarith) hβ_pos) _) hτ)
        ((mul_pos hm_pos hp_pos).trans_le (mul_le_expectedDMax _ (by omega : 1 ≤ n) _)))
    have h2 : (mTilde n : ℝ) * (pLogThreeQuarterWitness n : ℝ) ≤
        (2 * β * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
      calc (mTilde n : ℝ) * (pLogThreeQuarterWitness n : ℝ)
          ≤ β ^ (-(k n : ℤ)) * ((mThreeQuarterCounter n : ℝ) * (pLogThreeQuarterWitness n : ℝ)) :=
            by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmT_ub (unitInterval.nonneg _)
        _ ≤ (β * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (2 * Real.log (n : ℝ)) := mul_le_mul hβ_negk_le
            hmp.2 (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)) (by positivity)
        _ = (2 * β * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [show (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) *
              (n : ℝ) ^ (-(1 / 4 : ℝ)) by rw [← Real.rpow_add hn_pos]; norm_num,
              Real.rpow_neg hn_pos.le, ← one_div]; ring
    exact ⟨hk_le, Nat.le_ceil _, hmT_ub, ((binomial_real_singleton_le_mul hr1).trans h2).trans_lt
      (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hn_pos _) hsmall)⟩

end GeomAlgCounterexamples

/-! ### Section 2: Uniform Sharp Repair and Sparse Constant-`τ` Corollary -/

section GeomAlgSharpRepair

private lemma expectedDMax_le_three_mul_div_log_of_exp_ten_le {m n : ℕ} (hn1 : 1 ≤ n)
    (hm : 0 < m) {p : unitInterval} (hp : 0 < (p : ℝ))
    (hb : Real.exp 10 ≤ Real.log (n : ℝ) / ((m : ℝ) * (p : ℝ))) :
    expectedDMax m n p ≤
      3 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m : ℝ) * (p : ℝ))) := by
  set b : ℝ := Real.log (n : ℝ) / ((m : ℝ) * (p : ℝ))
  have hb_pos : 0 < b := (Real.exp_pos 10).trans_le hb
  have hmp_pos : 0 < (m : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hm) hp
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have := mul_pos hb_pos hmp_pos; rwa [div_mul_cancel₀ _ hmp_pos.ne'] at this
  have hlogb_ge10 : 10 ≤ Real.log b := by simpa using Real.log_le_log (Real.exp_pos 10) hb
  have h36_le : (36 : ℝ) ≤ b := thirty_six_le_exp_ten.trans hb
  set bStar : ℝ := (b - 1) / Real.exp 1
  have hbStar_ge : Real.exp 1 ≤ bStar := exp_one_le_four.trans (by
    have h := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ b - 1)
      (Real.exp_pos 1) exp_one_le_four; change _ ≤ bStar at h; linarith)
  set W : ℝ := Real.lambertW bStar
  have hW_lb : Real.log bStar / 2 ≤ W := by
    have h1 : 1 ≤ Real.log bStar := by simpa using Real.log_le_log (Real.exp_pos 1) hbStar_ge
    linarith [Real.log_sub_log_log_le_lambertW hbStar_ge, log_le_half_self (by linarith)]
  have hlogS_lb : Real.log b - 2 ≤ Real.log bStar := by
    have hlog := Real.log_le_log (div_pos hb_pos (by positivity))
      ((by ring : b / (2 * Real.exp 1) = (b / 2) / Real.exp 1).symm ▸
        div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le :
          b / (2 * Real.exp 1) ≤ bStar)
    rw [Real.log_div hb_pos.ne' (by positivity),
      Real.log_mul two_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith [Real.log_le_sub_one_of_pos two_pos]
  have hW_ge : Real.log b / 3 ≤ W := by linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by linarith : 0 < Real.log b / 3) hW_ge
  have hmgf := expectedDMax_le_log_add_mul_div m hn1 p (by positivity : 0 < 1 + W)
  rw [show (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp (1 + W) - 1)) / (1 + W) =
      (1 - 1 / b) * (Real.log (n : ℝ) / W) by
    have hW_eq := Real.exp_lambertW ((neg_nonpos.mpr (Real.exp_nonneg (-1))).trans
      ((Real.exp_pos 1).trans_le hbStar_ge).le) hW_pos.ne'
    change Real.exp W = bStar / W at hW_eq
    have hexp : Real.exp (1 + W) = (b - 1) / W := by
      rw [Real.exp_add, hW_eq]; dsimp [bStar]; field_simp [(Real.exp_pos 1).ne', hW_pos.ne']
    rw [show (m : ℝ) * (p : ℝ) = Real.log (n : ℝ) / b by dsimp [b]; field_simp [hmp_pos.ne'], hexp]
    field_simp [hb_pos.ne', hW_pos.ne', (by positivity : 1 + W ≠ 0)]; ring] at hmgf
  exact (hmgf.trans (mul_le_of_le_one_left (by positivity)
    (sub_le_self 1 (by positivity)))).trans
    ((div_le_div_of_nonneg_left hlog_pos.le (by positivity) hW_ge).trans_eq (by ring))

private lemma exists_geom_alg_constants {D ε' : ℝ} (hD : 0 < D) (hε' : 0 < ε') :
    ∃ α β γ : ℝ, 1 < α ∧ α < β ∧ 1 < γ ∧
      (∀ k : ℕ, (α / β) ^ k * (k : ℝ) * Real.log α ≤ 3 / 2) ∧
      (∀ k : ℕ, (α / β) ^ k * γ * Real.log (β * γ * α ^ k) -
        (α / β) ^ k * γ + β ^ (-(k + 1 : ℤ)) ≤ ε' / (16 * D)) := by
  let η : ℝ := min (1 / 4) (Real.sqrt (ε' / (128 * D)))
  let β : ℝ := 1 + η; let γ : ℝ := 1 + η
  let t : ℝ := min (η / 2) (η * ε' / (96 * D * γ)); let α : ℝ := 1 + t
  have ⟨hη_pos, hη_le⟩ : 0 < η ∧ η ≤ 1 / 4 :=
    ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)), min_le_left _ _⟩
  have ⟨ht_pos, ht_le⟩ : 0 < t ∧ t ≤ η / 2 :=
    ⟨lt_min (half_pos hη_pos) (by positivity), min_le_left _ _⟩
  have ⟨hα1, hαβ, hγ1⟩ : 1 < α ∧ α < β ∧ 1 < γ :=
    ⟨by dsimp [α]; linarith, by dsimp [α, β]; linarith, by dsimp [γ]; linarith⟩
  have ⟨hα_pos, hβ_pos, hγ_pos⟩ : 0 < α ∧ 0 < β ∧ 0 < γ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hdiv_ge : 1 + η / 3 ≤ β / α := (le_div_iff₀ hα_pos).mpr
    (((mul_le_mul_of_nonneg_left (by dsimp [α]; linarith : α ≤ 1 + η / 2)
      (by positivity)).trans_eq (mul_comm _ _)).trans (by dsimp [β]; nlinarith [sq_nonneg η]))
  have hk_bound : ∀ k : ℕ, (α / β) ^ k * (k : ℝ) ≤ 3 / η := fun k ↦ by
    have hmul := mul_le_mul_of_nonneg_left ((by linarith : (k : ℝ) * (η / 3) ≤ 1 + (k : ℝ) *
      (η / 3)).trans ((one_add_mul_le_pow (by linarith : -2 ≤ η / 3) k).trans
      (pow_le_pow_left₀ (by positivity) hdiv_ge k))) (pow_nonneg (div_pos hα_pos hβ_pos).le k)
    rw [← mul_assoc, ← mul_pow, show (α / β) * (β / α) = 1 by field_simp [hα_pos.ne', hβ_pos.ne'],
      one_pow] at hmul
    exact (le_div_iff₀ (by positivity : 0 < η / 3)).mpr hmul |>.trans_eq (by ring)
  have hlogα_le : Real.log α ≤ t := by simpa [α] using Real.log_le_sub_one_of_pos hα_pos
  refine ⟨α, β, γ, hα1, hαβ, hγ1, fun k ↦ (mul_le_mul (hk_bound k) hlogα_le
      (Real.log_nonneg hα1.le) (by positivity)).trans ((mul_le_mul_of_nonneg_left ht_le
      (by positivity)).trans_eq (by field_simp [hη_pos.ne'])), fun k ↦ ?_⟩
  have hlog_eq : Real.log (β * γ * α ^ k) = 2 * Real.log (1 + η) + (k : ℝ) * Real.log α := by
    rw [Real.log_mul (mul_pos hβ_pos hγ_pos).ne' (pow_pos hα_pos k).ne', Real.log_pow,
      show β * γ = (1 + η) ^ 2 by dsimp [β, γ]; ring, Real.log_pow]; push_cast; ring
  have hterm1_nn : 0 ≤ γ * (2 * Real.log (1 + η)) - γ + 1 / β := by
    have h1 : (1 + η) * (1 - (1 + η)⁻¹) = η := by field_simp [hβ_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + η)) (by linarith : 0 ≤ 1 + η)
    have hid : 2 * η - (1 + η) + 1 / (1 + η) = η ^ 2 / (1 + η) := by field_simp [hβ_pos.ne']; ring
    change 0 ≤ (1 + η) * (2 * Real.log (1 + η)) - (1 + η) + 1 / (1 + η)
    linarith [show 0 ≤ η ^ 2 / (1 + η) by positivity]
  have hterm1_ub : γ * (2 * Real.log (1 + η)) - γ + 1 / β ≤ ε' / (16 * D) / 2 := by
    have h2 := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
      (by linarith : 0 < 1 + η)).trans_eq (by ring)) (by linarith : 0 ≤ 1 + η)
    have hid : 2 * ((1 + η) * η) - (1 + η) + 1 / (1 + η) = 2 * η ^ 2 + η ^ 2 / (1 + η) := by
      field_simp [hβ_pos.ne']; ring
    have hdiv : η ^ 2 / (1 + η) ≤ η ^ 2 := div_le_self (sq_nonneg η) (by linarith : 1 ≤ 1 + η)
    have hη2 : η ^ 2 ≤ ε' / (128 * D) := by
      have hsq := pow_le_pow_left₀ hη_pos.le (min_le_right _ _ : η ≤ _) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    change (1 + η) * (2 * Real.log (1 + η)) - (1 + η) + 1 / (1 + η) ≤ _
    linarith [show 4 * (ε' / (128 * D)) = ε' / (16 * D) / 2 by ring,
      show 0 ≤ ε' / (128 * D) by positivity]
  have hterm2_ub : (α / β) ^ k * (k : ℝ) * γ * Real.log α ≤ ε' / (16 * D) / 2 :=
    (by ring : (α / β) ^ k * (k : ℝ) * γ * Real.log α =
        ((α / β) ^ k * (k : ℝ)) * (γ * Real.log α)).symm ▸
      (mul_le_mul (hk_bound k) (mul_le_mul_of_nonneg_left hlogα_le hγ_pos.le)
        (mul_nonneg hγ_pos.le (Real.log_nonneg hα1.le)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ_pos.le)
          (by positivity)).trans_eq (by field_simp [hη_pos.ne', hγ_pos.ne']; ring))
  have hdiv_le : 1 / (α ^ k * β) ≤ 1 / β :=
    one_div_le_one_div_of_le hβ_pos (le_mul_of_one_le_left hβ_pos.le (one_le_pow₀ hα1.le))
  have hratio_le : (α / β) ^ k ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hβ_pos).mpr hαβ.le)
  have hzpow : β ^ (-(k + 1 : ℤ)) = (α / β) ^ k * (1 / (α ^ k * β)) := by
    rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_succ', div_pow]; field_simp [hα_pos.ne', hβ_pos.ne']
  rw [show (α / β) ^ k * γ * Real.log (β * γ * α ^ k) - (α / β) ^ k * γ + β ^ (-(k + 1 : ℤ)) =
      (α / β) ^ k * (γ * (2 * Real.log (1 + η)) - γ + 1 / (α ^ k * β)) +
        (α / β) ^ k * (k : ℝ) * γ * Real.log α by rw [hlog_eq, hzpow]; ring]
  have hpart1 : (α / β) ^ k * (γ * (2 * Real.log (1 + η)) - γ + 1 / (α ^ k * β)) ≤
      ε' / (16 * D) / 2 :=
    ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hratio_le hterm1_nn)).trans (by linarith [hterm1_ub])
  linarith

private lemma exists_geom_alg_schedule_params {α β γ C_E ε' : ℝ}
    (hα1 : 1 < α) (hαβ : α < β) (hγ1 : 1 < γ) (hCE : 1 < C_E) (hε' : 0 < ε')
    (hk_log_bd : ∀ k : ℕ, (α / β) ^ k * (k : ℝ) * Real.log α ≤ 3 / 2) :
    ∃ B₀ τ_sp τ_min τ_max M₀ θ : ℝ,
      Real.exp 10 ≤ B₀ ∧ 0 < τ_sp ∧ 3 * τ_sp ≤ ε' / 16 ∧ 0 < τ_min ∧ τ_min ≤ τ_max ∧
      τ_sp ∈ Set.Icc τ_min τ_max ∧ γ / (B₀ * C_E) ∈ Set.Icc τ_min τ_max ∧
      γ ∈ Set.Icc τ_min τ_max ∧ 0 < M₀ ∧ 96 / ε' ≤ M₀ ∧ θ = Real.log α / Real.log β ∧
      0 < θ ∧ θ < 1 ∧ 1 ≤ τ_min * M₀ ^ θ ∧
      (∀ u : ℝ, B₀ ≤ u → 128 / τ_sp ≤ u / Real.log u) ∧
      (∀ u : ℝ, B₀ ≤ u → ∀ k : ℕ,
        3 * τ_sp * ((α / β) ^ k * |Real.log (3 * β * τ_sp)| +
          (α / β) ^ k * (k : ℝ) * Real.log α) / Real.log u ≤ ε' / 16) := by
  have hβ1 : 1 < β := hα1.trans hαβ
  have ⟨hα_pos, hβ_pos, hγ_pos, hCE_pos⟩ : 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < C_E :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  let τ_sp : ℝ := min (1 / 2) (ε' / 100)
  have hτsp_pos : 0 < τ_sp := lt_min (by norm_num) (by positivity)
  let M_sp : ℝ := 3 * τ_sp * (|Real.log (3 * β * τ_sp)| + 3 / 2)
  let B₀ : ℝ := max (Real.exp 10) (max ((256 / τ_sp) ^ 2) (Real.exp (16 * M_sp / ε')))
  have ⟨hB₀_e10, hB₀_sq, hB₀_exp⟩ :
      Real.exp 10 ≤ B₀ ∧ (256 / τ_sp) ^ 2 ≤ B₀ ∧ Real.exp (16 * M_sp / ε') ≤ B₀ :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  let τ_min : ℝ := min τ_sp (γ / (B₀ * C_E)); let τ_max : ℝ := max τ_sp γ
  have hτmin_pos : 0 < τ_min := lt_min hτsp_pos (by positivity)
  have hγ_div_le : γ / (B₀ * C_E) ≤ γ :=
    div_le_self hγ_pos.le (by nlinarith [thirty_six_le_exp_ten.trans hB₀_e10])
  let θ : ℝ := Real.log α / Real.log β
  have ⟨hθ_pos, hθ_lt1⟩ : 0 < θ ∧ θ < 1 :=
    ⟨div_pos (Real.log_pos hα1) (Real.log_pos hβ1),
      (div_lt_one (Real.log_pos hβ1)).mpr (Real.log_lt_log hα_pos hαβ)⟩
  let M₀ : ℝ := max (96 / ε') ((1 / τ_min) ^ (1 / θ))
  have hM_pow : 1 ≤ τ_min * M₀ ^ θ := (div_le_iff₀' hτmin_pos).mp (by
    have hpow := Real.rpow_le_rpow (by positivity)
      (le_max_right (96 / ε') ((1 / τ_min) ^ (1 / θ))) hθ_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hpow)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (Real.exp_pos 10) hB₀_e10
  have hu_sq : ∀ u : ℝ, B₀ ≤ u → 128 / τ_sp ≤ u / Real.log u := fun u hu ↦ by
    have hu_pos : 0 < u := hB₀_pos.trans_le hu
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsqrt_lb : 256 / τ_sp ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 256 / τ_sp)]
      exact Real.sqrt_le_sqrt (hB₀_sq.trans hu)
    calc 128 / τ_sp = (256 / τ_sp) / 2 := by ring
      _ ≤ Real.sqrt u / 2 := div_le_div_of_nonneg_right hsqrt_lb zero_le_two
      _ = u / (2 * Real.sqrt u) := by field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hu_pos.le]
      _ ≤ u / Real.log u := div_le_div_of_nonneg_left hu_pos.le
          (Real.log_pos (by linarith [thirty_six_le_exp_ten.trans hB₀_e10]))
          (by linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hu_pos.le])
  have hu_sp : ∀ u : ℝ, B₀ ≤ u → ∀ k : ℕ,
      3 * τ_sp * ((α / β) ^ k * |Real.log (3 * β * τ_sp)| +
        (α / β) ^ k * (k : ℝ) * Real.log α) / Real.log u ≤ ε' / 16 := fun u hu k ↦ by
    have hlogu_pos : 0 < Real.log u :=
      Real.log_pos (by linarith [thirty_six_le_exp_ten.trans hB₀_e10])
    have hMsp_bd : 3 * τ_sp * ((α / β) ^ k * |Real.log (3 * β * τ_sp)| +
        (α / β) ^ k * (k : ℝ) * Real.log α) ≤ M_sp := by
      have h1 := mul_le_of_le_one_left (abs_nonneg (Real.log (3 * β * τ_sp)))
        (pow_le_one₀ (by positivity) ((div_le_one hβ_pos).mpr hαβ.le) : (α / β) ^ k ≤ 1)
      dsimp [M_sp]; exact mul_le_mul_of_nonneg_left (by linarith [hk_log_bd k]) (by positivity)
    have hlogB₀_lb : 16 * M_sp / ε' ≤ Real.log u :=
      (by simpa using Real.log_le_log (Real.exp_pos _) hB₀_exp :
        16 * M_sp / ε' ≤ Real.log B₀).trans (Real.log_le_log hB₀_pos hu)
    refine (div_le_div_of_nonneg_right hMsp_bd hlogu_pos.le).trans ?_
    rcases (by positivity : 0 ≤ M_sp).eq_or_lt with h0 | _
    · rw [← h0, zero_div]; positivity
    · rw [div_le_iff₀ hlogu_pos]
      have := mul_le_mul_of_nonneg_left hlogB₀_lb (by positivity : 0 ≤ ε' / 16)
      rw [show ε' / 16 * (16 * M_sp / ε') = M_sp by field_simp [hε'.ne']] at this; linarith
  exact ⟨B₀, τ_sp, τ_min, τ_max, M₀, θ, hB₀_e10, hτsp_pos,
    (by linarith [min_le_right (1 / 2) (ε' / 100)]), hτmin_pos,
    (min_le_left _ _).trans (le_max_left _ _), ⟨min_le_left _ _, le_max_left _ _⟩,
    ⟨min_le_right _ _, hγ_div_le.trans (le_max_right _ _)⟩,
    ⟨(min_le_right _ _).trans hγ_div_le, le_max_right _ _⟩,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_left _ _, rfl,
    hθ_pos, hθ_lt1, hM_pow, hu_sq, hu_sp⟩

private lemma binomial_real_singleton_ge_exp_neg_of_bounds
    {a b ε' L : ℝ} {p : unitInterval} {mTilde : ℕ}
    (ha : 0 < a) (hb : 1 ≤ b) (hp_pos : 0 < (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hmT_lb : ⌈a⌉₊ ≤ mTilde) (hmT_ub : (mTilde : ℝ) * (p : ℝ) ≤ (⌈b⌉₊ : ℝ))
    (h2r2 : 2 * (⌈b⌉₊ : ℝ) ^ 2 ≤ a) (hap_le_b : a * (p : ℝ) ≤ b)
    (hmain : b * Real.log (b / (a * (p : ℝ))) - b + a * (p : ℝ) ≤ (ε' / 8) * L)
    (herr_r : Real.log (2 * Real.exp 1 * (⌈b⌉₊ : ℝ)) ≤ (ε' / 16) * L)
    (herr_log : Real.log (b / (a * (p : ℝ))) ≤ (ε' / 16) * L)
    (h2_le : 2 ≤ (ε' / 16) * L) (herr_p2 : 4 * (a * (p : ℝ)) * (p : ℝ) ≤ (ε' / 16) * L) :
    Real.exp (-ε' * L) ≤ Bin(mTilde, p).real {⌈b⌉₊} := by
  set m₁ : ℕ := ⌈a⌉₊; set r : ℕ := ⌈b⌉₊
  have hr1 : 1 ≤ r := Nat.ceil_pos.mpr (by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_ge_b : b ≤ (r : ℝ) := Nat.le_ceil b
  have hr_lt_b1 : (r : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm₁_ge_a : a ≤ (m₁ : ℝ) := Nat.le_ceil a
  have hm₁_le_2a : (m₁ : ℝ) ≤ 2 * a := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hr1)
    linarith [Nat.ceil_lt_add_one ha.le, h2r2]
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := lt_of_lt_of_le ha hm₁_ge_a
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have hexp_1p : Real.exp (-(m₁ : ℝ) * (p : ℝ) / (1 - (p : ℝ))) ≤ (1 - (p : ℝ)) ^ m₁ := by
    have hinv : 1 / (1 - (p : ℝ)) ≤ Real.exp ((p : ℝ) / (1 - (p : ℝ))) := by
      have hid : (p : ℝ) / (1 - (p : ℝ)) + 1 = 1 / (1 - (p : ℝ)) := by
        field_simp [h1p_pos.ne']; ring
      linarith [Real.add_one_le_exp ((p : ℝ) / (1 - (p : ℝ)))]
    exact (by rw [← Real.exp_nat_mul]; congr 1; ring :
        Real.exp (-(m₁ : ℝ) * (p : ℝ) / (1 - (p : ℝ))) =
          (Real.exp (-((p : ℝ) / (1 - (p : ℝ))))) ^ m₁).symm ▸
      pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [Real.exp_neg]; simpa [one_div] using inv_anti₀ (one_div_pos.mpr h1p_pos) hinv) m₁
  set T : ℝ := (1 / (2 * Real.exp 1 * (r : ℝ))) * (a * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r *
    Real.exp (-(m₁ : ℝ) * (p : ℝ) / (1 - (p : ℝ)))
  have hT_pos : 0 < T := by positivity
  have hT_le_mT : T ≤ Bin(mTilde, p).real {r} := by
    have h1_sub : 1 / 2 ≤ 1 - (r : ℝ) ^ 2 / (m₁ : ℝ) := by
      rw [le_sub_comm, div_le_iff₀ hm₁_pos]; linarith [h2r2.trans hm₁_ge_a]
    have hcoef : 1 / (2 * Real.exp 1 * (r : ℝ)) ≤
        (1 - (r : ℝ) ^ 2 / (m₁ : ℝ)) / (Real.exp 1 * (r : ℝ)) :=
      (by ring : 1 / (2 * Real.exp 1 * (r : ℝ)) = (1 / 2) / (Real.exp 1 * (r : ℝ))).symm ▸
        div_le_div_of_nonneg_right h1_sub (by positivity)
    have hpow_a : (a * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r ≤
        ((m₁ : ℝ) * Real.exp 1 * (p : ℝ) / (r : ℝ)) ^ r :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₁_ge_a (Real.exp_pos 1).le)
          hp_pos.le) hr_pos.le) r
    have hpow_1p : (1 - (p : ℝ)) ^ m₁ ≤ (1 - (p : ℝ)) ^ (m₁ - r) :=
      pow_le_pow_of_le_one h1p_pos.le (sub_le_self 1 hp_pos.le) (Nat.sub_le m₁ r)
    exact ((mul_le_mul (mul_le_mul hcoef hpow_a (by positivity) (by positivity))
      (hexp_1p.trans hpow_1p) (Real.exp_pos _).le (by positivity)).trans
        (binomial_real_singleton_ge_of_sq_le hr1
          (by exact_mod_cast (by nlinarith : (r : ℝ) ^ 2 ≤ (m₁ : ℝ))) p)).trans
        (binomial_real_singleton_mono_left hmT_lb hmT_ub)
  have hlogT : Real.log T =
      -(b * Real.log (b / (a * (p : ℝ))) - b + a * (p : ℝ)) - Real.log (2 * Real.exp 1 * (r : ℝ)) -
        ((r : ℝ) - b) * Real.log (b / (a * (p : ℝ))) - (r : ℝ) * Real.log ((r : ℝ) / b) +
        ((r : ℝ) - b) - ((m₁ : ℝ) - a) * (p : ℝ) - (m₁ : ℝ) * (p : ℝ) ^ 2 / (1 - (p : ℝ)) := by
    dsimp [T]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow, Real.log_exp]
    have h12 : Real.log (a * Real.exp 1 * (p : ℝ) / (r : ℝ)) =
        1 - Real.log (b / (a * (p : ℝ))) - Real.log ((r : ℝ) / b) := by
      rw [show a * Real.exp 1 * (p : ℝ) / (r : ℝ) =
          Real.exp 1 / ((b / (a * (p : ℝ))) * ((r : ℝ) / b)) by
          field_simp [ha.ne', hp_pos.ne', (by linarith : b ≠ 0)],
        Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by positivity)]; ring
    have h3 : -(m₁ : ℝ) * (p : ℝ) / (1 - (p : ℝ)) =
        -a * (p : ℝ) - ((m₁ : ℝ) - a) * (p : ℝ) - (m₁ : ℝ) * (p : ℝ) ^ 2 / (1 - (p : ℝ)) := by
      field_simp [h1p_pos.ne']; ring
    rw [h12, h3]; ring
  have herr_rb_log : ((r : ℝ) - b) * Real.log (b / (a * (p : ℝ))) ≤ (ε' / 16) * L :=
    (mul_le_of_le_one_left (Real.log_nonneg ((one_le_div (mul_pos ha hp_pos)).mpr hap_le_b))
      (by linarith)).trans herr_log
  have herr_r_log : (r : ℝ) * Real.log ((r : ℝ) / b) ≤ (ε' / 16) * L := by
    have hrb_le2 : (r : ℝ) / b ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hmul : (r : ℝ) * ((r : ℝ) / b - 1) ≤ 2 := by
      rw [show (r : ℝ) * ((r : ℝ) / b - 1) = ((r : ℝ) / b) * ((r : ℝ) - b) by
        field_simp [(by linarith : b ≠ 0)]]
      nlinarith [div_nonneg hr_pos.le (by linarith : 0 ≤ b)]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr_pos (by linarith)))
      hr_pos.le).trans (hmul.trans h2_le)
  have herr_ma : ((m₁ : ℝ) - a) * (p : ℝ) ≤ (ε' / 16) * L :=
    (mul_le_mul (by linarith [Nat.ceil_lt_add_one ha.le]) (unitInterval.le_one p) hp_pos.le
      zero_le_one).trans (by linarith)
  have herr_mp2 : (m₁ : ℝ) * (p : ℝ) ^ 2 / (1 - (p : ℝ)) ≤ (ε' / 16) * L := by
    have hdiv := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hm₁_le_2a (sq_nonneg (p : ℝ))) (by norm_num)
      (by linarith : (1 / 2 : ℝ) ≤ 1 - (p : ℝ))
    linarith [show 2 * a * (p : ℝ) ^ 2 / (1 / 2) = 4 * (a * (p : ℝ)) * (p : ℝ) by ring]
  exact (Real.exp_le_exp.mpr (by rw [hlogT]; linarith)).trans
    ((Real.exp_log hT_pos).le.trans hT_le_mT)

private lemma eventually_geom_alg_core
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ D ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hD_pos : 0 < D)
    (hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ))
    (hε : 0 < ε) :
    ∃ M₀ > (0 : ℝ), ∃ α > (1 : ℝ), ∃ β > α, ∃ τ_min > (0 : ℝ), ∃ τ_max ≥ τ_min,
      ∃ B₀ ≥ Real.exp 10, ∃ τ_sp ∈ Set.Icc τ_min τ_max,
        ∃ τ : ℕ → ℝ, (∀ n, τ n ∈ Set.Icc τ_min τ_max) ∧
          (∀ᶠ n : ℕ in atTop,
            B₀ ≤ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)) → τ n = τ_sp) ∧
          (∀ᶠ n : ℕ in atTop,
            M₀ ≤ expectedDMax (m n) n (p n) →
              ∀ (k mTilde : ℕ),
                β ^ k ≤ expectedDMax (m n) n (p n) →
                β ^ (-(k + 1 : ℤ)) * (m n : ℝ) ≤ (mTilde : ℝ) →
                (mTilde : ℝ) ≤ β ^ (-(k : ℤ)) * (m n : ℝ) →
                (n : ℝ) ^ (-ε) ≤
                  Bin(mTilde, p n).real {⌈(α / β) ^ k * τ n * expectedDMax (m n) n (p n)⌉₊}) := by
  obtain ⟨ε', hε'_pos, hε'_le, _⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hexp1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  obtain ⟨C_E, hCE_gt1, hCE_eq⟩ : ∃ C_E : ℝ, 1 < C_E ∧ C_E = 1 + D * (Real.exp 1 - 1) :=
    ⟨1 + D * (Real.exp 1 - 1), by nlinarith, rfl⟩
  have hCE_pos : 0 < C_E := zero_lt_one.trans hCE_gt1
  obtain ⟨α, β, γ, hα1, hαβ, hγ1, hk_log_bd, hthresh_bd⟩ :=
    exists_geom_alg_constants hD_pos hε'_pos
  have ⟨hβ1, hα_pos, hβ_pos, hγ_pos⟩ : 1 < β ∧ 0 < α ∧ 0 < β ∧ 0 < γ :=
    ⟨hα1.trans hαβ, by linarith, by linarith, by linarith⟩
  obtain ⟨B₀, τ_sp, τ_min, τ_max, M₀, θ, hB₀_e10, hτsp_pos, hτsp_le,
    hτmin_pos, hτmin_le_max, hτsp_mem, hγ_div_mem, hγ_mem, hM₀_pos, hM₀_ge96, hθ_eq, hθ_pos,
    hθ_lt1, hM_pow, hu_sq, hu_sp⟩ :=
    exists_geom_alg_schedule_params hα1 hαβ hγ1 hCE_gt1 hε'_pos hk_log_bd
  have hτmax_pos : 0 < τ_max := hτmin_pos.trans_le hτmin_le_max
  let τ₀ : ℕ → ℝ := fun n ↦
    if B₀ ≤ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)) then τ_sp
    else γ * ((m n : ℝ) * (p n : ℝ)) / expectedDMax (m n) n (p n)
  let τ : ℕ → ℝ := fun n ↦ max τ_min (min τ_max (τ₀ n))
  have hτ_mem : ∀ n, τ n ∈ Set.Icc τ_min τ_max := fun n ↦
    ⟨le_max_left _ _, max_le hτmin_le_max (min_le_left _ _)⟩
  obtain ⟨c, hc, _, _, hm_bd⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hp0 : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_log_div_rpow_atTop_zero hc).const_mul (D / c))
      (Eventually.of_forall fun n ↦ unitInterval.nonneg (p n)) ?_
    filter_upwards [eventually_ge_atTop 16, hm_bd, h.eventually_m_pos, hD] with n hn hmn hm_pos hDn
    exact (((le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mpr hDn).trans
      (div_le_div_of_nonneg_left (mul_nonneg hD_pos.le (log_pos_of_ge_sixteen hn).le)
        (by positivity) hmn.1)).trans_eq (by ring)
  refine ⟨M₀, hM₀_pos, α, hα1, β, hαβ, τ_min, hτmin_pos, τ_max, hτmin_le_max, B₀, hB₀_e10,
    τ_sp, hτsp_mem, τ, hτ_mem, Eventually.of_forall fun n hb ↦ by
      dsimp [τ, τ₀]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hb hnot),
        min_eq_right hτsp_mem.2, max_eq_right hτsp_mem.1], ?_⟩
  have hr2_zero : Tendsto (fun n : ℕ ↦ (2 * (τ_max * C_E + 1) ^ 2 * (β * C_E / c)) *
      (Real.log (n : ℝ) / (n : ℝ) ^ (c / 3)) ^ 3) atTop (nhds 0) := by
    simpa using ((tendsto_log_div_rpow_atTop_zero (by positivity : 0 < c / 3)).pow 3).const_mul
      (2 * (τ_max * C_E + 1) ^ 2 * (β * C_E / c))
  filter_upwards [eventually_ge_atTop 16, hm_bd, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
    h.eventually_m_pos, h.eventually_p_pos, hD, expectedDMax_ge_sparse_const h,
    hp0.eventually_le_const (by positivity : 0 < ε' / (64 * D)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (32 / ε'),
    eventually_log_mul_log_le_mul_log
      (by positivity : 0 < 2 * Real.exp 1 * (τ_max * C_E + 1)) (by positivity : 0 < ε' / 16),
    eventually_log_mul_log_le_mul_log
      (by positivity : 0 < max (β * τ_sp * C_E ^ 2) (β * γ * C_E))
      (by positivity : 0 < ε' / 32), hr2_zero.eventually_le_const one_pos] with
    n hn hmn hpn hm_pos hp_pos hDn hsp_ge hp_eps hlog_ge herr_r_bd herr_log_bd hr2_bd
  intro hM₀_le k mTilde hβk hmT_lb hmT_ub
  have ⟨hn1, hn_pos⟩ : 1 ≤ n ∧ (0 : ℝ) < (n : ℝ) :=
    ⟨by omega, by exact_mod_cast (by omega : 0 < n)⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen hn
  have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos hm_pos_r hp_pos
  set E := expectedDMax (m n) n (p n)
  have hE_pos : 0 < E := hM₀_pos.trans_le hM₀_le
  have hE_ge_mp : (m n : ℝ) * (p n : ℝ) ≤ E := mul_le_expectedDMax (m n) hn1 (p n)
  have hE_le_CE : E ≤ C_E * Real.log (n : ℝ) := by
    have hmgf := expectedDMax_le_log_add_mul_div (m n) hn1 (p n) one_pos
    rw [div_one] at hmgf
    calc E ≤ Real.log (n : ℝ) + D * Real.log (n : ℝ) * (Real.exp 1 - 1) := by
          linarith [mul_le_mul_of_nonneg_right hDn (sub_nonneg.mpr hexp1_gt1.le)]
      _ = C_E * Real.log (n : ℝ) := by rw [hCE_eq]; ring
  set b_n : ℝ := Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  have hb_n_pos : 0 < b_n := div_pos hlog_pos hmp_pos
  have hτ_ge_min := (hτ_mem n).1; have hτ_le_max := (hτ_mem n).2
  set a : ℝ := β ^ (-(k + 1 : ℤ)) * (m n : ℝ); set b : ℝ := (α / β) ^ k * τ n * E
  have ha_pos : 0 < a := mul_pos (zpow_pos hβ_pos _) hm_pos_r
  have hαβ_k_le1 : (α / β) ^ k ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hβ_pos).mpr hαβ.le)
  have hb_ge1 : 1 ≤ b := by
    have hpow_eq : E ^ (θ - 1) ≤ (α / β) ^ k := by
      have h1 : (β ^ k : ℝ) ^ (θ - 1) = (α / β) ^ k := by
        rw [← Real.rpow_natCast β k, ← Real.rpow_mul hβ_pos.le, Real.rpow_def_of_pos hβ_pos,
          ← Real.rpow_natCast (α / β) k, Real.rpow_def_of_pos (div_pos hα_pos hβ_pos)]
        congr 1; rw [Real.log_div hα_pos.ne' hβ_pos.ne', hθ_eq]
        field_simp [(Real.log_pos hβ1).ne']
      rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (pow_pos hβ_pos k) hβk (by linarith)
    have heq : E ^ (θ - 1) * E = E ^ θ := by
      nth_rw 2 [← Real.rpow_one E]; rw [← Real.rpow_add hE_pos, sub_add_cancel]
    calc (1 : ℝ) ≤ τ_min * M₀ ^ θ := hM_pow
      _ ≤ τ_min * E ^ θ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hM₀_pos.le hM₀_le hθ_pos.le) hτmin_pos.le
      _ = E ^ (θ - 1) * τ_min * E := by rw [← heq]; ring
      _ ≤ (α / β) ^ k * τ n * E := mul_le_mul_of_nonneg_right
          (mul_le_mul hpow_eq hτ_ge_min hτmin_pos.le (by positivity)) hE_pos.le
  have hr_lt_ub : (⌈b⌉₊ : ℝ) < (τ_max * C_E + 1) * Real.log (n : ℝ) := by
    have hb_ub : b ≤ τ_max * C_E * Real.log (n : ℝ) :=
      (mul_le_mul (mul_le_mul hαβ_k_le1 hτ_le_max (hτmin_pos.le.trans hτ_ge_min) zero_le_one)
        hE_le_CE hE_pos.le (by positivity)).trans_eq (by ring)
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ b), hlog1]
  have h2r2_le_a : 2 * (⌈b⌉₊ : ℝ) ^ 2 ≤ a := by
    have ha_lb : (c / (β * C_E)) * ((n : ℝ) ^ c / Real.log (n : ℝ)) ≤ a := by
      rw [show (c / (β * C_E)) * ((n : ℝ) ^ c / Real.log (n : ℝ)) =
          (c * (n : ℝ) ^ c) / (β * (C_E * Real.log (n : ℝ))) by ring,
        show a = (m n : ℝ) / β ^ (k + 1 : ℕ) by
          dsimp [a]; rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, inv_mul_eq_div]]
      exact div_le_div₀ (by positivity) hmn.1 (pow_pos hβ_pos (k + 1))
        (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (hβk.trans hE_le_CE) hβ_pos.le)
    have hr2_ub : 2 * (⌈b⌉₊ : ℝ) ^ 2 ≤ 2 * (τ_max * C_E + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_lt_ub.le 2; rw [mul_pow] at hsq; linarith
    rw [← show (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ c =
        (Real.log (n : ℝ) / (n : ℝ) ^ (c / 3)) ^ 3 by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (c / 3)) 3, ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring] at hr2_bd
    have hnc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    exact hr2_ub.trans ((((mul_le_mul_of_nonneg_left hr2_bd (by positivity :
        0 ≤ (c / (β * C_E)) * ((n : ℝ) ^ c / Real.log (n : ℝ)))).trans_eq (mul_one _)).trans_eq'
      (by field_simp [hc.ne', hβ_pos.ne', hCE_pos.ne', hnc_pos.ne', hlog_pos.ne'])).trans ha_lb)
  have hαk_le : α ^ k ≤ C_E * Real.log (n : ℝ) :=
    (pow_le_pow_left₀ hα_pos.le hαβ.le k).trans (hβk.trans hE_le_CE)
  have ha_le_b_of_mp : (m n : ℝ) * (p n : ℝ) ≤ τ n * E → a * (p n : ℝ) ≤ b := fun hmp_le_τE ↦ by
    have h1 : a ≤ β ^ (-(k : ℤ)) * (m n : ℝ) := by
      dsimp [a]
      rw [show -(k + 1 : ℤ) = -(k : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hβ_pos.ne', zpow_neg_one]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zpow_nonneg hβ_pos.le _)
        (inv_le_one_of_one_le₀ hβ1.le)) hm_pos_r.le
    have h2 : β ^ (-(k : ℤ)) * ((m n : ℝ) * (p n : ℝ)) ≤ b := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hα1.le hβ_pos.le) k) hmp_le_τE hmp_pos.le
        (by positivity)).trans_eq (by dsimp [b]; ring)
    exact ((mul_le_mul_of_nonneg_right h1 hp_pos.le).trans_eq (by ring)).trans h2
  have hmain_and_err : (m n : ℝ) * (p n : ℝ) ≤ τ n * E ∧ a * (p n : ℝ) ≤ b ∧
      b * Real.log (b / (a * (p n : ℝ))) - b + a * (p n : ℝ) ≤ (ε' / 8) * Real.log (n : ℝ) ∧
      Real.log (b / (a * (p n : ℝ))) ≤ (ε' / 16) * Real.log (n : ℝ) := by
    by_cases hsp : B₀ ≤ b_n
    · have hτ_sp : τ n = τ_sp := by
        dsimp [τ, τ₀]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hsp hnot),
          min_eq_right hτsp_mem.2, max_eq_right hτsp_mem.1]
      have hlog_bn_ge10 : 10 ≤ Real.log b_n := by
        have := Real.log_le_log (Real.exp_pos 10) (hB₀_e10.trans hsp); rwa [Real.log_exp] at this
      have hlog_bn_pos : 0 < Real.log b_n := by linarith
      have hsparse_pt : (m n : ℝ) * (p n : ℝ) ≤ Real.exp (-10) * Real.log (n : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hmp_pos).mp (hB₀_e10.trans hsp))
          (Real.exp_pos (-10)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
      have hmp_eq : (m n : ℝ) * (p n : ℝ) = Real.log (n : ℝ) / b_n := by
        dsimp [b_n]; field_simp [hmp_pos.ne']
      have hmp_le_τE : (m n : ℝ) * (p n : ℝ) ≤ τ n * E := by
        have hdiv_le : 1 / b_n ≤ (τ_sp / 128) / Real.log b_n := by
          have := hu_sq b_n hsp
          rw [le_div_iff₀ hlog_bn_pos, div_mul_eq_mul_div, div_le_iff₀ hτsp_pos] at this
          rw [div_div, div_le_div_iff₀ hb_n_pos (by positivity)]; linarith
        rw [hτ_sp, hmp_eq]
        calc Real.log (n : ℝ) / b_n = Real.log (n : ℝ) * (1 / b_n) := (mul_one_div _ _).symm
          _ ≤ Real.log (n : ℝ) * ((τ_sp / 128) / Real.log b_n) :=
              mul_le_mul_of_nonneg_left hdiv_le hlog_pos.le
          _ = τ_sp * ((1 / 128 : ℝ) * (Real.log (n : ℝ) / Real.log b_n)) := by ring
          _ ≤ τ_sp * E := mul_le_mul_of_nonneg_left (hsp_ge hsparse_pt) hτsp_pos.le
      have hap_le_b := ha_le_b_of_mp hmp_le_τE
      have hE_ub3 : E ≤ 3 * Real.log (n : ℝ) / Real.log b_n :=
        expectedDMax_le_three_mul_div_log_of_exp_ten_le hn1 hm_pos hp_pos (hB₀_e10.trans hsp)
      have hid_ratio : b / (a * (p n : ℝ)) = β * α ^ k * τ_sp * (E / Real.log (n : ℝ)) * b_n := by
        dsimp [a, b]; rw [hτ_sp, mul_assoc _ (m n : ℝ) (p n : ℝ), hmp_eq,
          show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ', div_pow]
        field_simp [hβ_pos.ne', hlog_pos.ne', hb_n_pos.ne']
      refine ⟨hmp_le_τE, hap_le_b, ?_, ?_⟩
      · have hE_div : E / Real.log (n : ℝ) ≤ 3 :=
          ((div_le_div_of_nonneg_right hE_ub3 hlog_pos.le).trans_eq
              (by field_simp [hlog_pos.ne', hlog_bn_pos.ne'] :
                3 * Real.log (n : ℝ) / Real.log b_n / Real.log (n : ℝ) = 3 / Real.log b_n)).trans
            ((div_le_div_of_nonneg_left zero_le_three zero_lt_one (by linarith)).trans_eq
              (div_one 3))
        have hratio_ub : b / (a * (p n : ℝ)) ≤ 3 * β * τ_sp * α ^ k * b_n :=
          hid_ratio.symm ▸ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE_div (by positivity)) hb_n_pos.le).trans_eq (by ring)
        have hlog_ub : Real.log (b / (a * (p n : ℝ))) ≤
            |Real.log (3 * β * τ_sp)| + (k : ℝ) * Real.log α + Real.log b_n := by
          have h1 := Real.log_le_log (div_pos (by linarith) (mul_pos ha_pos hp_pos)) hratio_ub
          rw [Real.log_mul (by positivity) hb_n_pos.ne',
            Real.log_mul (by positivity) (pow_pos hα_pos k).ne', Real.log_pow] at h1
          linarith [le_abs_self (Real.log (3 * β * τ_sp))]
        have hb_le3 : b ≤ (α / β) ^ k * τ_sp * (3 * Real.log (n : ℝ) / Real.log b_n) := by
          dsimp [b]; rw [hτ_sp]; exact mul_le_mul_of_nonneg_left hE_ub3 (by positivity)
        have hmul1 := mul_le_mul hb_le3 hlog_ub
          (Real.log_nonneg ((one_le_div (mul_pos ha_pos hp_pos)).mpr hap_le_b)) (by positivity)
        rw [show ((α / β) ^ k * τ_sp * (3 * Real.log (n : ℝ) / Real.log b_n)) *
              (|Real.log (3 * β * τ_sp)| + (k : ℝ) * Real.log α + Real.log b_n) =
            (3 * τ_sp * ((α / β) ^ k * |Real.log (3 * β * τ_sp)| +
              (α / β) ^ k * (k : ℝ) * Real.log α) / Real.log b_n) * Real.log (n : ℝ) +
            3 * τ_sp * (α / β) ^ k * Real.log (n : ℝ) by field_simp [hlog_bn_pos.ne']] at hmul1
        have hterm1 := mul_le_mul_of_nonneg_right (hu_sp b_n hsp k) hlog_pos.le
        have hterm2 := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
          hαβ_k_le1).trans (by linarith : 3 * τ_sp ≤ ε' / 16)) hlog_pos.le
        linarith
      · have hub : b / (a * (p n : ℝ)) ≤ ((β * τ_sp * C_E ^ 2) * Real.log (n : ℝ)) * b_n :=
          hid_ratio.symm ▸ (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hαk_le hβ_pos.le) hτsp_pos.le)
            ((div_le_iff₀ hlog_pos).mpr hE_le_CE) (by positivity) (by positivity))
            hb_n_pos.le).trans_eq (by ring)
        have hlog1_le := Real.log_le_log (div_pos (by linarith) (mul_pos ha_pos hp_pos)) hub
        rw [Real.log_mul (by positivity) hb_n_pos.ne'] at hlog1_le
        have hlog_pre := (Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)).trans herr_log_bd
        have hlog_bn_le : Real.log b_n ≤ (ε' / 32) * Real.log (n : ℝ) := by
          have h2 := (mul_le_mul_of_nonneg_right (hM₀_ge96.trans hM₀_le) hlog_bn_pos.le).trans
            ((le_div_iff₀ hlog_bn_pos).mp hE_ub3)
          have h3 := (by field_simp [hε'_pos.ne'] :
              Real.log b_n = (ε' / 96) * ((96 / ε') * Real.log b_n)).le.trans
            (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε' / 96))
          linarith
        linarith
    · push Not at hsp
      have hmp_lb : Real.log (n : ℝ) / B₀ ≤ (m n : ℝ) * (p n : ℝ) :=
        (div_le_iff₀ (by linarith : 0 < B₀)).mpr (by linarith [(div_lt_iff₀ hmp_pos).mp hsp])
      have hlow : τ_min ≤ γ * ((m n : ℝ) * (p n : ℝ)) / E :=
        hγ_div_mem.1.trans ((by field_simp [(by linarith : 0 < B₀), hCE_pos.ne', hlog_pos.ne'] :
            γ / (B₀ * C_E) = γ * (Real.log (n : ℝ) / B₀) / (C_E * Real.log (n : ℝ))).symm ▸
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmp_lb hγ_pos.le) hE_pos hE_le_CE)
      have hhigh : γ * ((m n : ℝ) * (p n : ℝ)) / E ≤ τ_max :=
        ((div_le_iff₀ hE_pos).mpr (mul_le_mul_of_nonneg_left hE_ge_mp hγ_pos.le)).trans hγ_mem.2
      have hτ_th : τ n = γ * ((m n : ℝ) * (p n : ℝ)) / E := by
        dsimp [τ, τ₀]; rw [ite_eq_right_iff.mpr (fun hbad ↦ absurd hbad (not_le.mpr hsp)),
          min_eq_right hhigh, max_eq_right hlow]
      have hmp_le_τE : (m n : ℝ) * (p n : ℝ) ≤ τ n * E := by
        rw [hτ_th, div_mul_cancel₀ _ hE_pos.ne']; exact le_mul_of_one_le_left hmp_pos.le hγ1.le
      have hb_eq : b = (α / β) ^ k * γ * ((m n : ℝ) * (p n : ℝ)) := by
        dsimp [b]; rw [hτ_th]; field_simp [hE_pos.ne']
      have hratio_eq : b / (a * (p n : ℝ)) = β * γ * α ^ k := by
        rw [hb_eq]; dsimp [a]; rw [mul_assoc _ (m n : ℝ) (p n : ℝ),
          show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ', div_pow]
        field_simp [hβ_pos.ne', hm_pos_r.ne', hp_pos.ne']
      have hid : b * Real.log (b / (a * (p n : ℝ))) - b + a * (p n : ℝ) =
          ((m n : ℝ) * (p n : ℝ)) * ((α / β) ^ k * γ * Real.log (β * γ * α ^ k) -
            (α / β) ^ k * γ + β ^ (-(k + 1 : ℤ))) := by rw [hratio_eq, hb_eq]; dsimp [a]; ring
      have hterm_nn : 0 ≤ (α / β) ^ k * γ * Real.log (β * γ * α ^ k) - (α / β) ^ k * γ +
          β ^ (-(k + 1 : ℤ)) := by
        have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
          (div_pos (by linarith : 0 < b) (mul_pos ha_pos hp_pos))) (by linarith : 0 ≤ b)
        have heq : b * (1 - (b / (a * (p n : ℝ)))⁻¹) = b - a * (p n : ℝ) := by
          field_simp [(by linarith : b ≠ 0), ha_pos.ne', hp_pos.ne']
        have hnn : 0 ≤ b * Real.log (b / (a * (p n : ℝ))) - b + a * (p n : ℝ) := by linarith
        rw [hid] at hnn; exact nonneg_of_mul_nonneg_right hnn hmp_pos
      refine ⟨hmp_le_τE, ha_le_b_of_mp hmp_le_τE, ?_, ?_⟩
      · rw [hid]
        exact ((mul_le_mul hDn (hthresh_bd k) hterm_nn (by positivity)).trans_eq
          (by field_simp [hD_pos.ne'] : (D * Real.log (n : ℝ)) * (ε' / (16 * D)) =
            (ε' / 16) * Real.log (n : ℝ))).trans (by linarith [mul_pos hε'_pos hlog_pos])
      · have hub : b / (a * (p n : ℝ)) ≤ (β * γ * C_E) * Real.log (n : ℝ) :=
          hratio_eq.symm ▸ (mul_le_mul_of_nonneg_left hαk_le (by positivity)).trans_eq (by ring)
        have h1 := (Real.log_le_log (div_pos (by linarith) (mul_pos ha_pos hp_pos)) hub).trans
          ((Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le)).trans herr_log_bd)
        linarith [mul_pos hε'_pos hlog_pos]
  have hmT_ub_r : (mTilde : ℝ) * (p n : ℝ) ≤ (⌈b⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_right hmT_ub hp_pos.le).trans
      ((by rw [mul_assoc, zpow_neg, zpow_natCast, ← inv_pow, ← one_div] :
          β ^ (-(k : ℤ)) * (m n : ℝ) * (p n : ℝ) = (1 / β) ^ k * ((m n : ℝ) * (p n : ℝ))).symm ▸
        ((mul_le_mul (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hα1.le hβ_pos.le) k) hmain_and_err.1 hmp_pos.le
          (by positivity)).trans_eq (by dsimp [b]; ring)).trans (Nat.le_ceil _))
  have herr_r : Real.log (2 * Real.exp 1 * (⌈b⌉₊ : ℝ)) ≤ (ε' / 16) * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) (by
      have := mul_le_mul_of_nonneg_left hr_lt_ub.le (by positivity : 0 ≤ 2 * Real.exp 1)
      linarith)).trans herr_r_bd
  have h2_le : 2 ≤ (ε' / 16) * Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ ε' / 16)).trans_eq'
      (by field_simp [hε'_pos.ne']; norm_num)
  have herr_p2 : 4 * (a * (p n : ℝ)) * (p n : ℝ) ≤ (ε' / 16) * Real.log (n : ℝ) := by
    have ha_le_m : a ≤ (m n : ℝ) := mul_le_of_le_one_left hm_pos_r.le
      (zpow_le_one_of_nonpos₀ hβ1.le (by omega : -(k + 1 : ℤ) ≤ 0))
    calc 4 * (a * (p n : ℝ)) * (p n : ℝ) ≤ 4 * ((m n : ℝ) * (p n : ℝ)) * (p n : ℝ) := by gcongr
      _ ≤ 4 * (D * Real.log (n : ℝ)) * (ε' / (64 * D)) := by gcongr
      _ = (ε' / 16) * Real.log (n : ℝ) := by field_simp [hD_pos.ne']; ring
  have hbin_ge := binomial_real_singleton_ge_exp_neg_of_bounds ha_pos hb_ge1 hp_pos hpn.2
    (Nat.ceil_le.mpr hmT_lb) hmT_ub_r h2r2_le_a hmain_and_err.2.1 hmain_and_err.2.2.1 herr_r
    hmain_and_err.2.2.2 h2_le herr_p2
  exact (show (n : ℝ) ^ (-ε) ≤ Real.exp (-ε' * Real.log (n : ℝ)) by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]; refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hε'_le hlog_pos.le).trans hbin_ge

/-- Sharp uniform repair of `arXiv:2305.05565v1`, Appendix B:
assuming `IsBernoulliHSRegime m p δ` and `m p ≤ D * log n`, for every `ε > 0` there exist
constants `M₀ > 0`, `1 < α < β`, `0 < τ_min ≤ τ_max`, and a bounded schedule
`τ n ∈ [τ_min, τ_max]` such that eventually, whenever `M₀ ≤ expectedDMax (m n) n (p n)`, for
every `k, mTilde : ℕ` with `β ^ k ≤ expectedDMax (m n) n (p n)` and
`β ^ (-(k + 1)) * m n ≤ mTilde ≤ β ^ (-k) * m n`,
`(n : ℝ) ^ (-ε) ≤ Bin(mTilde, p n).real {⌈(α / β) ^ k * τ n * expectedDMax (m n) n (p n)⌉₊}`.
-/
theorem eventually_binomial_real_geom_alg_ge
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ D ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hD_pos : 0 < D)
    (hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ))
    (hε : 0 < ε) :
    ∃ M₀ > (0 : ℝ), ∃ α > (1 : ℝ), ∃ β > α, ∃ τ_min > (0 : ℝ), ∃ τ_max ≥ τ_min,
      ∃ τ : ℕ → ℝ, (∀ n, τ n ∈ Set.Icc τ_min τ_max) ∧
        ∀ᶠ n : ℕ in atTop,
          M₀ ≤ expectedDMax (m n) n (p n) →
            ∀ (k mTilde : ℕ),
              β ^ k ≤ expectedDMax (m n) n (p n) →
              β ^ (-(k + 1 : ℤ)) * (m n : ℝ) ≤ (mTilde : ℝ) →
              (mTilde : ℝ) ≤ β ^ (-(k : ℤ)) * (m n : ℝ) →
              (n : ℝ) ^ (-ε) ≤
                Bin(mTilde, p n).real {⌈(α / β) ^ k * τ n * expectedDMax (m n) n (p n)⌉₊} := by
  obtain ⟨M₀, hM₀, α, hα, β, hαβ, τ_min, hτmin, τ_max, hτmax, _, _, _, _,
    τ, hτ_mem, _, hbound⟩ := eventually_geom_alg_core h hD_pos hD hε
  exact ⟨M₀, hM₀, α, hα, β, hαβ, τ_min, hτmin, τ_max, hτmax, τ, hτ_mem, hbound⟩

/-- Sparse constant-`τ` specialization of `eventually_binomial_real_geom_alg_ge`: when
additionally `m p / log n → 0`, the bounded multiplier `τ n` reduces to a single constant
`τ > 0`. -/
theorem eventually_binomial_real_geom_alg_sparse_ge
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))
    (hε : 0 < ε) :
    ∃ M₀ > (0 : ℝ), ∃ α > (1 : ℝ), ∃ β > α, ∃ τ > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop,
        M₀ ≤ expectedDMax (m n) n (p n) →
          ∀ (k mTilde : ℕ),
            β ^ k ≤ expectedDMax (m n) n (p n) →
            β ^ (-(k + 1 : ℤ)) * (m n : ℝ) ≤ (mTilde : ℝ) →
            (mTilde : ℝ) ≤ β ^ (-(k : ℤ)) * (m n : ℝ) →
            (n : ℝ) ^ (-ε) ≤
              Bin(mTilde, p n).real {⌈(α / β) ^ k * τ * expectedDMax (m n) n (p n)⌉₊} := by
  have hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ 1 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, hsparse.eventually_le_const one_pos] with n hn hle
    simpa [one_mul] using (div_le_one (log_pos_of_ge_sixteen hn)).mp hle
  obtain ⟨M₀, hM₀, α, hα, β, hαβ, τ_min, hτmin, _, _, B₀, _, τ_sp, hτsp_mem,
    τ, _, hτ_sparse, hbound⟩ := eventually_geom_alg_core h one_pos hD hε
  refine ⟨M₀, hM₀, α, hα, β, hαβ, τ_sp, hτmin.trans_le hτsp_mem.1, ?_⟩
  have hdiv_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)))
      atTop atTop := by
    rw [tendsto_atTop]; intro K
    set M : ℝ := max K 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right K 1)
    filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
      hsparse.eventually_lt_const (inv_pos.mpr hM)] with n hn hm hp hlt
    have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) hp
    exact (le_max_left K 1).trans ((lt_div_iff₀ hmp_pos).mpr
      ((mul_lt_mul_of_pos_left ((div_lt_iff₀ (log_pos_of_ge_sixteen hn)).mp hlt) hM).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]))).le
  filter_upwards [hdiv_top.eventually_ge_atTop B₀, hτ_sparse, hbound] with
    n hb hτ_eq hbnd hM₀_le k mTilde hβk hmT_lb hmT_ub
  simpa [hτ_eq hb] using hbnd hM₀_le k mTilde hβk hmT_lb hmT_ub

end GeomAlgSharpRepair

end Papers.arxiv_2305_05565
