module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03690.BivariateGenFun
public import Papers.arxiv_2305_03690.GeneralSubtreeTheorem

import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Non-Vacuity Witness and Literal-Statement Refutation Counterexamples

Provides a joint non-vacuity witness for the general critical offspring hypotheses together with
compiling genuine-carrier counterexamples (under standard Lean axioms) disproving the literal
statements in Boris Pittel, "Counting subtrees of the branching process tree by the number of
leaves" (`arXiv:2305.03690v1`):

1. `\eqref{1.05}` (`main.tex` line 114): the $(2\ell - 1)!!$ / $(p_0 / (2\pi\sigma^2))^{1/2}$
   double-factorial index (false even under `HasExpTail` and `IsAperiodicBranching`, repaired via
   $(2\ell - 3)!!$ and $(2p_0 / \sigma^2)^{1/2}$), plus failure of $\gamma \ell^{-3/2} +
   O(\ell^{-2})$ without aperiodicity.
2. Section 2 (`main.tex` lines 164, 192, 197): the omitted $(1 - p_1)^{-1}$ factor in $f(t, t)$
   and the extra $(1 - p_1)$ prefactor in `\eqref{4}` and Lemma 1 when $p_1 > 0$.
3. Section 4 (`main.tex` line 235): $g(y, 1) = p_0 y$ fails for $y \ne 0$ when $p_1 > 0$ (exact
   formula is $p_0 y / (1 - p_1 y)$).
4. Equation `\eqref{14}` and Theorem 2(i)–(ii) (`main.tex` lines 135–145, 339): literal
   refutations under all standing and Section 4 hypotheses (`IsCriticalOffspring`, finite second
   moment, `HasExpTail`, `IsAperiodicBranching`, $p_0 > 0$, $p_1 > 0$, $\sigma^2 > 0$, and
   $0 < \mathbb{P}(L = \ell)$ for all $\ell \ge 1$).

## Main declarations

- `Papers.arxiv_2305_03690.nonvacuity_general_offspring_hypotheses`
- `Papers.arxiv_2305_03690.refuted_eq_1_05_counterexample`
- `Papers.arxiv_2305_03690.refuted_eq_1_05_periodic_counterexample`
- `Papers.arxiv_2305_03690.refuted_section2_counterexample`
- `Papers.arxiv_2305_03690.refuted_section4_g_one_counterexample`
- `Papers.arxiv_2305_03690.refuted_eq_14_counterexample`
- `Papers.arxiv_2305_03690.refuted_theorem2_part1_counterexample`
- `Papers.arxiv_2305_03690.refuted_theorem2_part2_counterexample`

## Source correspondence & formalization notes

- `main.tex` Section 1 (`\eqref{1.05}`, Theorem 2 `\label{thm2}`,
  lines 114, 135–145), Section 2 (`f(t,t)`, `\eqref{4}`, Lemma 1 `\label{lem1}`, lines 164, 192,
  197), and Section 4 (`g(y, 1)`, `\eqref{14}`, lines 235, 339).
-/

public section

namespace Papers.arxiv_2305_03690

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ}
    (hf0 : PowerSeries.constantCoeff f = 0) {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (f ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · rw [ih ha, zero_mul]
    · have hb : ab.2 = 0 := by omega
      rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]

private lemma sum_antidiagonal_eq_Iic (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 = ∑ m ∈ Finset.Iic n, f m (n - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : Finset.range (n + 1) = Finset.Iic n := by ext x; simp
  rw [hr]

private lemma isAperiodicBranching_of_two_pos {μ : Measure ℕ} (h2 : 0 < μ.real {2}) :
    IsAperiodicBranching μ := by
  rw [isAperiodicBranching_def, eq_top_iff]
  intro x _
  have h1 : (1 : ℤ) ∈
      AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})} :=
    AddSubgroup.subset_closure ⟨2, le_rfl, h2, by norm_num⟩
  simpa using AddSubgroup.zsmul_mem _ h1 x

private lemma hasExpTail_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) (Real.exp 2) 1
      (ProbabilityTheory.binaryOffspringMeasure p₀ p₁ p₂) := by
  have : IsProbabilityMeasure (ProbabilityTheory.binaryOffspringMeasure p₀ p₁ p₂) :=
    ProbabilityTheory.isProbabilityMeasure_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  refine ProbabilityTheory.hasExpTail_of_ae_le (M := 2) (Real.exp_pos 2) zero_lt_one ?_ ?_
  · rw [ae_iff]
    change (ProbabilityTheory.binaryOffspringMeasure p₀ p₁ p₂) {k : ℕ | ¬ (k : ℝ) ≤ 2} = 0
    rw [ProbabilityTheory.binaryOffspringMeasure_def, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply]
    simp [Measure.dirac_apply']
  · rw [probReal_univ, one_mul, div_one]

private lemma binaryOffspringMeasure_integrable_sq (p₀ p₁ p₂ : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (ProbabilityTheory.binaryOffspringMeasure p₀ p₁ p₂) := by
  rw [ProbabilityTheory.binaryOffspringMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-! ### 1. `\eqref{1.05}` Counterexamples (Double-Factorial Typo & Non-Aperiodicity) -/

private noncomputable def binaryHalfMeasure : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure (1 / 2) 0 (1 / 2)

private lemma isCriticalOffspring_binaryHalf :
    ProbabilityTheory.IsCriticalOffspring binaryHalfMeasure :=
  ProbabilityTheory.isCriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num)

private lemma binaryHalfOffspring_probs :
    offspringProb binaryHalfMeasure 0 = 1 / 2 ∧ offspringProb binaryHalfMeasure 1 = 0 ∧
    offspringProb binaryHalfMeasure 2 = 1 / 2 ∧
    ∀ k : ℕ, offspringProb binaryHalfMeasure (k + 3) = 0 := by
  refine ⟨?_, ?_, ?_, fun k ↦ ?_⟩ <;>
  · rw [offspringProb_def, Measure.real, binaryHalfMeasure,
      ProbabilityTheory.binaryOffspringMeasure_apply]; norm_num

private lemma leafProb_binaryHalf_eq_catalan (m : ℕ) :
    leafProb binaryHalfMeasure (m + 1) = (1 / 2 : ℝ) ^ (2 * m + 1) * (catalan m : ℝ) := by
  have hcrit := isCriticalOffspring_binaryHalf
  obtain ⟨hp0, hp1, hp2, hp3⟩ := binaryHalfOffspring_probs
  have hp0_pos : 0 < offspringProb binaryHalfMeasure 0 := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [leafProb_branch_eq binaryHalfMeasure hp0_pos (m + 1), tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add, pow_one, coeff_leafSeries, hp0, hp1, zero_mul, hp2]
      cases m with
      | zero =>
        simp [coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries _) (by norm_num : 1 < 2),
          catalan_zero]
      | succ n =>
        rw [show n + 1 + 1 = n + 2 by omega, ite_eq_right (by omega : n + 2 ≠ 1), zero_add,
          sq, PowerSeries.coeff_mul, sum_antidiagonal_eq_Iic (n + 2) (fun a b ↦
            PowerSeries.coeff a (leafSeries binaryHalfMeasure) *
              PowerSeries.coeff b (leafSeries binaryHalfMeasure))]
        simp only [coeff_leafSeries]
        rw [show Finset.Iic (n + 2) = Finset.range (n + 3) by
            ext x; simp only [Finset.mem_range, Finset.mem_Iic]; omega,
          Finset.sum_range_succ, Nat.sub_self, leafProb_zero, mul_zero, add_zero,
          Finset.sum_range_succ' (fun a ↦ leafProb binaryHalfMeasure a *
            leafProb binaryHalfMeasure (n + 2 - a)) (n + 1),
          Nat.sub_zero, leafProb_zero, zero_mul, add_zero]
        have hsum_cat : ∑ i ∈ Finset.range (n + 1),
            leafProb binaryHalfMeasure (i + 1) * leafProb binaryHalfMeasure (n + 2 - (i + 1)) =
            (1 / 2 : ℝ) ^ (2 * n + 2) * ∑ i ∈ Finset.range (n + 1),
              (catalan i : ℝ) * (catalan (n - i) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          rw [show n + 2 - (i + 1) = n - i + 1 by omega, ih i (by omega), ih (n - i) (by omega),
            show ((1 / 2 : ℝ) ^ (2 * i + 1) * (catalan i : ℝ)) *
                ((1 / 2 : ℝ) ^ (2 * (n - i) + 1) * (catalan (n - i) : ℝ)) =
              ((1 / 2 : ℝ) ^ (2 * i + 1) * (1 / 2 : ℝ) ^ (2 * (n - i) + 1)) *
                ((catalan i : ℝ) * (catalan (n - i) : ℝ)) by ring,
            ← pow_add, show (2 * i + 1) + (2 * (n - i) + 1) = 2 * n + 2 by omega]
        have hcat_succ : (catalan (n + 1) : ℝ) =
            ∑ i ∈ Finset.range (n + 1), (catalan i : ℝ) * (catalan (n - i) : ℝ) := by
          rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (n - i)),
            Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul]
        rw [hsum_cat, ← hcat_succ, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, pow_succ]; ring
    · intro j hj; rw [Finset.mem_range, not_lt] at hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [show k + 2 + 1 = k + 3 by omega, hp3 k, zero_mul]

private lemma binaryHalf_variance : offspringVariance binaryHalfMeasure = 1 := by
  have hcrit := isCriticalOffspring_binaryHalf
  obtain ⟨hp0, hp1, hp2, hp3⟩ := binaryHalfOffspring_probs
  have h_int : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) binaryHalfMeasure := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 from
      funext fun k ↦ by ring]
    exact ((binaryOffspringMeasure_integrable_sq (1 / 2) 0 (1 / 2)).sub
      (hcrit.toHasFiniteOffspringMean.integrable_natCast.const_mul 2)).add (integrable_const 1)
  rw [offspringVariance_def, integral_countable h_int, tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul, ← offspringProb_def,
      hp0, hp1, hp2]; norm_num
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    simp [smul_eq_mul, ← offspringProb_def, hp3 r]

private lemma odd_doubleFactorial_div_lower {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 / (2 * (ℓ : ℝ)) ≤
      ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (by omega : 1 ≤ k + 1)
    have hcast_df : ((2 * (k + 1 + 1) - 1).doubleFactorial : ℝ) =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1) - 1).doubleFactorial : ℝ) := by
      exact_mod_cast (by rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, show 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 by omega] :
        (2 * (k + 1 + 1) - 1).doubleFactorial =
          (2 * (k + 1) + 1) * (2 * (k + 1) - 1).doubleFactorial)
    have hcast_fac : ((k + 1 + 1).factorial : ℝ) =
        (((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hratio : ((2 * (k + 1 + 1) - 1).doubleFactorial : ℝ) /
        ((2 : ℝ) ^ (k + 1 + 1) * ((k + 1 + 1).factorial : ℝ)) =
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * (((k + 1 : ℕ) : ℝ) + 1))) *
          (((2 * (k + 1) - 1).doubleFactorial : ℝ) /
            ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ))) := by
      rw [hcast_df, hcast_fac, show (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) by ring]
      field_simp [Nat.factorial_ne_zero (k + 1)]
    rw [hratio]
    calc 1 / (2 * ((k + 1 + 1 : ℕ) : ℝ))
        ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * (((k + 1 : ℕ) : ℝ) + 1))) *
            (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ih' (by positivity)

private lemma leafProb_binaryHalf_eq_doubleFactorial {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((2 * ℓ - 3).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) =
      leafProb binaryHalfMeasure ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [leafProb_binaryHalf_eq_catalan m, show 2 * (m + 1) - 3 = 2 * m - 1 by omega]
  cases m with
  | zero => norm_num [catalan_zero]
  | succ k =>
    have hfac2 : (2 * (k + 1)).factorial =
        (2 * k + 1).doubleFactorial * 2 ^ (k + 1) * (k + 1).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
        show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul]; ring
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, hfac2] at hch
    have hcat : (k + 2) * catalan (k + 1) = (2 * (k + 1)).choose (k + 1) := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    have hreal : ((2 * k + 1).doubleFactorial : ℝ) * (2 : ℝ) ^ (k + 1) =
        ((k + 2 : ℕ) : ℝ) * (catalan (k + 1) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.mul_right_cancel (Nat.factorial_pos (k + 1))
        (show ((2 * k + 1).doubleFactorial * 2 ^ (k + 1)) * (k + 1).factorial =
          ((k + 2) * catalan (k + 1) * (k + 1).factorial) * (k + 1).factorial by
            rw [hcat]; linarith)
    have hfac_cast : ((k + 1 + 1).factorial : ℝ) =
        ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hfac_cast, div_eq_iff (by positivity)]
    have hpow : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (2 * k + 3) * (2 : ℝ) ^ (k + 2)) = 1 := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (k + 1)), mul_assoc, ← pow_add,
        show k + 1 + (k + 2) = 2 * k + 3 by omega, one_div, inv_pow,
        inv_mul_cancel₀ (by positivity)]
    calc ((2 * k + 1).doubleFactorial : ℝ)
        = (((2 * k + 1).doubleFactorial : ℝ) * (2 : ℝ) ^ (k + 1)) *
            ((1 / 2 : ℝ) ^ (2 * k + 3) * (2 : ℝ) ^ (k + 2)) := by rw [mul_assoc, hpow, mul_one]
      _ = (((k + 2 : ℕ) : ℝ) * (catalan (k + 1) : ℝ) * ((k + 1).factorial : ℝ)) *
            ((1 / 2 : ℝ) ^ (2 * k + 3) * (2 : ℝ) ^ (k + 2)) := by rw [hreal]
      _ = (1 / 2 : ℝ) ^ (2 * (k + 1) + 1) * (catalan (k + 1) : ℝ) *
            ((2 : ℝ) ^ (k + 1).succ * (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) := by
          rw [Nat.succ_eq_add_one]; ring

/-- Counterexample disproving `\eqref{1.05}` (`main.tex` line 114) as stated with $(2\ell - 1)!!$
and $\gamma = (p_0 / (2\pi\sigma^2))^{1/2}$ even under `HasExpTail` and `IsAperiodicBranching`,
and verifying the repaired formula with $(2\ell - 3)!!$ and $(2p_0 / \sigma^2)^{1/2}$. -/
theorem refuted_eq_1_05_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringVariance μ ∧
      (∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧
        C / (ℓ : ℝ) ^ 2 <
          |Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)) *
              ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) -
            leafProb μ ℓ|) ∧
      (¬ ∃ C > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, 1 ≤ ℓ →
        |Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)) *
            ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) -
          leafProb μ ℓ| ≤ C / (ℓ : ℝ) ^ 2) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        Real.sqrt (2 * offspringProb μ 0 / offspringVariance μ) *
            ((2 * ℓ - 3).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) =
          leafProb μ ℓ) := by
  obtain ⟨hp0, _, hp2, _⟩ := binaryHalfOffspring_probs
  have hvar := binaryHalf_variance
  have hexp : ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) (Real.exp 2) 1 binaryHalfMeasure :=
    hasExpTail_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have haper : IsAperiodicBranching binaryHalfMeasure :=
    isAperiodicBranching_of_two_pos (by rw [← offspringProb_def, hp2]; norm_num)
  have hdiv : ∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧
      C / (ℓ : ℝ) ^ 2 <
        |Real.sqrt (offspringProb binaryHalfMeasure 0 /
            (2 * Real.pi * offspringVariance binaryHalfMeasure)) *
            ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) -
          leafProb binaryHalfMeasure ℓ| := by
    intro C hC ℓ₀
    let γ : ℝ := Real.sqrt (offspringProb binaryHalfMeasure 0 /
      (2 * Real.pi * offspringVariance binaryHalfMeasure))
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by have := Real.pi_pos; rw [hp0, hvar]; positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / γ + 16 * C / γ + 5)
    refine ⟨M + ℓ₀ + 5, by omega, by omega, ?_⟩
    set ℓ := M + ℓ₀ + 5
    have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 5 ≤ ℓ)
    let R : ℝ := ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))
    have hR_low : 1 / (2 * (ℓ : ℝ)) ≤ R := odd_doubleFactorial_div_lower (by omega)
    have hleaf_rel : leafProb binaryHalfMeasure ℓ = R / (2 * (ℓ : ℝ) - 1) := by
      rw [← leafProb_binaryHalf_eq_doubleFactorial (by omega)]
      have hcast_df : ((2 * ℓ - 1).doubleFactorial : ℝ) =
          (2 * (ℓ : ℝ) - 1) * ((2 * ℓ - 3).doubleFactorial : ℝ) := by
        have h0 : ((2 * ℓ - 1).doubleFactorial : ℝ) =
            ((2 * ℓ - 1 : ℕ) : ℝ) * ((2 * ℓ - 3).doubleFactorial : ℝ) := by
          exact_mod_cast (by rw [show 2 * ℓ - 1 = (2 * ℓ - 3) + 2 by omega,
            Nat.doubleFactorial_add_two, show 2 * ℓ - 3 + 2 = 2 * ℓ - 1 by omega] :
            (2 * ℓ - 1).doubleFactorial = (2 * ℓ - 1) * (2 * ℓ - 3).doubleFactorial)
        rw [Nat.cast_sub (by omega)] at h0; push_cast at h0; exact h0
      dsimp [R]; rw [hcast_df, mul_div_assoc, mul_div_cancel_left₀ _ (by linarith)]
    have hℓ_gt : 4 / γ + 16 * C / γ < (ℓ : ℝ) := by
      have hM' : 4 / γ + 16 * C / γ + 5 < (M : ℝ) := hM
      dsimp [ℓ]; push_cast; linarith [show (0 : ℝ) ≤ (ℓ₀ : ℝ) by positivity]
    have hinv_lt : 1 / (2 * (ℓ : ℝ) - 1) < γ / 2 := by
      have h2 : 4 < γ * (ℓ : ℝ) := by
        linarith [(div_lt_iff₀ hγ_pos).mp (by linarith [show 0 < 16 * C / γ by positivity] :
          4 / γ < (ℓ : ℝ))]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [hγ_pos, hℓ5]
    have hdiff_gt : γ / (4 * (ℓ : ℝ)) <
        γ * ((2 * ℓ - 1).doubleFactorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) -
          leafProb binaryHalfMeasure ℓ := by
      rw [mul_div_assoc, show ((2 * ℓ - 1).doubleFactorial : ℝ) /
        ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) = R from rfl, hleaf_rel,
        show γ * R - R / (2 * (ℓ : ℝ) - 1) = (γ - 1 / (2 * (ℓ : ℝ) - 1)) * R by ring]
      calc γ / (4 * (ℓ : ℝ)) = (γ / 2) * (1 / (2 * (ℓ : ℝ))) := by ring
        _ ≤ (γ / 2) * R := mul_le_mul_of_nonneg_left hR_low (by positivity)
        _ < (γ - 1 / (2 * (ℓ : ℝ) - 1)) * R :=
            mul_lt_mul_of_pos_right (by linarith) (lt_of_lt_of_le (by positivity) hR_low)
    have hC_lt : C / (ℓ : ℝ) ^ 2 < γ / (4 * (ℓ : ℝ)) := by
      have h2 : 16 * C < γ * (ℓ : ℝ) := by
        linarith [(div_lt_iff₀ hγ_pos).mp (by linarith [show 0 < 4 / γ by positivity] :
          16 * C / γ < (ℓ : ℝ))]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (hC_lt.trans hdiff_gt).trans_le (le_abs_self _)
  refine ⟨binaryHalfMeasure, isCriticalOffspring_binaryHalf, Real.exp 2, 1,
    binaryOffspringMeasure_integrable_sq (1 / 2) 0 (1 / 2), hexp, haper,
    by linarith, by linarith, hdiv, ?_, ?_⟩
  · rintro ⟨C, hC, ℓ₀, hle⟩
    obtain ⟨ℓ, hge, hℓ1, hlt⟩ := hdiv C hC ℓ₀
    exact not_le_of_gt hlt (hle ℓ hge hℓ1)
  · intro ℓ hℓ; rw [hp0, hvar, show Real.sqrt (2 * (1 / 2 : ℝ) / 1) = 1 by norm_num, one_mul]
    exact leafProb_binaryHalf_eq_doubleFactorial hℓ

private noncomputable def ternaryPeriodicMeasure : Measure ℕ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 3

private lemma isProbabilityMeasure_ternaryPeriodic :
    IsProbabilityMeasure ternaryPeriodicMeasure := by
  refine ⟨?_⟩
  rw [ternaryPeriodicMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma isCriticalOffspring_ternaryPeriodic :
    ProbabilityTheory.IsCriticalOffspring ternaryPeriodicMeasure := by
  have : IsProbabilityMeasure ternaryPeriodicMeasure := isProbabilityMeasure_ternaryPeriodic
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [ternaryPeriodicMeasure]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · rw [ProbabilityTheory.offspringMean_def, ternaryPeriodicMeasure,
      integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure]

private lemma ternaryPeriodic_probs :
    offspringProb ternaryPeriodicMeasure 0 = 2 / 3 ∧
    offspringProb ternaryPeriodicMeasure 1 = 0 ∧
    offspringProb ternaryPeriodicMeasure 2 = 0 ∧
    offspringProb ternaryPeriodicMeasure 3 = 1 / 3 ∧
    ∀ k : ℕ, offspringProb ternaryPeriodicMeasure (k + 4) = 0 := by
  have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [offspringProb_def, Measure.real, ternaryPeriodicMeasure, add_apply,
      smul_apply, smul_apply]
    simp [Measure.dirac_apply', h23]
  · rw [offspringProb_def, Measure.real, ternaryPeriodicMeasure, add_apply,
      smul_apply, smul_apply]
    simp [Measure.dirac_apply']
  · rw [offspringProb_def, Measure.real, ternaryPeriodicMeasure, add_apply,
      smul_apply, smul_apply]
    simp [Measure.dirac_apply']
  · rw [offspringProb_def, Measure.real, ternaryPeriodicMeasure, add_apply,
      smul_apply, smul_apply]
    simp [Measure.dirac_apply']
  · rw [offspringProb_def, Measure.real, ternaryPeriodicMeasure, add_apply,
      smul_apply, smul_apply]
    simp [Measure.dirac_apply']

private lemma leafProb_ternaryPeriodic_even :
    ∀ ℓ : ℕ, Even ℓ → leafProb ternaryPeriodicMeasure ℓ = 0 := by
  have hcrit := isCriticalOffspring_ternaryPeriodic
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := ternaryPeriodic_probs
  have hp0_pos : 0 < offspringProb ternaryPeriodicMeasure 0 := by linarith
  intro ℓ hℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · exact leafProb_zero _
    · have hℓ_ne1 : ℓ ≠ 1 := by rcases hℓ with ⟨k, rfl⟩; omega
      rw [leafProb_branch_eq ternaryPeriodicMeasure hp0_pos ℓ, ite_eq_right hℓ_ne1, zero_add,
        tsum_eq_sum (s := {2})]
      · rw [Finset.sum_singleton, show (2 + 1 : ℕ) = 3 by norm_num, hp3]
        have hcoeff : PowerSeries.coeff ℓ (leafSeries ternaryPeriodicMeasure ^ 3) = 0 := by
          rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          rw [Finset.mem_antidiagonal] at hab
          rw [sq, PowerSeries.coeff_mul, Finset.sum_mul]
          refine Finset.sum_eq_zero fun cd hcd ↦ ?_
          rw [Finset.mem_antidiagonal] at hcd
          simp only [coeff_leafSeries]
          rcases eq_or_ne cd.1 0 with h0 | hc1
          · rw [h0, leafProb_zero, zero_mul, zero_mul]
          · rcases eq_or_ne cd.2 0 with h0 | hc2
            · rw [h0, leafProb_zero, mul_zero, zero_mul]
            · rcases eq_or_ne ab.2 0 with h0 | ha2
              · rw [h0, leafProb_zero, mul_zero]
              · have hsum3 : cd.1 + cd.2 + ab.2 = ℓ := by omega
                rcases hℓ with ⟨m, rfl⟩
                have hev : Even cd.1 ∨ Even cd.2 ∨ Even ab.2 := by
                  simp only [Nat.even_iff]; omega
                rcases hev with he | he | he
                · rw [ih cd.1 (by omega) he, zero_mul, zero_mul]
                · rw [ih cd.2 (by omega) he, mul_zero, zero_mul]
                · rw [ih ab.2 (by omega) he, mul_zero]
        rw [hcoeff, mul_zero]
      · intro j hj
        rw [Finset.mem_singleton] at hj
        have hj3 : j = 0 ∨ j = 1 ∨ 3 ≤ j := by omega
        rcases hj3 with rfl | rfl | hj3
        · simp [hp1]
        · simp [hp2]
        · obtain ⟨r, hr⟩ : ∃ r, j + 1 = r + 4 := ⟨j - 3, by omega⟩
          rw [hr, hp4 r, zero_mul]

/-- Counterexample showing that without aperiodicity (`IsAperiodicBranching`), the second form
$\gamma \ell^{-3/2} + O(\ell^{-2})$ of `\eqref{1.05}` (`main.tex` line 114) also fails even under
`HasExpTail` and finite variance. -/
theorem refuted_eq_1_05_periodic_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringVariance μ ∧
      (∀ m : ℕ, leafProb μ (2 * m) = 0) ∧
      (∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧
        C / (ℓ : ℝ) ^ 2 <
          |Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)) /
              (ℓ : ℝ) ^ (3 / 2 : ℝ) -
            leafProb μ ℓ|) ∧
      ¬ ∃ C > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, 1 ≤ ℓ →
        |Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)) /
            (ℓ : ℝ) ^ (3 / 2 : ℝ) -
          leafProb μ ℓ| ≤ C / (ℓ : ℝ) ^ 2 := by
  have : IsProbabilityMeasure ternaryPeriodicMeasure := isProbabilityMeasure_ternaryPeriodic
  have hcrit := isCriticalOffspring_ternaryPeriodic
  obtain ⟨hp0, _, _, _, _⟩ := ternaryPeriodic_probs
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ternaryPeriodicMeasure := by
    rw [ternaryPeriodicMeasure]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hexp :
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) (Real.exp 3) 1 ternaryPeriodicMeasure := by
    refine ProbabilityTheory.hasExpTail_of_ae_le (M := 3) (Real.exp_pos 3) zero_lt_one ?_ ?_
    · rw [ae_iff]
      change ternaryPeriodicMeasure {k : ℕ | ¬ (k : ℝ) ≤ 3} = 0
      rw [ternaryPeriodicMeasure, add_apply, smul_apply, smul_apply]
      simp [Measure.dirac_apply']
    · rw [probReal_univ, one_mul, div_one]
  have hvar : offspringVariance ternaryPeriodicMeasure = 2 := by
    have h_int : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) ternaryPeriodicMeasure := by
      rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 from
        funext fun k ↦ by ring]
      exact (h2.sub (hcrit.toHasFiniteOffspringMean.integrable_natCast.const_mul 2)).add
        (integrable_const 1)
    rw [offspringVariance_def, ternaryPeriodicMeasure, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure]
    norm_num
  have hdiv : ∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧
      C / (ℓ : ℝ) ^ 2 <
        |Real.sqrt (offspringProb ternaryPeriodicMeasure 0 /
            (2 * Real.pi * offspringVariance ternaryPeriodicMeasure)) /
            (ℓ : ℝ) ^ (3 / 2 : ℝ) -
          leafProb ternaryPeriodicMeasure ℓ| := by
    intro C hC ℓ₀
    let γ : ℝ := Real.sqrt (offspringProb ternaryPeriodicMeasure 0 /
      (2 * Real.pi * offspringVariance ternaryPeriodicMeasure))
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by have := Real.pi_pos; rw [hp0, hvar]; positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt ((C / γ) ^ 2 + (ℓ₀ : ℝ) + 1)
    have hm_gt : ℓ₀ < m := by
      exact_mod_cast (by linarith [sq_nonneg (C / γ), hm] : (ℓ₀ : ℝ) < (m : ℝ))
    have hm1 : 1 ≤ m := by omega
    refine ⟨2 * m, by omega, by omega, ?_⟩
    set ℓ := 2 * m
    have hleaf0 : leafProb ternaryPeriodicMeasure ℓ = 0 :=
      leafProb_ternaryPeriodic_even ℓ ⟨m, by omega⟩
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
    have h32 : (ℓ : ℝ) ^ (3 / 2 : ℝ) = (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hℓ_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_gt : C / γ < Real.sqrt (ℓ : ℝ) := by
      have hlt : (C / γ) ^ 2 < (ℓ : ℝ) := by
        have hm_cast : (C / γ) ^ 2 + (ℓ₀ : ℝ) + 1 < (m : ℝ) := hm
        dsimp [ℓ]; push_cast; linarith [show (0 : ℝ) ≤ (ℓ₀ : ℝ) by positivity]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C / γ)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hmain : C / (ℓ : ℝ) ^ 2 < γ / (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
      rw [h32, div_lt_div_iff₀ (by positivity) (mul_pos hℓ_pos hsqrt_pos)]
      have h1 : C < γ * Real.sqrt (ℓ : ℝ) := by linarith [(div_lt_iff₀ hγ_pos).mp hsqrt_gt]
      calc C * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))
          < (γ * Real.sqrt (ℓ : ℝ)) * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) :=
            mul_lt_mul_of_pos_right h1 (mul_pos hℓ_pos hsqrt_pos)
        _ = γ * (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by ring
        _ = γ * (ℓ : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hℓ_pos.le]; ring
    rw [hleaf0, sub_zero, abs_of_pos (div_pos hγ_pos (Real.rpow_pos_of_pos hℓ_pos _))]
    exact hmain
  refine ⟨ternaryPeriodicMeasure, hcrit, Real.exp 3, 1, h2, hexp, by linarith, by linarith,
    fun m ↦ leafProb_ternaryPeriodic_even (2 * m) ⟨m, by omega⟩, hdiv, ?_⟩
  rintro ⟨C, hC, ℓ₀, hle⟩
  obtain ⟨ℓ, hge, hℓ1, hlt⟩ := hdiv C hC ℓ₀
  exact not_le_of_gt hlt (hle ℓ hge hℓ1)

/-! ### 2. Non-Vacuity Witness and Section 2 / Section 4 / Theorem 2 Counterexamples -/

private noncomputable def binaryQuarterHalfMeasure : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure (1 / 4) (1 / 2) (1 / 4)

private lemma isCriticalOffspring_binaryQuarterHalf :
    ProbabilityTheory.IsCriticalOffspring binaryQuarterHalfMeasure :=
  ProbabilityTheory.isCriticalOffspring_binaryOffspringMeasure
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma binaryQuarterHalfOffspring_probs :
    offspringProb binaryQuarterHalfMeasure 0 = 1 / 4 ∧
    offspringProb binaryQuarterHalfMeasure 1 = 1 / 2 ∧
    offspringProb binaryQuarterHalfMeasure 2 = 1 / 4 ∧
    ∀ k : ℕ, offspringProb binaryQuarterHalfMeasure (k + 3) = 0 := by
  refine ⟨?_, ?_, ?_, fun k ↦ ?_⟩ <;>
  · rw [offspringProb_def, Measure.real, binaryQuarterHalfMeasure,
      ProbabilityTheory.binaryOffspringMeasure_apply]; norm_num

private lemma binaryQuarterHalf_variance : offspringVariance binaryQuarterHalfMeasure = 1 / 2 := by
  have hcrit := isCriticalOffspring_binaryQuarterHalf
  obtain ⟨hp0, hp1, hp2, hp3⟩ := binaryQuarterHalfOffspring_probs
  have h_int : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) binaryQuarterHalfMeasure := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 from
      funext fun k ↦ by ring]
    exact ((binaryOffspringMeasure_integrable_sq (1 / 4) (1 / 2) (1 / 4)).sub
      (hcrit.toHasFiniteOffspringMean.integrable_natCast.const_mul 2)).add (integrable_const 1)
  rw [offspringVariance_def, integral_countable h_int, tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul, ← offspringProb_def,
      hp0, hp1, hp2]; norm_num
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    simp [smul_eq_mul, ← offspringProb_def, hp3 r]

private lemma binaryQuarterHalf_leafProb_pos :
    ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb binaryQuarterHalfMeasure ℓ := by
  have hcrit := isCriticalOffspring_binaryQuarterHalf
  obtain ⟨hp0, hp1, hp2, hp3⟩ := binaryQuarterHalfOffspring_probs
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  intro ℓ hℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    have hbr := leafProb_branch_eq binaryQuarterHalfMeasure hp0_pos ℓ
    rw [tsum_eq_sum (s := Finset.range 2)] at hbr
    · rw [Finset.sum_range_succ, Finset.sum_range_one, zero_add, pow_one, coeff_leafSeries,
        hp1, hp2] at hbr
      rcases eq_or_ne ℓ 1 with rfl | hℓ1
      · simp only [↓reduceIte, hp0] at hbr
        rw [coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries _) (by norm_num : 1 < 2),
          mul_zero, add_zero] at hbr
        linarith
      · have hℓ2 : 2 ≤ ℓ := by omega
        rw [ite_eq_right hℓ1, zero_add] at hbr
        have hcoeff_eq :
            PowerSeries.coeff ℓ (leafSeries binaryQuarterHalfMeasure ^ 2) =
              ∑ ab ∈ Finset.antidiagonal ℓ,
                leafProb binaryQuarterHalfMeasure ab.1 *
                  leafProb binaryQuarterHalfMeasure ab.2 := by
          rw [sq, PowerSeries.coeff_mul]
          exact Finset.sum_congr rfl fun ab _ ↦ by simp only [coeff_leafSeries]
        have hpos_term :
            0 < leafProb binaryQuarterHalfMeasure 1 *
              leafProb binaryQuarterHalfMeasure (ℓ - 1) :=
          mul_pos (ih 1 (by omega) le_rfl) (ih (ℓ - 1) (by omega) (by omega))
        have hmem : (1, ℓ - 1) ∈ Finset.antidiagonal ℓ :=
          Finset.mem_antidiagonal.mpr (by omega)
        have hle_sum :
            leafProb binaryQuarterHalfMeasure 1 *
              leafProb binaryQuarterHalfMeasure (ℓ - 1) ≤
              PowerSeries.coeff ℓ (leafSeries binaryQuarterHalfMeasure ^ 2) := by
          rw [hcoeff_eq]
          exact Finset.single_le_sum
            (f := fun ab : ℕ × ℕ ↦ leafProb binaryQuarterHalfMeasure ab.1 *
              leafProb binaryQuarterHalfMeasure ab.2)
            (fun ab _ ↦ mul_nonneg (leafProb_nonneg _ _) (leafProb_nonneg _ _)) hmem
        linarith
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [show k + 2 + 1 = k + 3 by omega, hp3 k, zero_mul]

private lemma binaryQuarterHalf_witness_props :
    ProbabilityTheory.IsCriticalOffspring binaryQuarterHalfMeasure ∧
    offspringProb binaryQuarterHalfMeasure 0 = 1 / 4 ∧
    offspringProb binaryQuarterHalfMeasure 1 = 1 / 2 ∧
    offspringProb binaryQuarterHalfMeasure 2 = 1 / 4 ∧
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) binaryQuarterHalfMeasure ∧
    ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) (Real.exp 2) 1 binaryQuarterHalfMeasure ∧
    IsAperiodicBranching binaryQuarterHalfMeasure ∧
    offspringVariance binaryQuarterHalfMeasure = 1 / 2 ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb binaryQuarterHalfMeasure ℓ) ∧
    leafProb binaryQuarterHalfMeasure 1 = 1 / 2 := by
  have hcrit := isCriticalOffspring_binaryQuarterHalf
  obtain ⟨hp0, hp1, hp2, _⟩ := binaryQuarterHalfOffspring_probs
  have hvar := binaryQuarterHalf_variance
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  have h2 := binaryOffspringMeasure_integrable_sq (1 / 4) (1 / 2) (1 / 4)
  have hexp :
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) (Real.exp 2) 1 binaryQuarterHalfMeasure :=
    hasExpTail_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have haper : IsAperiodicBranching binaryQuarterHalfMeasure :=
    isAperiodicBranching_of_two_pos (by rw [← offspringProb_def, hp2]; norm_num)
  have hleaf1 : leafProb binaryQuarterHalfMeasure 1 = 1 / 2 := by
    have hbr := leafProb_branch_eq binaryQuarterHalfMeasure hp0_pos 1
    simp only [↓reduceIte] at hbr
    rw [tsum_eq_single 0] at hbr
    · simp only [zero_add, pow_one, coeff_leafSeries, hp0, hp1] at hbr; linarith
    · intro j hj; rw [coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries _) (by omega), mul_zero]
  exact ⟨hcrit, hp0, hp1, hp2, h2, hexp, haper, hvar, binaryQuarterHalf_leafProb_pos, hleaf1⟩

/-- Joint non-vacuity witness demonstrating that all standing and Section 4 hypotheses (criticality,
finite variance, exponential tail, aperiodicity, $p_0 > 0$, $p_1 > 0$, $\sigma^2 > 0$, and
$0 < \mathbb{P}(L = \ell)$ for every $\ell \ge 1$) hold simultaneously on a concrete non-binary
offspring distribution (`binaryOffspringMeasure (1/4) (1/2) (1/4)`). -/
theorem nonvacuity_general_offspring_hypotheses :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb μ ℓ := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, hleaf_pos, _⟩ :=
    binaryQuarterHalf_witness_props
  exact ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    by linarith, by linarith, by linarith, hleaf_pos⟩

/-- Counterexample disproving the `f(t, t) = \mathbb{P}(L = t)` claim (`main.tex` line 164)
and the $(1 - p_1)$ prefactors in `\eqref{4}` (`main.tex` line 192) and Lemma 1
(`main.tex` line 197) when $p_1 > 0$. -/
theorem refuted_section2_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      0 < leafProb μ 1 ∧
      jointSubtreeLeafExp μ 1 1 ≠ leafProb μ 1 ∧
      condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount 1 : ℝ)) 1 ≠
        ((1 - offspringProb μ 1) / offspringProb μ 0) *
          (((1 - 1 + 1 : ℕ) : ℝ) * leafProb μ (1 - 1 + 1) * leafProb μ 1 / leafProb μ 1) ∧
      (∑' ℓ : ℕ, ((jointSubtreeLeafExp μ ℓ 1 : ℝ) : ℂ) * (1 / 2 : ℂ) ^ ℓ) ≠
        (((1 - offspringProb μ 1) / offspringProb μ 0 : ℝ) : ℂ) * (1 / 2 : ℂ) ^ 1 *
          deriv (complexLeafGenFun μ) (1 / 2) * ((leafProb μ 1 : ℝ) : ℂ) := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, _, hleaf1⟩ := binaryQuarterHalf_witness_props
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  have hleaf1_pos : 0 < leafProb binaryQuarterHalfMeasure 1 := by linarith
  refine ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    hp0_pos, by linarith, by linarith, hleaf1_pos, ?_, ?_, ?_⟩
  · rw [jointSubtreeLeafExp_self binaryQuarterHalfMeasure hp0_pos 1, hleaf1, hp1]; norm_num
  · rw [lemma1_condExp_subtreeLeafCount binaryQuarterHalfMeasure hp0_pos le_rfl hleaf1_pos,
      hp0, hp1, hleaf1]
    norm_num
  · rw [(hasSum_jointSubtreeLeafExp_pow binaryQuarterHalfMeasure hp0_pos 1
      (y := 1 / 2) (by norm_num)).tsum_eq]
    intro heq
    have hd_ne : deriv (complexLeafGenFun binaryQuarterHalfMeasure) (1 / 2) ≠ 0 :=
      (eq_1_1_first binaryQuarterHalfMeasure hp0_pos (z := 1 / 2) (by norm_num)).1
    have hmul : (((offspringProb binaryQuarterHalfMeasure 0 : ℝ) : ℂ)⁻¹ -
        (((1 - offspringProb binaryQuarterHalfMeasure 1) /
          offspringProb binaryQuarterHalfMeasure 0 : ℝ) : ℂ)) *
        ((1 / 2 : ℂ) ^ 1 * deriv (complexLeafGenFun binaryQuarterHalfMeasure) (1 / 2) *
          ((leafProb binaryQuarterHalfMeasure 1 : ℝ) : ℂ)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · rw [hp0, hp1] at h0; norm_num at h0
    · have hlC : ((leafProb binaryQuarterHalfMeasure 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hleaf1_pos.ne'
      simp only [one_div, pow_one, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
        hlC, or_false] at h1
      rw [one_div] at hd_ne; exact hd_ne h1

/-- Counterexample disproving $g(y, 1) = p_0 y$ (`main.tex` line 235) for all nonzero $y$ with
`‖y‖ ≤ 1` when $p_1 > 0$. -/
theorem refuted_section4_g_one_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      ∀ y : ℂ, ‖y‖ ≤ 1 → y ≠ 0 →
        treeVertexLeafGenFun μ 1 y ≠ ((offspringProb μ 0 : ℝ) : ℂ) * y := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, _, _⟩ := binaryQuarterHalf_witness_props
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  refine ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    hp0_pos, by linarith, by linarith, fun y hy hy0 heq ↦ ?_⟩
  rw [treeVertexLeafGenFun_one binaryQuarterHalfMeasure hp0_pos hy, hp0, hp1] at heq
  have hden : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * y ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_one] at hnorm
    linarith
  have hmul := (div_eq_iff hden).mp heq
  have hnz : ((1 / 4 : ℝ) : ℂ) * y ≠ 0 := by
    refine mul_ne_zero ?_ hy0
    push_cast; norm_num
  have h1 : (1 : ℂ) = 1 - ((1 / 2 : ℝ) : ℂ) * y :=
    mul_left_cancel₀ hnz (by simpa only [mul_one] using hmul)
  have h2 : ((1 / 2 : ℝ) : ℂ) * y = 0 := by linear_combination h1
  have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by push_cast; norm_num
  exact hy0 ((mul_eq_zero.mp h2).resolve_left hhalf)

/-! ### 3. Literal Refutations of `\eqref{14}` and Theorem 2(i)–(ii) -/

/-- Literal refutation of `\eqref{14}` (`main.tex` line 339) under all standing and Section 4
hypotheses: when $p_1 > 0$, the $(1 - p_1)$ prefactor prevents the explicit approximation from
matching $\mathbb{P}(\mathcal{L} = t \mid L = \ell)$ up to $O(\ell^{-1/4} t^{-1})$. -/
theorem refuted_eq_14_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb μ ℓ) ∧
      (¬ ∃ C > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ t : ℕ, 1 ≤ t → t ≤ ℓ →
        |condSubtreeLeafProb μ t ℓ -
          (1 - offspringProb μ 1) *
            ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
              ((ℓ : ℝ) * leafProb μ ℓ))| ≤
          C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ))) ∧
      (∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, ∃ t : ℕ, 1 ≤ t ∧ t ≤ ℓ ∧
        C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) <
          |condSubtreeLeafProb μ t ℓ -
            (1 - offspringProb μ 1) *
              ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
                ((ℓ : ℝ) * leafProb μ ℓ))|) := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, hleaf_pos, hleaf1⟩ :=
    binaryQuarterHalf_witness_props
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  have hdiv : ∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀, ∃ t : ℕ, 1 ≤ t ∧ t ≤ ℓ ∧
      C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ)) <
        |condSubtreeLeafProb binaryQuarterHalfMeasure t ℓ -
          (1 - offspringProb binaryQuarterHalfMeasure 1) *
            ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb binaryQuarterHalfMeasure (ℓ - t + 1) *
              leafProb binaryQuarterHalfMeasure t) /
              ((ℓ : ℝ) * leafProb binaryQuarterHalfMeasure ℓ))| := by
    intro C hC ℓ₀
    have htend := theorem2_part1_aperiodic binaryQuarterHalfMeasure hp0_pos h2 haper (t := 1) le_rfl
    rw [hleaf1] at htend
    have hev_prob : ∀ᶠ ℓ : ℕ in atTop, 3 / 8 < condSubtreeLeafProb binaryQuarterHalfMeasure 1 ℓ :=
      htend.eventually (lt_mem_nhds (by norm_num : (3 / 8 : ℝ) < 1 / 2))
    have hrpow_top : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hev_err : ∀ᶠ ℓ : ℕ in atTop, C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (1 : ℝ)) < 1 / 8 := by
      have ht_div : Tendsto (fun ℓ : ℕ ↦ C / ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (1 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_one] using tendsto_const_nhds.div_atTop hrpow_top
      exact ht_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    obtain ⟨ℓ, ⟨hℓ_ge, hprob_gt⟩, herr_lt⟩ :=
      ((eventually_ge_atTop (max ℓ₀ 1)).and hev_prob |>.and hev_err).exists
    have hℓ1 : 1 ≤ ℓ := (le_max_right ℓ₀ 1).trans hℓ_ge
    have hℓ0 : ℓ₀ ≤ ℓ := (le_max_left ℓ₀ 1).trans hℓ_ge
    refine ⟨ℓ, hℓ0, 1, le_rfl, hℓ1, ?_⟩
    have hlℓ_pos : (0 : ℝ) < (ℓ : ℝ) * leafProb binaryQuarterHalfMeasure ℓ :=
      mul_pos (by positivity) (hleaf_pos ℓ hℓ1)
    have hR1 : (((ℓ - 1 + 1 : ℕ) : ℝ) * leafProb binaryQuarterHalfMeasure (ℓ - 1 + 1) *
          leafProb binaryQuarterHalfMeasure 1) /
        ((ℓ : ℝ) * leafProb binaryQuarterHalfMeasure ℓ) = 1 / 2 := by
      rw [show ℓ - 1 + 1 = ℓ by omega, mul_div_cancel_left₀ _ hlℓ_pos.ne', hleaf1]
    rw [Nat.cast_one, hR1, hp1]
    have hdiff : (1 / 8 : ℝ) < |condSubtreeLeafProb binaryQuarterHalfMeasure 1 ℓ -
        (1 - 1 / 2) * (1 / 2)| := by
      have : (1 / 8 : ℝ) < condSubtreeLeafProb binaryQuarterHalfMeasure 1 ℓ -
          (1 - 1 / 2) * (1 / 2) := by linarith
      exact this.trans_le (le_abs_self _)
    exact herr_lt.trans hdiff
  refine ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    hp0_pos, by linarith, by linarith, hleaf_pos, ?_, hdiv⟩
  rintro ⟨C, hC, ℓ₀, hle⟩
  obtain ⟨ℓ, hge, t, ht1, htℓ, hlt⟩ := hdiv C hC ℓ₀
  exact not_le_of_gt hlt (hle ℓ hge t ht1 htℓ)

/-- Literal refutation of Theorem 2(i) (`main.tex` lines 135–140) under all standing and Section 4
hypotheses: when $p_1 > 0$, for every $t \ge 1$ the conditional probability
$\mathbb{P}(\mathcal{L} = t \mid L = \ell)$ does not converge to $(1 - p_1)\mathbb{P}(L = t)$,
and the conditional leaf-count distributions remain tight across all $\ell \ge 1$. -/
theorem refuted_theorem2_part1_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb μ ℓ) ∧
      (∀ t : ℕ, 1 ≤ t →
        ¬ Tendsto (fun ℓ : ℕ ↦ condSubtreeLeafProb μ t ℓ) atTop
          (𝓝 ((1 - offspringProb μ 1) * leafProb μ t))) ∧
      (∀ ε > 0, ∃ K₀ : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ →
        1 - ε ≤ ∑ t ∈ Finset.Icc 1 K₀, condSubtreeLeafProb μ t ℓ) := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, hleaf_pos, _⟩ :=
    binaryQuarterHalf_witness_props
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  refine ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    hp0_pos, by linarith, by linarith, hleaf_pos, fun t ht hlim ↦ ?_, fun ε hε ↦ ?_⟩
  · have htend := theorem2_part1_aperiodic binaryQuarterHalfMeasure hp0_pos h2 haper ht
    have heq := tendsto_nhds_unique htend hlim
    have hpt := hleaf_pos t ht
    rw [hp1] at heq
    linarith
  · obtain ⟨K₀, hK₀⟩ := theorem2_part1_tight binaryQuarterHalfMeasure hp0_pos h2 ε hε
    exact ⟨K₀, fun ℓ hℓ ↦ hK₀ ℓ hℓ (hleaf_pos ℓ hℓ)⟩

private lemma sum_Icc_gt_sqrt_div_log_sq_eq (μ : Measure ℕ) (ℓ : ℕ) :
    (∑ t ∈ Finset.Icc 1 ℓ,
      if Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 < (t : ℝ) then
        condSubtreeLeafProb μ t ℓ
      else 0) =
    condSubtreeLeafTailProb μ
      (Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)) ℓ := by
  rw [condSubtreeLeafTailProb_def, ← Finset.sum_filter]
  congr 1
  ext t
  have hx_nn : 0 ≤ Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 := by positivity
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, ← Nat.floor_lt hx_nn]
  omega

/-- Literal refutation of Theorem 2(ii) (`main.tex` lines 140–145) under all standing and Section 4
hypotheses: when $p_1 > 0$, $\mathbb{P}(\mathcal{L} > \ell^{1/2} / \log^2 \ell \mid L = \ell)$
converges to $0$ rather than $p_1 + O(\ell^{-1/4} \log \ell)$ and is not bounded away from zero as
$\ell \to \infty$ (verified in both `condSubtreeLeafTailProb` and direct threshold-sum form). -/
theorem refuted_theorem2_part2_counterexample :
    ∃ (μ : Measure ℕ) (_ : ProbabilityTheory.IsCriticalOffspring μ) (K β : ℝ),
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      ProbabilityTheory.HasExpTail (Nat.cast : ℕ → ℝ) K β μ ∧
      IsAperiodicBranching μ ∧
      0 < offspringProb μ 0 ∧
      0 < offspringProb μ 1 ∧
      0 < offspringVariance μ ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < leafProb μ ℓ) ∧
      Tendsto
        (fun ℓ : ℕ ↦
          condSubtreeLeafTailProb μ
            (Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)) ℓ)
        atTop (𝓝 0) ∧
      Tendsto
        (fun ℓ : ℕ ↦
          ∑ t ∈ Finset.Icc 1 ℓ,
            if Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 < (t : ℝ) then
              condSubtreeLeafProb μ t ℓ
            else 0)
        atTop (𝓝 0) ∧
      (¬ ∃ c > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
        c ≤ condSubtreeLeafTailProb μ
          (Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)) ℓ) ∧
      (∀ C > 0, ∃ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀,
        let τ := Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) <
          |condSubtreeLeafTailProb μ τ ℓ - offspringProb μ 1|) ∧
      (∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀,
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) <
          |condSubtreeLeafTailProb μ
              (Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)) ℓ -
            offspringProb μ 1|) ∧
      (∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀,
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) <
          |(∑ t ∈ Finset.Icc 1 ℓ,
              if Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 < (t : ℝ) then
                condSubtreeLeafProb μ t ℓ
              else 0) - offspringProb μ 1|) := by
  obtain ⟨hcrit, hp0, hp1, _, h2, hexp, haper, hvar, hleaf_pos, _⟩ :=
    binaryQuarterHalf_witness_props
  have hp0_pos : 0 < offspringProb binaryQuarterHalfMeasure 0 := by linarith
  let fTail : ℕ → ℝ := fun ℓ ↦
    condSubtreeLeafTailProb binaryQuarterHalfMeasure
      (Nat.floor (Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2)) ℓ
  obtain ⟨C₁, hC₁, ℓ₁, hbd⟩ :=
    theorem2_part2_aperiodic binaryQuarterHalfMeasure hp0_pos h2 haper
  have hlog_div_tend : Tendsto (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have h18_top : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    have h8_tend : Tendsto (fun ℓ : ℕ ↦ (8 : ℝ) / (ℓ : ℝ) ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h18_top
    refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ ?_) ?_ h8_tend
    · rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ)))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
      have hr18_pos : 0 < (ℓ : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hℓ_pos _
      have hlog_le : Real.log (ℓ : ℝ) ≤ 8 * (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
        have hlp : Real.log (ℓ : ℝ) = 8 * Real.log ((ℓ : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [Real.log_rpow hℓ_pos]; ring
        linarith [Real.log_le_sub_one_of_pos hr18_pos]
      have h14_eq : (ℓ : ℝ) ^ (1 / 4 : ℝ) = (ℓ : ℝ) ^ (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hℓ_pos]; norm_num
      calc Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)
          ≤ (8 * (ℓ : ℝ) ^ (1 / 8 : ℝ)) / ((ℓ : ℝ) ^ (1 / 8 : ℝ) * (ℓ : ℝ) ^ (1 / 8 : ℝ)) := by
            rw [← h14_eq]; exact div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hℓ_pos.le _)
        _ = 8 / (ℓ : ℝ) ^ (1 / 8 : ℝ) := by field_simp [hr18_pos.ne']
  have hfTail_tend : Tendsto fTail atTop (𝓝 0) := by
    have hC_tend : Tendsto (fun ℓ : ℕ ↦ C₁ * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_div_tend.const_mul C₁
    refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ ?_) ?_ hC_tend
    · dsimp [fTail]; rw [condSubtreeLeafTailProb_def]
      exact Finset.sum_nonneg fun t _ ↦ condSubtreeLeafProb_nonneg _ t ℓ
    · filter_upwards [eventually_ge_atTop ℓ₁] with ℓ hℓ
      exact hbd ℓ hℓ
  have hsum_tend :
      Tendsto (fun ℓ : ℕ ↦
        ∑ t ∈ Finset.Icc 1 ℓ,
          if Real.sqrt (ℓ : ℝ) / Real.log (ℓ : ℝ) ^ 2 < (t : ℝ) then
            condSubtreeLeafProb binaryQuarterHalfMeasure t ℓ
          else 0) atTop (𝓝 0) :=
    hfTail_tend.congr fun ℓ ↦ (sum_Icc_gt_sqrt_div_log_sq_eq binaryQuarterHalfMeasure ℓ).symm
  have hnot_bd : ¬ ∃ c > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, c ≤ fTail ℓ := by
    rintro ⟨c, hc, ℓ₀, hle⟩
    obtain ⟨ℓ, hlt, hge⟩ :=
      ((hfTail_tend.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop ℓ₀)).exists
    linarith [hle ℓ hge]
  have hfail_unif : ∀ C > 0, ∀ ℓ₀ : ℕ, ∃ ℓ ≥ ℓ₀,
      C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) <
        |fTail ℓ - offspringProb binaryQuarterHalfMeasure 1| := by
    intro C hC ℓ₀
    have hev1 : ∀ᶠ ℓ : ℕ in atTop, fTail ℓ < 1 / 8 :=
      hfTail_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    have hev2 : ∀ᶠ ℓ : ℕ in atTop,
        C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)) < 1 / 8 := by
      have ht : Tendsto (fun ℓ : ℕ ↦ C * (Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (1 / 4 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hlog_div_tend.const_mul C
      exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    obtain ⟨ℓ, ⟨hge, h1⟩, h2'⟩ :=
      ((eventually_ge_atTop ℓ₀).and hev1 |>.and hev2).exists
    refine ⟨ℓ, hge, ?_⟩
    rw [hp1]
    have hgt : (1 / 8 : ℝ) < |fTail ℓ - 1 / 2| := by
      have : (1 / 8 : ℝ) < 1 / 2 - fTail ℓ := by linarith
      exact this.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    exact h2'.trans hgt
  refine ⟨binaryQuarterHalfMeasure, hcrit, Real.exp 2, 1, h2, hexp, haper,
    hp0_pos, by linarith, by linarith, hleaf_pos, hfTail_tend, hsum_tend, hnot_bd,
    fun C hC ↦ ⟨0, hfail_unif C hC 0⟩, hfail_unif, fun C hC ℓ₀ ↦ ?_⟩
  obtain ⟨ℓ, hge, hlt⟩ := hfail_unif C hC ℓ₀
  exact ⟨ℓ, hge, by simpa only [sum_Icc_gt_sqrt_div_log_sq_eq] using hlt⟩

end Papers.arxiv_2305_03690
