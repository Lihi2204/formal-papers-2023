module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Properties of the Beta-Pochhammer Kernel and Lemma 3.2

This module establishes the monotonicity, positivity, asymptotic Beta-function limit, and
limit-interchange theorems for the Beta-Pochhammer weight kernel
$$U_{k,n} = \frac{N \left[\left(\frac{a}{N}\right)_{n+1}\right]^2}
                 {(n-k)!\left(\frac{2a}{N}\right)_{n+k+1}}$$
studied in Section 3 (Lemma 3.2) of Li and Yan (`arXiv:2305.14031`).

## Main declarations

- `betaKernel_nonneg`, `betaKernel_pos`: nonnegativity and strict positivity of `betaKernel`.
- `betaKernel_antitone_k`, `betaKernel_le_zero`: monotonicity in `k`.
- `betaKernel_strictMono_n`, `betaKernel_mono_n`: monotonicity in `n`.
- `tendsto_betaKernel`, `betaKernel_le_limit`: convergence to $N / B(a/N, a/N)$ via
  `Real.GammaSeq_tendsto_Gamma`, and the resulting uniform upper bound.
- `summable_log_rpow_div_rpow_add`: summability of the log-power majorant from Lemma 3.2.
- `lemma_3_2`, `tendsto_sum_betaKernel_mul_of_summable`,
  `tendsto_sum_betaKernel_mul_real_of_summable`: dominated convergence limit interchange.
- `tendsto_sum_betaKernel_mul_of_tendsto_sum`,
  `tendsto_sum_betaKernel_mul_real_of_tendsto_sum`: Abel summation limit transfer for
  conditionally convergent series.
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Filter Finset
open scoped Topology

/-! ### Elementary Properties of `betaKernel` -/

private theorem ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private theorem ascPochhammer_eval_eq_prod (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = ∏ j ∈ Finset.range n, (x + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private theorem div_pos_of_le {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) :
    0 < (a : ℝ) / (N : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by positivity
  have hN' : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans ha hN
    positivity
  exact div_pos ha' hN'

private theorem two_mul_div_pos_of_le {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) :
    0 < (2 * a : ℝ) / (N : ℝ) := by
  have h := div_pos_of_le ha hN
  linarith [show (2 * a : ℝ) / (N : ℝ) = 2 * ((a : ℝ) / (N : ℝ)) by ring]

/-- Definitional equation for `betaKernel`. -/
theorem betaKernel_def (N a k n : ℕ) :
    betaKernel N a k n =
      (N : ℝ) * ((ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N)) ^ 2 /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) :=
  rfl

/-- The Beta-Pochhammer kernel $U_{k,n}$ is always nonnegative. -/
theorem betaKernel_nonneg (N a k n : ℕ) : 0 ≤ betaKernel N a k n := by
  rw [betaKernel_def]
  refine div_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)) ?_
  exact mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_eval_nonneg (by positivity) _)

/-- For $1 \le a \le N$, the Beta-Pochhammer kernel $U_{k,n}$ is strictly positive. -/
theorem betaKernel_pos {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) :
    0 < betaKernel N a k n := by
  rw [betaKernel_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans ha hN
    positivity
  have hp1 : 0 < (ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N) :=
    ascPochhammer_eval_pos (div_pos_of_le ha hN) (n + 1)
  have hp2 : 0 < (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) :=
    ascPochhammer_eval_pos (two_mul_div_pos_of_le ha hN) (n + k + 1)
  have hfac : (0 : ℝ) < ((n - k).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  positivity

/-- Ratio identity in $k$: for $k + 1 \le n$,
$$U_{k+1, n} = U_{k, n} \cdot \frac{n - k}{n + k + 1 + 2a/N}.$$ -/
theorem betaKernel_succ_k_eq {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k + 1 ≤ n) :
    betaKernel N a (k + 1) n =
      betaKernel N a k n *
        (((n - k : ℕ) : ℝ) / ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ))) := by
  simp only [betaKernel_def]
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfac : ((n - k).factorial : ℝ) =
      (((n - k : ℕ) : ℝ)) * ((n - (k + 1)).factorial : ℝ) := by
    have h : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    exact_mod_cast h
  have hadd : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
  have hpoch : (ascPochhammer ℝ (n + (k + 1) + 1)).eval ((2 * a : ℝ) / N) =
      (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) *
        ((2 * a : ℝ) / N + ((n + k + 1 : ℕ) : ℝ)) := by
    rw [hadd, ascPochhammer_succ_eval]
  have h2a : 0 < (2 * a : ℝ) / (N : ℝ) := two_mul_div_pos_of_le ha hN
  have hpne : (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) ≠ 0 :=
    ascPochhammer_eval_ne_zero h2a (n + k + 1)
  have hfne : ((n - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hnkne : (((n - k : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < n - k := by omega
    positivity
  have hdenne : (n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ) ≠ 0 := by positivity
  rw [hfac, hpoch]
  push_cast
  field_simp [hpne, hfne, hnkne, hdenne]
  ring

/-- For $k + 1 \le n$, $U_{k+1, n} < U_{k, n}$. -/
theorem betaKernel_strictAnti_k {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k + 1 ≤ n) :
    betaKernel N a (k + 1) n < betaKernel N a k n := by
  rw [betaKernel_succ_k_eq ha hN hkn]
  have hpos : 0 < betaKernel N a k n := betaKernel_pos ha hN
  have h2a : 0 < (2 * a : ℝ) / (N : ℝ) := two_mul_div_pos_of_le ha hN
  have hden : 0 < (n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ) := by positivity
  have hnum : (((n - k : ℕ) : ℝ)) < (n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ) := by
    have hle : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.sub_le n k)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt : (((n - k : ℕ) : ℝ) / ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ))) < 1 :=
    (div_lt_one hden).2 hnum
  nlinarith

/-- For $k + 1 \le n$, $U_{k+1, n} \le U_{k, n}$. -/
theorem betaKernel_antitone_k {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k + 1 ≤ n) :
    betaKernel N a (k + 1) n ≤ betaKernel N a k n :=
  le_of_lt (betaKernel_strictAnti_k ha hN hkn)

/-- Monotonicity in $k$: for $k_1 \le k_2 \le n$, $U_{k_2, n} \le U_{k_1, n}$. -/
theorem betaKernel_le_of_le_k {N a k₁ k₂ n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (hk : k₁ ≤ k₂) (hn : k₂ ≤ n) :
    betaKernel N a k₂ n ≤ betaKernel N a k₁ n := by
  induction hk with
  | refl => exact le_rfl
  | @step m hkm ih =>
    exact le_trans (betaKernel_antitone_k ha hN hn) (ih (by omega))

/-- For $k \le n$, $U_{k, n} \le U_{0, n}$ (`main.tex:506`). -/
theorem betaKernel_le_zero {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k ≤ n) :
    betaKernel N a k n ≤ betaKernel N a 0 n :=
  betaKernel_le_of_le_k ha hN (Nat.zero_le k) hkn

/-- Ratio identity in $n$ (`main.tex:508`): for $k \le n$,
$$U_{k, n+1} = U_{k, n} \cdot \frac{(n + 1 + a/N)^2}{(n - k + 1)(n + k + 1 + 2a/N)}.$$ -/
theorem betaKernel_succ_n_eq {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k ≤ n) :
    betaKernel N a k (n + 1) =
      betaKernel N a k n *
        (((n + 1 : ℝ) + (a : ℝ) / (N : ℝ)) ^ 2 /
          ((((n - k : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ)))) := by
  simp only [betaKernel_def]
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hfac : ((n + 1 - k).factorial : ℝ) =
      (((n - k : ℕ) : ℝ) + 1) * ((n - k).factorial : ℝ) := by
    rw [hsub, Nat.factorial_succ]
    push_cast
    rfl
  have hadd : n + 1 + k + 1 = (n + k + 1) + 1 := by omega
  have hpoch1 : (ascPochhammer ℝ (n + 1 + 1)).eval ((a : ℝ) / N) =
      (ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N) * ((a : ℝ) / N + ((n + 1 : ℕ) : ℝ)) := by
    rw [ascPochhammer_succ_eval]
  have hpoch2 : (ascPochhammer ℝ (n + 1 + k + 1)).eval ((2 * a : ℝ) / N) =
      (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) *
        ((2 * a : ℝ) / N + ((n + k + 1 : ℕ) : ℝ)) := by
    rw [hadd, ascPochhammer_succ_eval]
  have h2a : 0 < (2 * a : ℝ) / (N : ℝ) := two_mul_div_pos_of_le ha hN
  have hpne : (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) ≠ 0 :=
    ascPochhammer_eval_ne_zero h2a (n + k + 1)
  have hfne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1ne : (((n - k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have h2ne : (n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ) ≠ 0 := by positivity
  rw [hfac, hpoch1, hpoch2]
  push_cast
  field_simp [hpne, hfne, h1ne, h2ne]
  ring

/-- For $k \le n$, $U_{k, n} < U_{k, n+1}$ (`main.tex:508`). -/
theorem betaKernel_strictMono_n {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k ≤ n) :
    betaKernel N a k n < betaKernel N a k (n + 1) := by
  rw [betaKernel_succ_n_eq ha hN hkn]
  have hpos : 0 < betaKernel N a k n := betaKernel_pos ha hN
  have hx : 0 < (a : ℝ) / (N : ℝ) := div_pos_of_le ha hN
  have h2a : (2 * a : ℝ) / (N : ℝ) = 2 * ((a : ℝ) / (N : ℝ)) := by ring
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hden : 0 < (((n - k : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ)) := by
    have h2pos : 0 < (2 * a : ℝ) / (N : ℝ) := two_mul_div_pos_of_le ha hN
    positivity
  have hdiff :
      ((n + 1 : ℝ) + (a : ℝ) / (N : ℝ)) ^ 2 -
        (((n - k : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ)) =
        ((k : ℝ) + (a : ℝ) / (N : ℝ)) ^ 2 := by
    rw [hsub, h2a]
    ring
  have hsq : 0 < ((k : ℝ) + (a : ℝ) / (N : ℝ)) ^ 2 := by positivity
  have hgt : 1 < ((n + 1 : ℝ) + (a : ℝ) / (N : ℝ)) ^ 2 /
      ((((n - k : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) + (2 * a : ℝ) / (N : ℝ))) :=
    (one_lt_div hden).2 (by linarith)
  nlinarith

/-- For $k \le n$, $U_{k, n} \le U_{k, n+1}$. -/
theorem betaKernel_mono_n {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k ≤ n) :
    betaKernel N a k n ≤ betaKernel N a k (n + 1) :=
  le_of_lt (betaKernel_strictMono_n ha hN hkn)

/-- Monotonicity in $n$: for $k \le n_1 \le n_2$, $U_{k, n_1} \le U_{k, n_2}$. -/
theorem betaKernel_le_of_le_n {N a k n₁ n₂ : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (hk : k ≤ n₁) (hn : n₁ ≤ n₂) :
    betaKernel N a k n₁ ≤ betaKernel N a k n₂ := by
  induction hn with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans ih (betaKernel_mono_n ha hN (le_trans hk hm))

/-! ### Asymptotic Limit and Uniform Upper Bound -/

private theorem factorial_ratio_eq_prod {k n : ℕ} (hkn : k ≤ n) :
    ((n.factorial : ℝ) ^ 2) / (((n - k).factorial : ℝ) * ((n + k).factorial : ℝ)) =
      ∏ j ∈ Finset.range k, (((n : ℝ) - (j : ℝ)) / ((n : ℝ) + (j : ℝ) + 1)) := by
  induction k with
  | zero =>
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    simp only [Nat.sub_zero, add_zero, Finset.range_zero, Finset.prod_empty]
    field_simp [hfne]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac1 : ((n - k).factorial : ℝ) =
        ((n : ℝ) - (k : ℝ)) * ((n - (k + 1)).factorial : ℝ) := by
      have h : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      rw [h, Nat.cast_mul, Nat.cast_sub (by omega)]
    have hfac2 : ((n + (k + 1)).factorial : ℝ) =
        ((n : ℝ) + (k : ℝ) + 1) * ((n + k).factorial : ℝ) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have h1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n : ℝ) - (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
      linarith
    have h4 : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac1, hfac2]
    field_simp [h1, h2, h3, h4]

private theorem tendsto_nat_sub_div_add (j : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - (j : ℝ)) / ((n : ℝ) + (j : ℝ) + 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun n : ℕ => 1 - (j : ℝ) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  have hden : Tendsto (fun n : ℕ => 1 + ((j : ℝ) + 1) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hdiv : Tendsto (fun n : ℕ =>
      (1 - (j : ℝ) * ((1 : ℝ) / (n : ℝ))) / (1 + ((j : ℝ) + 1) * ((1 : ℝ) / (n : ℝ))))
      atTop (𝓝 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : (n : ℝ) + (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hd0]
  ring

private theorem tendsto_nat_div_add (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun n : ℕ => 1 + (k : ℝ) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (k : ℝ) * ((1 : ℝ) / (n : ℝ))))
      atTop (𝓝 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hd0]

private theorem betaKernel_eq_gammaSeq_prod {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (hn : 1 ≤ n) :
    betaKernel N a k n =
      (N : ℝ) * (Real.GammaSeq ((2 * a : ℝ) / N) (n + k) /
          (Real.GammaSeq ((a : ℝ) / N) n) ^ 2) *
        (((n.factorial : ℝ) ^ 2) / (((n - k).factorial : ℝ) * ((n + k).factorial : ℝ))) *
        (((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ ((2 * a : ℝ) / N)) := by
  set s : ℝ := (a : ℝ) / (N : ℝ)
  have hs : 0 < s := div_pos_of_le ha hN
  have h2s : (2 * a : ℝ) / (N : ℝ) = 2 * s := by simp [s]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
  have hp1_ne : (ascPochhammer ℝ (n + 1)).eval s ≠ 0 := ascPochhammer_eval_ne_zero hs (n + 1)
  have hp2_ne : (ascPochhammer ℝ (n + k + 1)).eval (2 * s) ≠ 0 :=
    ascPochhammer_eval_ne_zero (by linarith) (n + k + 1)
  have hf1_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf2_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf3_ne : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hr2_ne : (((n + k : ℕ) : ℝ) ^ (2 * s)) ≠ 0 :=
    (Real.rpow_pos_of_pos hnk_pos (2 * s)).ne'
  have hsq_rpow : ((n : ℝ) ^ s) ^ 2 = (n : ℝ) ^ (2 * s) := by
    rw [sq, ← Real.rpow_add hn_pos, two_mul]
  have hdiv_rpow : ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ (2 * s) =
      (n : ℝ) ^ (2 * s) / ((n + k : ℕ) : ℝ) ^ (2 * s) :=
    Real.div_rpow hn_pos.le hnk_pos.le (2 * s)
  rw [betaKernel_def, h2s]
  simp only [Real.GammaSeq, ← ascPochhammer_eval_eq_prod]
  rw [hdiv_rpow]
  have hsq' : ((n : ℝ) ^ s * (n.factorial : ℝ) / (ascPochhammer ℝ (n + 1)).eval s) ^ 2 =
      (n : ℝ) ^ (2 * s) * (n.factorial : ℝ) ^ 2 / ((ascPochhammer ℝ (n + 1)).eval s) ^ 2 := by
    rw [div_pow, mul_pow, hsq_rpow]
  rw [hsq']
  have hr12_ne : (n : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (2 * s)).ne'
  field_simp [hp1_ne, hp2_ne, hf1_ne, hf2_ne, hf3_ne, hr12_ne, hr2_ne]
  rfl

/-- For every fixed $k \in \mathbb{N}$ and $1 \le a \le N$,
$$\lim_{n \to \infty} U_{k,n} = \frac{N}{B(a/N, a/N)}$$
(`main.tex:504`). -/
theorem tendsto_betaKernel {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (k : ℕ) :
    Tendsto (fun n : ℕ => betaKernel N a k n) atTop
      (𝓝 ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N))) := by
  set s : ℝ := (a : ℝ) / (N : ℝ)
  have hs : 0 < s := div_pos_of_le ha hN
  have h2s : (2 * a : ℝ) / (N : ℝ) = s + s := by simp [s]; ring
  have hGamma_ne : (Real.Gamma s) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_pos_of_pos hs).ne'
  have hf1 : Tendsto (fun n : ℕ =>
      (N : ℝ) * (Real.GammaSeq ((2 * a : ℝ) / N) (n + k) / (Real.GammaSeq s n) ^ 2))
      atTop (𝓝 ((N : ℝ) * (Real.Gamma ((2 * a : ℝ) / N) / (Real.Gamma s) ^ 2))) := by
    have hnum := (Real.GammaSeq_tendsto_Gamma ((2 * a : ℝ) / N)).comp (tendsto_add_atTop_nat k)
    have hden := (Real.GammaSeq_tendsto_Gamma s).pow 2
    exact tendsto_const_nhds.mul (hnum.div hden hGamma_ne)
  have hf2 : Tendsto (fun n : ℕ =>
      ((n.factorial : ℝ) ^ 2) / (((n - k).factorial : ℝ) * ((n + k).factorial : ℝ)))
      atTop (𝓝 1) := by
    have hprod : ∀ m : ℕ, Tendsto (fun n : ℕ =>
        ∏ j ∈ Finset.range m, (((n : ℝ) - (j : ℝ)) / ((n : ℝ) + (j : ℝ) + 1)))
        atTop (𝓝 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simpa only [Finset.prod_range_succ, one_mul] using ih.mul (tendsto_nat_sub_div_add m)
    refine (hprod k).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (factorial_ratio_eq_prod hn).symm
  have hf3 : Tendsto (fun n : ℕ =>
      ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ ((2 * a : ℝ) / N)) atTop (𝓝 1) := by
    simpa using (tendsto_nat_div_add k).rpow_const (p := (2 * a : ℝ) / N) (Or.inl one_ne_zero)
  have hlim : (N : ℝ) * (Real.Gamma ((2 * a : ℝ) / N) / (Real.Gamma s) ^ 2) * 1 * 1 =
      (N : ℝ) / ProbabilityTheory.beta s s := by
    rw [mul_one, mul_one, ProbabilityTheory.beta, h2s, sq]
    have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hG2s : Real.Gamma (s + s) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hs hs)).ne'
    field_simp [hGs, hG2s]
  have hcomb := ((hf1.mul hf2).mul hf3)
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (betaKernel_eq_gammaSeq_prod ha hN hn).symm

/-- Uniform upper bound: for $1 \le a \le N$ and $k \le n$,
$$U_{k,n} \le \frac{N}{B(a/N, a/N)}.$$ -/
theorem betaKernel_le_limit {N a k n : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (hkn : k ≤ n) :
    betaKernel N a k n ≤ (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) := by
  refine ge_of_tendsto (tendsto_betaKernel ha hN k) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact betaKernel_le_of_le_n ha hN hkn hm

/-! ### Summability of the Log-Power Majorant -/

/-- The log-power majorant from Lemma 3.2 is summable whenever $p > 1$, $\varepsilon > 0$,
$C > 0$, and $1 \le a \le N$. -/
theorem summable_log_rpow_div_rpow_add {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    {ε p C : ℝ} (q : ℝ) (hε : 0 < ε) (hp : 1 < p) (hC : 0 < C) :
    Summable (fun k : ℕ => C * (Real.log (N * k + N + a : ℝ)) ^ q / ((k : ℝ) ^ p + ε)) := by
  set p' : ℝ := (1 + p) / 2
  have hp'1 : 1 < p' := by simp [p']; linarith
  have hδ : 0 < p - p' := by simp [p']; linarith
  have hN1 : 1 ≤ N := le_trans ha hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set f : ℕ → ℝ := fun k => (N * k + N + a : ℝ)
  have hf_ge2 : ∀ k : ℕ, (2 : ℝ) ≤ f k := fun k => by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN1
    have h2 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.2 ha
    have h3 : (0 : ℝ) ≤ (N : ℝ) * (k : ℝ) := by positivity
    simp only [f]
    linarith
  have hf_top : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN1
    simp only [f]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) a]
  have hlo := (isLittleO_log_rpow_rpow_atTop q hδ).comp_tendsto hf_top
  set K : ℝ := C * (3 * (N : ℝ)) ^ (p - p')
  have hKpos : 0 < K := by positivity
  have hbound := hlo.bound (inv_pos.2 hKpos)
  refine Summable.of_norm_bounded_eventually_nat (Real.summable_nat_rpow_inv.2 hp'1) ?_
  filter_upwards [hbound, eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogpos : 0 < Real.log (f k) := Real.log_pos (by linarith [hf_ge2 k])
  have hrlogpos : 0 < (Real.log (f k)) ^ q := Real.rpow_pos_of_pos hlogpos q
  have hdenpos : 0 < (k : ℝ) ^ p + ε := by positivity
  have hterm_nonneg : 0 ≤ C * (Real.log (f k)) ^ q / ((k : ℝ) ^ p + ε) := by positivity
  rw [Real.norm_of_nonneg hterm_nonneg]
  have hfk_le : f k ≤ (3 * (N : ℝ)) * (k : ℝ) := by
    have haN : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk1
    simp only [f]
    nlinarith
  have hfk_pow : (f k) ^ (p - p') ≤ (3 * (N : ℝ)) ^ (p - p') * (k : ℝ) ^ (p - p') := by
    calc (f k) ^ (p - p')
        ≤ ((3 * (N : ℝ)) * (k : ℝ)) ^ (p - p') :=
          Real.rpow_le_rpow (by linarith [hf_ge2 k]) hfk_le hδ.le
      _ = (3 * (N : ℝ)) ^ (p - p') * (k : ℝ) ^ (p - p') :=
          Real.mul_rpow (by positivity) hkpos.le
  have hk' : (Real.log (f k)) ^ q ≤ K⁻¹ * (f k) ^ (p - p') := by
    have h1 := hk
    dsimp only [Function.comp_apply] at h1
    rw [Real.norm_of_nonneg hrlogpos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hf_ge2 k]) _)] at h1
    exact h1
  have hnum_le : C * (Real.log (f k)) ^ q ≤ (k : ℝ) ^ (p - p') := by
    calc C * (Real.log (f k)) ^ q
        ≤ C * (K⁻¹ * (f k) ^ (p - p')) := mul_le_mul_of_nonneg_left hk' hC.le
      _ ≤ C * (K⁻¹ * ((3 * (N : ℝ)) ^ (p - p') * (k : ℝ) ^ (p - p'))) := by
          gcongr
      _ = (k : ℝ) ^ (p - p') := by
          have h3N : (3 * (N : ℝ)) ^ (p - p') ≠ 0 := by positivity
          have hCne : C ≠ 0 := hC.ne'
          simp only [K]
          field_simp [h3N, hCne]
  have hdiv_le : C * (Real.log (f k)) ^ q / ((k : ℝ) ^ p + ε) ≤
      (k : ℝ) ^ (p - p') / (k : ℝ) ^ p := by
    calc C * (Real.log (f k)) ^ q / ((k : ℝ) ^ p + ε)
        ≤ (k : ℝ) ^ (p - p') / ((k : ℝ) ^ p + ε) :=
          div_le_div_of_nonneg_right hnum_le hdenpos.le
      _ ≤ (k : ℝ) ^ (p - p') / (k : ℝ) ^ p :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hkpos.le _) (Real.rpow_pos_of_pos hkpos p)
            (by linarith)
  refine hdiv_le.trans_eq ?_
  have hkp : (k : ℝ) ^ p = (k : ℝ) ^ (p - p') * (k : ℝ) ^ p' := by
    rw [← Real.rpow_add hkpos, sub_add_cancel]
  have hkp1 : (k : ℝ) ^ (p - p') ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
  have hkp2 : (k : ℝ) ^ p' ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
  rw [hkp]
  field_simp [hkp1, hkp2]

/-! ### Abel Summation and Limit-Interchange Theorems -/

private theorem abel_summation_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → ℝ) (f : ℕ → E) (S : E) :
    ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), u k • f k =
        u 0 • S + u n • ((∑ j ∈ Finset.range (n + 1), f j) - S) +
          ∑ k ∈ Finset.range n,
            (u k - u (k + 1)) • ((∑ j ∈ Finset.range (k + 1), f j) - S) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero, ← smul_add, add_sub_cancel]
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n + 1), ih]
    conv_rhs => rw [Finset.sum_range_succ (n := n)]
    set Rn := (∑ j ∈ Finset.range (n + 1), f j) - S
    set Rn1 := (∑ j ∈ Finset.range (n + 2), f j) - S
    have hfn1 : f (n + 1) = Rn1 - Rn := by
      simp only [Rn, Rn1, Finset.sum_range_succ (n := n + 1)]
      abel
    rw [hfn1, smul_sub (u (n + 1)), sub_smul (u n)]
    abel

private theorem sum_Ico_sub_succ (u : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ico K n, (u k - u (k + 1)) = u K - u n := by
  induction hKn with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private theorem sum_range_sub_succ (u : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (u k - u (k + 1)) = u 0 - u K := by
  simpa [Nat.Ico_zero_eq_range] using sum_Ico_sub_succ u (Nat.zero_le K)

private theorem tendsto_sum_betaKernel_smul_of_tendsto_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (f : ℕ → E) (S : E)
    (hS : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), f k) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), betaKernel N a k n • f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) • S)) := by
  set L : ℝ := (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)
  have hLpos : 0 < L := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans ha hN
      positivity
    have hs : 0 < (a : ℝ) / (N : ℝ) := div_pos_of_le ha hN
    exact div_pos hNpos (ProbabilityTheory.beta_pos hs hs)
  set R : ℕ → E := fun k => (∑ j ∈ Finset.range (k + 1), f j) - S
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using hS.sub (tendsto_const_nhds (x := S))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hR_ev := (Metric.tendsto_atTop.1 hR) (ε / (6 * L)) (by positivity)
  rcases hR_ev with ⟨K₀, hK₀⟩
  set M : ℝ := 1 + ∑ k ∈ Finset.range K₀, ‖R k‖
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ k ∈ Finset.range K₀, ‖R k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hR_le_M : ∀ k ∈ Finset.range K₀, ‖R k‖ ≤ M := fun k hk => by
    have h1 : ‖R k‖ ≤ ∑ j ∈ Finset.range K₀, ‖R j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (R j)) hk
    linarith
  have hU0 : Tendsto (fun n : ℕ => betaKernel N a 0 n) atTop (𝓝 L) :=
    tendsto_betaKernel ha hN 0
  have hUK : Tendsto (fun n : ℕ => betaKernel N a K₀ n) atTop (𝓝 L) :=
    tendsto_betaKernel ha hN K₀
  have hhead_lim : Tendsto (fun n : ℕ => (betaKernel N a 0 n - betaKernel N a K₀ n) * M)
      atTop (𝓝 0) := by
    simpa using (hU0.sub hUK).mul (tendsto_const_nhds (x := M))
  have hfirst_lim : Tendsto (fun n : ℕ => |betaKernel N a 0 n - L| * ‖S‖) atTop (𝓝 0) := by
    simpa using ((hU0.sub (tendsto_const_nhds (x := L))).abs).mul (tendsto_const_nhds (x := ‖S‖))
  rcases (Metric.tendsto_atTop.1 hhead_lim) (ε / 3) (by positivity) with ⟨N₁, hN₁⟩
  rcases (Metric.tendsto_atTop.1 hfirst_lim) (ε / 3) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max K₀ (max N₁ N₂), fun n hn => ?_⟩
  have hnK₀ : K₀ ≤ n := le_of_max_le_left hn
  have hnN₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hnN₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  rw [dist_eq_norm, abel_summation_range (fun k => betaKernel N a k n) f S n]
  have hdecomp :
      (betaKernel N a 0 n • S + betaKernel N a n n • R n +
          ∑ k ∈ Finset.range n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k) -
        L • S =
      (betaKernel N a 0 n - L) • S +
        (∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k) +
        (betaKernel N a n n • R n +
          ∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k) := by
    have hsplit :
        ∑ k ∈ Finset.range n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k =
          (∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k) +
            ∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le K₀) hnK₀).symm
    rw [hsplit, sub_smul]
    abel
  rw [hdecomp]
  have htri1 :
      ‖(betaKernel N a 0 n - L) • S +
          (∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k) +
          (betaKernel N a n n • R n +
            ∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k)‖ ≤
        ‖(betaKernel N a 0 n - L) • S‖ +
          ‖∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ +
          (‖betaKernel N a n n • R n‖ +
            ‖∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖) := by
    calc _ ≤ ‖(betaKernel N a 0 n - L) • S +
                ∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ +
              ‖betaKernel N a n n • R n +
                ∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ :=
          norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) (norm_add_le _ _)
  have hb1 : ‖(betaKernel N a 0 n - L) • S‖ < ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    have h := hN₂ n hnN₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at h
    exact h
  have hb2 :
      ‖∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ < ε / 3 := by
    calc ‖∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖
        ≤ ∑ k ∈ Finset.range K₀, ‖(betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K₀, (betaKernel N a k n - betaKernel N a (k + 1) n) * M := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k + 1 ≤ n := le_trans (Finset.mem_range.1 hk) hnK₀
          have hdiff : 0 ≤ betaKernel N a k n - betaKernel N a (k + 1) n :=
            sub_nonneg.2 (betaKernel_antitone_k ha hN hkn)
          rw [norm_smul, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (hR_le_M k hk) hdiff
      _ = (betaKernel N a 0 n - betaKernel N a K₀ n) * M := by
          rw [← Finset.sum_mul, sum_range_sub_succ (fun k => betaKernel N a k n) K₀]
      _ < ε / 3 := by
          have h := hN₁ n hnN₁
          have hdiff0 : 0 ≤ betaKernel N a 0 n - betaKernel N a K₀ n :=
            sub_nonneg.2 (betaKernel_le_zero ha hN hnK₀)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hdiff0 hMpos.le)] at h
          exact h
  have hb3 :
      ‖betaKernel N a n n • R n‖ +
        ‖∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ ≤
        ε / 6 := by
    have hRn : ‖R n‖ ≤ ε / (6 * L) := by
      have h := hK₀ n hnK₀
      rw [dist_zero_right] at h
      exact h.le
    have hUn : ‖betaKernel N a n n • R n‖ ≤ betaKernel N a n n * (ε / (6 * L)) := by
      rw [norm_smul, Real.norm_of_nonneg (betaKernel_nonneg N a n n)]
      exact mul_le_mul_of_nonneg_left hRn (betaKernel_nonneg N a n n)
    have htail :
        ‖∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ ≤
          (betaKernel N a K₀ n - betaKernel N a n n) * (ε / (6 * L)) := by
      calc _ ≤ ∑ k ∈ Finset.Ico K₀ n, ‖(betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico K₀ n,
              (betaKernel N a k n - betaKernel N a (k + 1) n) * (ε / (6 * L)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : K₀ ≤ k := (Finset.mem_Ico.1 hk).1
            have hk2 : k + 1 ≤ n := (Finset.mem_Ico.1 hk).2
            have hdiff : 0 ≤ betaKernel N a k n - betaKernel N a (k + 1) n :=
              sub_nonneg.2 (betaKernel_antitone_k ha hN hk2)
            have hRk : ‖R k‖ ≤ ε / (6 * L) := by
              have h := hK₀ k hk1
              rw [dist_zero_right] at h
              exact h.le
            rw [norm_smul, Real.norm_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left hRk hdiff
        _ = (betaKernel N a K₀ n - betaKernel N a n n) * (ε / (6 * L)) := by
            rw [← Finset.sum_mul, sum_Ico_sub_succ (fun k => betaKernel N a k n) hnK₀]
    calc ‖betaKernel N a n n • R n‖ +
          ‖∑ k ∈ Finset.Ico K₀ n, (betaKernel N a k n - betaKernel N a (k + 1) n) • R k‖
        ≤ betaKernel N a n n * (ε / (6 * L)) +
            (betaKernel N a K₀ n - betaKernel N a n n) * (ε / (6 * L)) :=
          add_le_add hUn htail
      _ = betaKernel N a K₀ n * (ε / (6 * L)) := by ring
      _ ≤ L * (ε / (6 * L)) :=
          mul_le_mul_of_nonneg_right (betaKernel_le_limit ha hN hnK₀) (by positivity)
      _ = ε / 6 := by field_simp [hLpos.ne']
  linarith

/-- Abel summation limit transfer for conditionally convergent complex series: if
$\sum_{k=0}^K f(k) \to S$, then $\sum_{k=0}^n U_{k,n} f(k) \to \frac{N}{B(a/N,a/N)} S$. -/
theorem tendsto_sum_betaKernel_mul_of_tendsto_sum {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (f : ℕ → ℂ) (S : ℂ)
    (hS : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), f k) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (betaKernel N a k n : ℂ) * f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℂ) * S)) := by
  have h := tendsto_sum_betaKernel_smul_of_tendsto_sum ha hN f S hS
  simpa only [Complex.real_smul, Complex.ofReal_div] using h

/-- Abel summation limit transfer for conditionally convergent real series: if
$\sum_{k=0}^K f(k) \to S$, then $\sum_{k=0}^n U_{k,n} f(k) \to \frac{N}{B(a/N,a/N)} S$. -/
theorem tendsto_sum_betaKernel_mul_real_of_tendsto_sum {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (f : ℕ → ℝ) (S : ℝ)
    (hS : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), f k) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), betaKernel N a k n * f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) * S)) := by
  simpa only [smul_eq_mul] using tendsto_sum_betaKernel_smul_of_tendsto_sum ha hN f S hS

/-- Dominated limit interchange for summable complex series `f : ℕ → ℂ`. -/
theorem tendsto_sum_betaKernel_mul_of_summable {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (f : ℕ → ℂ) (hf : Summable f) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (betaKernel N a k n : ℂ) * f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℂ) *
        ∑' k : ℕ, f k)) :=
  tendsto_sum_betaKernel_mul_of_tendsto_sum ha hN f (∑' k : ℕ, f k)
    (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- Dominated limit interchange for absolutely summable complex series `f : ℕ → ℂ`. -/
theorem tendsto_sum_betaKernel_mul_of_summable_norm {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (f : ℕ → ℂ) (hf : Summable (fun k => ‖f k‖)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (betaKernel N a k n : ℂ) * f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℂ) *
        ∑' k : ℕ, f k)) :=
  tendsto_sum_betaKernel_mul_of_summable ha hN f hf.of_norm

/-- Dominated limit interchange for summable real series `f : ℕ → ℝ`. -/
theorem tendsto_sum_betaKernel_mul_real_of_summable {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), betaKernel N a k n * f k) atTop
      (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) * ∑' k : ℕ, f k)) :=
  tendsto_sum_betaKernel_mul_real_of_tendsto_sum ha hN f (∑' k : ℕ, f k)
    (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- **Lemma 3.2** (`main.tex:482-490`):
If $|M_k| < \frac{C \log^q(Nk + N + a)}{k^p + \varepsilon}$ for all $k \in \mathbb{N}$ with
$\varepsilon > 0$, $p > 1$, $C > 0$, and $1 \le a \le N$, then
$$\lim_{n \to \infty} \sum_{k=0}^n |M_k| U_{k,n}
  = \sum_{k=0}^{\infty} |M_k| \frac{N}{B(a/N, a/N)}.$$ -/
theorem lemma_3_2 {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    {ε p q C : ℝ} (hε : 0 < ε) (hp : 1 < p) (hC : 0 < C)
    (M : ℕ → ℝ)
    (hM : ∀ k : ℕ, |M k| < C * (Real.log (N * k + N + a : ℝ)) ^ q / ((k : ℝ) ^ p + ε)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), |M k| * betaKernel N a k n) atTop
      (𝓝 (∑' k : ℕ, |M k| *
        ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)))) := by
  have hsum_maj := summable_log_rpow_div_rpow_add ha hN q hε hp hC
  have hsum_M : Summable (fun k : ℕ => |M k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg (M k)) (fun k => le_of_lt (hM k)) hsum_maj
  have hlim := tendsto_sum_betaKernel_mul_real_of_summable ha hN (fun k => |M k|) hsum_M
  have hsum_eq :
      ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) * (∑' k : ℕ, |M k|) =
        ∑' k : ℕ, |M k| * ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) := by
    rw [mul_comm, ← tsum_mul_right]
  rw [hsum_eq] at hlim
  refine hlim.congr fun n => ?_
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

end Papers.arxiv_2305_14031
