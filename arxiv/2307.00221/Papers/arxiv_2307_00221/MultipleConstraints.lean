module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.BitPairInterleave
public import Papers.arxiv_2307_00221.DomRLLRecurrence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Code Constructions with Multiple Biochemical Constraints

This module formalizes the interleaved multiple-constraint DNA code $\mathcal{C}_{\ell,
\varepsilon}$ from Section IV-A (`\label{subsecA}`, lines 235–334) of
`main.tex` using standard Lean axioms (building on the Lemma 5 and
Example 1 enumeration of $f(\ell, n)$ in `Papers.arxiv_2307_00221.DomRLLRecurrence`):

1. **Interleaving $0$-$3$-dominant $\ell$-RLL sequences with $\varepsilon$-balanced sequences**
   (Lemma 4):
   `isTCDominant_interleaveToDNA_of_isZeroDominant` and
   `interleaveToDNA_isSSA_three_isRunLengthLimited_isGCGloballyBalanced`.
2. **Chebyshev second-moment bound and $\varepsilon$-balance encoder $\mathrm{ENC}_\varepsilon$**:
   `binBalancedSet`, `sum_sq_two_mul_binWeight_sub`, `two_pow_pred_le_card_binBalancedSet`,
   `balanceEncoder`, `balanceEncoder_injective`, and `isBinGloballyBalanced_balanceEncoder`.
3. **Theorem 1, $n = 1$ edge case, and sharp repair $9 \le n$**:
   `codeC`, `codeC_nonempty`, `isTCDominant_of_mem_codeC`, `isSSACode_codeC`,
   `isRunLengthLimitedCode_codeC`, `isGCGloballyBalancedCode_codeC`, `card_codeC`,
   `codeRate_codeC`, `binBalancedSet_one_empty`, `not_isGCGloballyBalanced_length_one`,
   `theorem1_false_at_one`, `codeC_one_not_isGCGloballyBalancedCode`, `theorem1_counterexample`,
   `nine_le_of_log_lt`, and `theorem1_codeC`.
4. **Remark 2 asymptotic rate ($\ell \ge 3$ and $\ell = 4$)**:
   `eventually_inv_sq_mul_log_lt`, `one_le_card_zeroDomRLLLeadingSet_zero`,
   `card_zeroDomRLLLeadingSet_zero_bounds`, `card_zeroDomRLLSet_bounds`,
   `tendsto_logb_card_zeroDomRLLSet`, `tendsto_codeRate_codeC`, `tendsto_codeRate_codeC_four`,
   and `remark2_codeRate_limit_four_bounds`.

## Main declarations

* `Papers.arxiv_2307_00221.interleaveToDNA_isSSA_three_isRunLengthLimited_isGCGloballyBalanced`
* `Papers.arxiv_2307_00221.binBalancedSet`,
  `Papers.arxiv_2307_00221.sum_sq_two_mul_binWeight_sub`,
  `Papers.arxiv_2307_00221.two_pow_pred_le_card_binBalancedSet`
* `Papers.arxiv_2307_00221.balanceEncoder`,
  `Papers.arxiv_2307_00221.balanceEncoder_injective`,
  `Papers.arxiv_2307_00221.isBinGloballyBalanced_balanceEncoder`
* `Papers.arxiv_2307_00221.codeC`, `Papers.arxiv_2307_00221.codeC_nonempty`,
  `Papers.arxiv_2307_00221.card_codeC`, `Papers.arxiv_2307_00221.codeRate_codeC`,
  `Papers.arxiv_2307_00221.theorem1_codeC`
* `Papers.arxiv_2307_00221.binBalancedSet_one_empty`,
  `Papers.arxiv_2307_00221.not_isGCGloballyBalanced_length_one`,
  `Papers.arxiv_2307_00221.theorem1_false_at_one`,
  `Papers.arxiv_2307_00221.codeC_one_not_isGCGloballyBalancedCode`,
  `Papers.arxiv_2307_00221.theorem1_counterexample`,
  `Papers.arxiv_2307_00221.nine_le_of_log_lt`
* `Papers.arxiv_2307_00221.eventually_inv_sq_mul_log_lt`,
  `Papers.arxiv_2307_00221.one_le_card_zeroDomRLLLeadingSet_zero`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_zero_bounds`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_bounds`,
  `Papers.arxiv_2307_00221.tendsto_logb_card_zeroDomRLLSet`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_codeC`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_codeC_four`,
  `Papers.arxiv_2307_00221.remark2_codeRate_limit_four_bounds`

## Source correspondence

* Section IV-A (`\label{subsecA}`, lines 238–242, 265, and 314–334): Lemma 4,
  $\mathrm{ENC}_\varepsilon$, Theorem 1, and Remark 2 (general asymptotic rate
  for all $\ell \ge 3$ and numerical specialization at $\ell = 4$). (Lemma 5 `\label{lem-f}`,
  Example 1 Tables II–III `\label{t1}`, and $\ell = 4$ growth-rate bounds are in
  `Papers.arxiv_2307_00221.DomRLLRecurrence`.)

## Formalization Notes

* `main.tex:319`: Theorem 1 states only that $n, \ell$ are positive integers
  with $n > (1/\varepsilon^2)\log_e n$, $\ell \ge 3$, and $0 < \varepsilon < 0.5$. At $n = 1$,
  $(1/\varepsilon^2)\log_e 1 = 0 < 1$ holds vacuously, yet `binBalancedSet ε 1 = ∅`, no
  length-$1$ DNA sequence is GC-$\varepsilon$-globally balanced, and `codeC ℓ ε 1` fails to be
  GC-$\varepsilon$-globally balanced (`binBalancedSet_one_empty`,
  `not_isGCGloballyBalanced_length_one`, `theorem1_false_at_one`,
  `codeC_one_not_isGCGloballyBalancedCode`, `theorem1_counterexample`). Adding $n \ge 2$
  repairs the hypothesis and forces $n \ge 9$ (`nine_le_of_log_lt`, `theorem1_codeC`).
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Subsection IV-A: Interleaving Constraints (Lemma 4) -/

/-- If $\bm{c} \in \mathbb{Z}_2^n$ is $0$-$m$-dominant, then
$\tau^{-1}(\bm{c} \parallel \bm{d})$ is TC-$m$-dominant for any $\bm{d} \in \mathbb{Z}_2^n$. -/
theorem isTCDominant_interleaveToDNA_of_isZeroDominant {n m : ℕ} {c d : Fin n → ZMod 2}
    (hc : IsZeroDominant m c) : IsTCDominant m (interleaveToDNA c d) :=
  (isTCDominant_interleaveToDNA_iff m c d).mpr hc

/-- If $\bm{c} \in \mathbb{Z}_2^n$ is $0$-$3$-dominant and $\ell$-run-length limited and
$\bm{d} \in \mathbb{Z}_2^n$ is $\varepsilon$-globally balanced, then the interleaved DNA sequence
$\tau^{-1}(\bm{c} \parallel \bm{d})$ is $3$-SSA, $\ell$-run-length limited, and
GC-$\varepsilon$-globally balanced. -/
theorem interleaveToDNA_isSSA_three_isRunLengthLimited_isGCGloballyBalanced {n ℓ : ℕ} {ε : ℝ}
    {c d : Fin n → ZMod 2} (hc_dom : IsZeroDominant 3 c) (hc_rll : IsRunLengthLimited ℓ c)
    (hd_bal : IsBinGloballyBalanced ε d) :
    IsSSA 3 (interleaveToDNA c d) ∧
      IsRunLengthLimited ℓ (interleaveToDNA c d) ∧
      IsGCGloballyBalanced ε (interleaveToDNA c d) :=
  ⟨((isTCDominant_interleaveToDNA_iff 3 c d).mpr hc_dom).isSSA,
    hc_rll.interleaveToDNA_left d,
    (isGCGloballyBalanced_interleaveToDNA_iff ε c d).mpr hd_bal⟩

/-! ### Chebyshev Bound, $\mathrm{ENC}_\varepsilon$, and Theorem 1 -/

/-- The finite set of all $\varepsilon$-globally balanced binary sequences of length $n$. -/
noncomputable def binBalancedSet (ε : ℝ) (n : ℕ) : Finset (Fin n → ZMod 2) :=
  @Finset.filter (Fin n → ZMod 2) (fun y ↦ IsBinGloballyBalanced ε y)
    (Classical.decPred _) Finset.univ

theorem binBalancedSet_def (ε : ℝ) (n : ℕ) :
    binBalancedSet ε n =
      @Finset.filter (Fin n → ZMod 2) (fun y ↦ IsBinGloballyBalanced ε y)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_binBalancedSet {ε : ℝ} {n : ℕ} {y : Fin n → ZMod 2} :
    y ∈ binBalancedSet ε n ↔ IsBinGloballyBalanced ε y := by
  classical simp [binBalancedSet_def]

private def bitSpin (b : ZMod 2) : ℝ := if b = 1 then 1 else -1

private lemma two_mul_binWeight_sub_eq_sum_bitSpin {n : ℕ} (y : Fin n → ZMod 2) :
    2 * (binWeight y : ℝ) - (n : ℝ) = ∑ i : Fin n, bitSpin (y i) := by
  rw [binWeight_eq_sum, Nat.cast_sum, Finset.mul_sum]
  have hn_eq : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
  rw [hn_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [bitSpin]; split_ifs <;> norm_num

private lemma sum_zmod_two_bitSpin_add_sq (s : ℝ) :
    (∑ b : ZMod 2, (bitSpin b + s) ^ 2) = 2 * s ^ 2 + 2 := by
  change (∑ b : Fin 2, (bitSpin b + s) ^ 2) = 2 * s ^ 2 + 2
  rw [Fin.sum_univ_two]
  change (bitSpin 0 + s) ^ 2 + (bitSpin 1 + s) ^ 2 = 2 * s ^ 2 + 2
  dsimp [bitSpin]; ring

/-- Second-moment identity on the boolean hypercube $\mathbb{Z}_2^n$:
$\sum_{\bm{y} \in \mathbb{Z}_2^n} (2\,\mathrm{wt}(\bm{y}) - n)^2 = n\,2^n$. -/
theorem sum_sq_two_mul_binWeight_sub (n : ℕ) :
    (∑ y : Fin n → ZMod 2, (2 * (binWeight y : ℝ) - (n : ℝ)) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  simp_rw [two_mul_binWeight_sub_eq_sum_bitSpin]
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ZMod 2 × (Fin n → ZMod 2) ≃ (Fin (n + 1) → ZMod 2) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun y ↦ (y 0, Fin.tail y)
        left_inv := fun ⟨b, y⟩ ↦ by dsimp; rw [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun y ↦ Fin.cons_self_tail y }
    rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ y : Fin n → ZMod 2,
        (∑ b : ZMod 2,
          (∑ i : Fin (n + 1), bitSpin ((Fin.cons b y : Fin (n + 1) → ZMod 2) i)) ^ 2) =
          2 * (∑ i : Fin n, bitSpin (y i)) ^ 2 + 2 := fun y ↦ by
      simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sum_zmod_two_bitSpin_add_sq (∑ i : Fin n, bitSpin (y i))
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    have hcard : (∑ _y : Fin n → ZMod 2, (2 : ℝ)) = 2 * (2 : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hcard, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Chebyshev lower bound on the number of $\varepsilon$-globally balanced binary sequences:
when $0 < \varepsilon$, $2 \le n$, and $(1 / \varepsilon^2) \log_e n < n$, at least half of all
binary words of length $n$ are $\varepsilon$-globally balanced
($2^{n - 1} \le |\mathrm{binBalancedSet}(\varepsilon, n)|$). -/
theorem two_pow_pred_le_card_binBalancedSet {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    2 ^ (n - 1) ≤ (binBalancedSet ε n).card := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (0.5 : ℝ) < Real.log (n : ℝ) := by
    have h1 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn_two)
    linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h_two_n_eps : 1 < 2 * (n : ℝ) * ε ^ 2 := by
    have h1 : Real.log (n : ℝ) = (ε ^ 2) * ((1 / ε ^ 2) * Real.log (n : ℝ)) := by
      rw [← mul_assoc, mul_one_div_cancel hε2_pos.ne', one_mul]
    have h2 : Real.log (n : ℝ) < ε ^ 2 * (n : ℝ) := by
      rw [h1]; exact mul_lt_mul_of_pos_left hn_log hε2_pos
    linarith
  let goodSet : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun y ↦ IsBinGloballyBalanced ε y)
  let badSet : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun y ↦ ¬ IsBinGloballyBalanced ε y)
  have hgood : goodSet = binBalancedSet ε n := by
    ext y
    simp [goodSet, mem_binBalancedSet]
  have hpart : (binBalancedSet ε n).card + badSet.card = 2 ^ n := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → ZMod 2))) (fun y ↦ IsBinGloballyBalanced ε y)
    rw [← hgood]
    simpa [goodSet, badSet, Fintype.card_fun, ZMod.card, Fintype.card_fin] using h1
  have hbad_term : ∀ y ∈ badSet,
      2 * (n : ℝ) ≤ (2 * (binWeight y : ℝ) - (n : ℝ)) ^ 2 := fun y hy ↦ by
    have hnot : ¬ IsBinGloballyBalanced ε y := (Finset.mem_filter.mp hy).2
    rw [isBinGloballyBalanced_def, not_le] at hnot
    have hrew : 2 * (binWeight y : ℝ) - (n : ℝ) =
        ((binWeight y : ℝ) / (n : ℝ) - 0.5) * (2 * (n : ℝ)) := by
      calc 2 * (binWeight y : ℝ) - (n : ℝ)
        _ = ((binWeight y : ℝ) / (n : ℝ)) * (n : ℝ) * 2 - (n : ℝ) := by
            rw [div_mul_cancel₀ _ hn_pos.ne']; ring
        _ = ((binWeight y : ℝ) / (n : ℝ) - 0.5) * (2 * (n : ℝ)) := by ring
    have habs : 2 * (n : ℝ) * ε < |2 * (binWeight y : ℝ) - (n : ℝ)| := by
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]; nlinarith
    have hsq : (2 * (n : ℝ) * ε) ^ 2 < (2 * (binWeight y : ℝ) - (n : ℝ)) ^ 2 := by
      rw [← sq_abs (2 * (binWeight y : ℝ) - (n : ℝ))]
      exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (by positivity)]; exact habs)
    nlinarith
  have hbad_sum : (badSet.card : ℝ) * (2 * (n : ℝ)) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    calc (badSet.card : ℝ) * (2 * (n : ℝ))
      _ = ∑ _y ∈ badSet, (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ badSet, (2 * (binWeight y : ℝ) - (n : ℝ)) ^ 2 := Finset.sum_le_sum hbad_term
      _ ≤ ∑ y : Fin n → ZMod 2, (2 * (binWeight y : ℝ) - (n : ℝ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (n : ℝ) * (2 : ℝ) ^ n := sum_sq_two_mul_binWeight_sub n
  have hpow_split : (n : ℝ) * (2 : ℝ) ^ n = ((2 ^ (n - 1) : ℕ) : ℝ) * (2 * (n : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    rw [h1]; ring
  rw [hpow_split] at hbad_sum
  have hbad_le : badSet.card ≤ 2 ^ (n - 1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right hbad_sum (by positivity : (0 : ℝ) < 2 * (n : ℝ)))
  have hpow_nat : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    omega
  omega

private lemma card_fin_pred_zmod_two_le_of_le {ε : ℝ} {n : ℕ}
    (h : 2 ^ (n - 1) ≤ (binBalancedSet ε n).card) :
    Fintype.card (Fin (n - 1) → ZMod 2) ≤ Fintype.card (binBalancedSet ε n) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe]; exact h

/-- The $\varepsilon$-balance encoder $\mathrm{ENC}_\varepsilon : \mathbb{Z}_2^{n-1} \to
\mathbb{Z}_2^n$ mapping $(n - 1)$-bit binary words injectively into $\varepsilon$-globally
balanced length-$n$ words when $2^{n-1} \le |\mathrm{binBalancedSet}(\varepsilon, n)|$. -/
noncomputable def balanceEncoder (ε : ℝ) (n : ℕ) :
    (Fin (n - 1) → ZMod 2) → (Fin n → ZMod 2) := by
  classical
  exact if h : 2 ^ (n - 1) ≤ (binBalancedSet ε n).card then
    fun x ↦ (Classical.choice
      (Function.Embedding.nonempty_of_card_le (card_fin_pred_zmod_two_le_of_le h)) x).1
  else
    fun _ ↦ 0

/-- When $2^{n-1} \le |\mathrm{binBalancedSet}(\varepsilon, n)|$, `balanceEncoder ε n` is
injective. -/
theorem balanceEncoder_injective_of_le_card {ε : ℝ} {n : ℕ}
    (h : 2 ^ (n - 1) ≤ (binBalancedSet ε n).card) :
    Function.Injective (balanceEncoder ε n) := by
  classical
  intro x₁ x₂ heq; simp only [balanceEncoder, h, ↓reduceDIte] at heq
  exact (Classical.choice
    (Function.Embedding.nonempty_of_card_le (card_fin_pred_zmod_two_le_of_le h))).injective
    (Subtype.ext heq)

/-- When $2^{n-1} \le |\mathrm{binBalancedSet}(\varepsilon, n)|$, every output of
`balanceEncoder ε n` is $\varepsilon$-globally balanced. -/
theorem isBinGloballyBalanced_balanceEncoder_of_le_card {ε : ℝ} {n : ℕ}
    (h : 2 ^ (n - 1) ≤ (binBalancedSet ε n).card) (x : Fin (n - 1) → ZMod 2) :
    IsBinGloballyBalanced ε (balanceEncoder ε n x) := by
  classical
  have hmem : balanceEncoder ε n x ∈ binBalancedSet ε n := by
    simp only [balanceEncoder, h, ↓reduceDIte]
    exact ((Classical.choice
      (Function.Embedding.nonempty_of_card_le (card_fin_pred_zmod_two_le_of_le h))) x).2
  exact mem_binBalancedSet.mp hmem

/-- Under the hypotheses of Theorem 1 ($0 < \varepsilon$, $2 \le n$, and
$(1 / \varepsilon^2) \log_e n < n$), `balanceEncoder ε n` is injective. -/
theorem balanceEncoder_injective {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    Function.Injective (balanceEncoder ε n) :=
  balanceEncoder_injective_of_le_card (two_pow_pred_le_card_binBalancedSet hε hn_two hn_log)

/-- Under the hypotheses of Theorem 1 ($0 < \varepsilon$, $2 \le n$, and
$(1 / \varepsilon^2) \log_e n < n$), every output of `balanceEncoder ε n` is
$\varepsilon$-globally balanced. -/
theorem isBinGloballyBalanced_balanceEncoder {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) (x : Fin (n - 1) → ZMod 2) :
    IsBinGloballyBalanced ε (balanceEncoder ε n x) :=
  isBinGloballyBalanced_balanceEncoder_of_le_card
    (two_pow_pred_le_card_binBalancedSet hε hn_two hn_log) x

/-- The multiple-constraint DNA code $\mathcal{C}_{\ell, \varepsilon} =
\{\tau^{-1}(\bm{c} \parallel \mathrm{ENC}_\varepsilon(\bm{x})) : \bm{c} \in f(\ell, n),
\bm{x} \in \mathbb{Z}_2^{n-1}\} \subseteq \Sigma_{\mathrm{DNA}}^n$ of Theorem 1. -/
noncomputable def codeC (ℓ : ℕ) (ε : ℝ) (n : ℕ) : Finset (Fin n → DNABase) :=
  ((zeroDomRLLSet ℓ n) ×ˢ (Finset.univ : Finset (Fin (n - 1) → ZMod 2))).image
    (fun cx ↦ interleaveToDNA cx.1 (balanceEncoder ε n cx.2))

theorem codeC_def (ℓ : ℕ) (ε : ℝ) (n : ℕ) :
    codeC ℓ ε n =
      ((zeroDomRLLSet ℓ n) ×ˢ (Finset.univ : Finset (Fin (n - 1) → ZMod 2))).image
        (fun cx ↦ interleaveToDNA cx.1 (balanceEncoder ε n cx.2)) := by rfl

@[simp, grind =] theorem mem_codeC {ℓ : ℕ} {ε : ℝ} {n : ℕ} {w : Fin n → DNABase} :
    w ∈ codeC ℓ ε n ↔
      ∃ c ∈ zeroDomRLLSet ℓ n, ∃ x : Fin (n - 1) → ZMod 2,
        interleaveToDNA c (balanceEncoder ε n x) = w := by
  simp [codeC_def]

/-- For every $\ell \ge 2$, $\varepsilon \in \mathbb{R}$, and length $n$, the code
$\mathcal{C}_{\ell, \varepsilon}$ is nonempty. -/
theorem codeC_nonempty (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (ε : ℝ) (n : ℕ) :
    (codeC ℓ ε n).Nonempty := by
  obtain ⟨c, hc⟩ := zeroDomRLLSet_nonempty (n := n) hℓ
  exact ⟨interleaveToDNA c (balanceEncoder ε n 0), mem_codeC.mpr ⟨c, hc, 0, rfl⟩⟩

/-- Every codeword in $\mathcal{C}_{\ell, \varepsilon}$ is TC-$3$-dominant. -/
theorem isTCDominant_of_mem_codeC {ℓ : ℕ} {ε : ℝ} {n : ℕ} {w : Fin n → DNABase}
    (hw : w ∈ codeC ℓ ε n) : IsTCDominant 3 w := by
  obtain ⟨c, hc, x, rfl⟩ := mem_codeC.mp hw
  exact isTCDominant_interleaveToDNA_of_isZeroDominant (mem_zeroDomRLLSet.mp hc).1

/-- The code $\mathcal{C}_{\ell, \varepsilon}$ is a $3$-SSA DNA code. -/
theorem isSSACode_codeC (ℓ : ℕ) (ε : ℝ) (n : ℕ) :
    IsSSACode 3 (codeC ℓ ε n : Set (Fin n → DNABase)) := by
  rw [isSSACode_def]
  intro _ hw
  exact (isTCDominant_of_mem_codeC hw).isSSA

/-- The code $\mathcal{C}_{\ell, \varepsilon}$ is an $\ell$-run-length limited DNA code. -/
theorem isRunLengthLimitedCode_codeC (ℓ : ℕ) (ε : ℝ) (n : ℕ) :
    IsRunLengthLimitedCode ℓ (codeC ℓ ε n : Set (Fin n → DNABase)) := by
  rw [isRunLengthLimitedCode_def]
  intro w hw
  obtain ⟨c, hc, x, rfl⟩ := mem_codeC.mp hw
  exact (mem_zeroDomRLLSet.mp hc).2.interleaveToDNA_left _

/-- Under the hypotheses of Theorem 1 ($0 < \varepsilon$, $2 \le n$, and
$(1 / \varepsilon^2) \log_e n < n$), $\mathcal{C}_{\ell, \varepsilon}$ is a
GC-$\varepsilon$-globally balanced DNA code. -/
theorem isGCGloballyBalancedCode_codeC (ℓ : ℕ) {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    IsGCGloballyBalancedCode ε (codeC ℓ ε n : Set (Fin n → DNABase)) := by
  rw [isGCGloballyBalancedCode_def]
  intro w hw
  obtain ⟨c, _, x, rfl⟩ := mem_codeC.mp hw
  exact (isGCGloballyBalanced_interleaveToDNA_iff ε c _).mpr
    (isBinGloballyBalanced_balanceEncoder hε hn_two hn_log x)

/-- Under the hypotheses of Theorem 1, $|\mathcal{C}_{\ell, \varepsilon}| =
2^{n - 1} |f(\ell, n)|$. -/
theorem card_codeC (ℓ : ℕ) {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    (codeC ℓ ε n).card = 2 ^ (n - 1) * (zeroDomRLLSet ℓ n).card := by
  rw [codeC_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      mul_comm]
  · intro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ heq
    obtain ⟨hc, hx⟩ := interleaveToDNA_inj.mp heq
    exact Prod.ext hc (balanceEncoder_injective hε hn_two hn_log hx)

/-- Under the hypotheses of Theorem 1 with $2 \le \ell$, the code rate of
$\mathcal{C}_{\ell, \varepsilon}$ is $\frac{(n - 1) + \log_2 |f(\ell, n)|}{n}$. -/
theorem codeRate_codeC (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn_two : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    codeRate n (codeC ℓ ε n) =
      (((n - 1 : ℕ) : ℝ) + Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ)) / (n : ℝ) := by
  have hf_pos : (0 : ℝ) < ((zeroDomRLLSet ℓ n).card : ℝ) :=
    Nat.cast_pos.mpr (zeroDomRLLSet_nonempty (n := n) hℓ).card_pos
  rw [codeRate_def, card_codeC ℓ hε hn_two hn_log, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_mul (by positivity) hf_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- For $\varepsilon < 0.5$, no length-$1$ binary word is $\varepsilon$-globally balanced, so
`binBalancedSet ε 1 = ∅`. -/
theorem binBalancedSet_one_empty {ε : ℝ} (hε : ε < 0.5) : binBalancedSet ε 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_binBalancedSet, isBinGloballyBalanced_def, binWeight_eq_sum, Fin.sum_univ_one] at hy
  split_ifs at hy <;> norm_num at hy <;> linarith

/-- For $\varepsilon < 0.5$, no DNA sequence of length $1$ is GC-$\varepsilon$-globally balanced.
-/
theorem not_isGCGloballyBalanced_length_one {ε : ℝ} (hε : ε < 0.5) (w : Fin 1 → DNABase) :
    ¬ IsGCGloballyBalanced ε w := by
  intro h
  rw [isGCGloballyBalanced_def, gcWeight_eq_sum, Fin.sum_univ_one] at h
  split_ifs at h <;> norm_num at h <;> linarith

/-- Counterexample to Theorem 1 (`\label{thm1}`, `main.tex:319`) at $n = 1$: for every
$\varepsilon < 0.5$, $(1 / \varepsilon^2) \log_e 1 < 1$ holds vacuously, yet
`binBalancedSet ε 1 = ∅` and no length-$1$ DNA sequence is GC-$\varepsilon$-globally balanced. -/
theorem theorem1_false_at_one {ε : ℝ} (hε : ε < 0.5) :
    (1 / ε ^ 2) * Real.log (1 : ℝ) < (1 : ℝ) ∧ binBalancedSet ε 1 = ∅ ∧
      (∀ w : Fin 1 → DNABase, ¬ IsGCGloballyBalanced ε w) :=
  ⟨by simp,
    binBalancedSet_one_empty hε,
    not_isGCGloballyBalanced_length_one hε⟩

/-- Direct refutation of the unguarded length-$1$ case for $\mathcal{C}_{\ell, \varepsilon}$:
for every $\ell \ge 2$ and $\varepsilon < 0.5$, the nonempty code $\mathcal{C}_{\ell,
\varepsilon}$ of length $1$ fails to be GC-$\varepsilon$-globally balanced. -/
theorem codeC_one_not_isGCGloballyBalancedCode {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {ε : ℝ} (hε : ε < 0.5) :
    ¬ IsGCGloballyBalancedCode ε (codeC ℓ ε 1 : Set (Fin 1 → DNABase)) := by
  rw [isGCGloballyBalancedCode_def]
  intro hbal
  obtain ⟨w, hw⟩ := codeC_nonempty ℓ hℓ ε 1
  exact not_isGCGloballyBalanced_length_one hε w (hbal w hw)

/-- Explicit existential counterexample to Theorem 1 (`\label{thm1}`, `main.tex:319`) witnessing
all standing hypotheses simultaneously ($\varepsilon = 1/4$, $n = 1$, $\ell = 3$):
$0 < \varepsilon < 0.5$, $0 < n$, $3 \le \ell$, and $(1 / \varepsilon^2) \log_e n < n$, yet
`binBalancedSet ε n = ∅` and `codeC ℓ ε n` fails to be GC-$\varepsilon$-globally balanced. -/
theorem theorem1_counterexample :
    ∃ (ε : ℝ) (n ℓ : ℕ),
      0 < ε ∧ ε < 0.5 ∧ 0 < n ∧ 3 ≤ ℓ ∧
        (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ) ∧
        binBalancedSet ε n = ∅ ∧
        ¬ IsGCGloballyBalancedCode ε (codeC ℓ ε n : Set (Fin n → DNABase)) :=
  ⟨1 / 4, 1, 3, by norm_num, by norm_num, by omega, by omega, by simp,
    binBalancedSet_one_empty (by norm_num),
    codeC_one_not_isGCGloballyBalancedCode (by omega) (by norm_num)⟩

/-- Under $0 < \varepsilon < 0.5$ and $2 \le n$, the hypothesis
$(1 / \varepsilon^2) \log_e n < n$ forces $9 \le n$. -/
theorem nine_le_of_log_lt {ε : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) : 9 ≤ n := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_lt : ε ^ 2 < 1 / 4 := by nlinarith
  have hfour : (4 : ℝ) < 1 / ε ^ 2 := by
    rw [lt_div_iff₀ hε2_pos]
    linarith
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have h4log : (4 : ℝ) * Real.log (n : ℝ) < (n : ℝ) :=
    (mul_lt_mul_of_pos_right hfour hlog_pos).trans hn_log
  have hexp_lt : ((n : ℝ) ^ 4) < Real.exp (n : ℝ) := by
    have hlhs : Real.exp ((4 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    rw [← hlhs]
    exact Real.exp_lt_exp.mpr h4log
  have hexp_ub : Real.exp (n : ℝ) < (2.7183 : ℝ) ^ n := by
    have hrhs : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    have hexp1 : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [hrhs]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
  have hpow : (n : ℝ) ^ 4 < (2.7183 : ℝ) ^ n := hexp_lt.trans hexp_ub
  by_contra hn9
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpow

/-- Unified Theorem 1 (`\label{thm1}`, `main.tex:318–333`): for $\ell \ge 3$, $0 < \varepsilon$,
$2 \le n$, and $(1 / \varepsilon^2) \log_e n < n$, the code $\mathcal{C}_{\ell, \varepsilon}$ is
$3$-SSA, $\ell$-run-length limited, and GC-$\varepsilon$-globally balanced, with cardinality
$2^{n - 1} |f(\ell, n)|$ and rate $\frac{(n - 1) + \log_2 |f(\ell, n)|}{n}$. -/
theorem theorem1_codeC (ℓ : ℕ) (hℓ : 3 ≤ ℓ) {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    IsSSACode 3 (codeC ℓ ε n : Set (Fin n → DNABase)) ∧
      IsRunLengthLimitedCode ℓ (codeC ℓ ε n : Set (Fin n → DNABase)) ∧
      IsGCGloballyBalancedCode ε (codeC ℓ ε n : Set (Fin n → DNABase)) ∧
      (codeC ℓ ε n).card = 2 ^ (n - 1) * (zeroDomRLLSet ℓ n).card ∧
      codeRate n (codeC ℓ ε n) =
        (((n - 1 : ℕ) : ℝ) + Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ)) / (n : ℝ) :=
  ⟨isSSACode_codeC ℓ ε n,
    isRunLengthLimitedCode_codeC ℓ ε n,
    isGCGloballyBalancedCode_codeC ℓ hε hn2 hn_log,
    card_codeC ℓ hε hn2 hn_log,
    codeRate_codeC ℓ (by omega) hε hn2 hn_log⟩

/-! ### Remark 2: Asymptotic Code Rate ($\ell \ge 3$ and $\ell = 4$) -/

/-- For every $\varepsilon > 0$, $(1 / \varepsilon^2) \log_e n < n$ holds for all sufficiently
large $n$. -/
theorem eventually_inv_sq_mul_log_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ) := by
  let C : ℝ := 2 / ε ^ 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hC2_lt : C ^ 2 < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC_lt_sqrt : C < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq hC_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg C) hC2_lt
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
    rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_sqrt : Real.log (Real.sqrt (n : ℝ)) < Real.sqrt (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans_lt (by linarith)
  calc (1 / ε ^ 2) * Real.log (n : ℝ)
    _ = C * Real.log (Real.sqrt (n : ℝ)) := by
        rw [hlog_eq]; simp only [C]; ring
    _ < C * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_left hlog_sqrt hC_pos
    _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hC_lt_sqrt hsqrt_pos
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

/-- For every $\ell \ge 2$ and $n \ge 1$, the leading-zero-free subset $f_0(\ell, n)$ has
cardinality at least $1$, witnessed by the period-$3$ sequence $1, 0, 0, 1, 0, 0, \dots$. -/
theorem one_le_card_zeroDomRLLLeadingSet_zero {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    1 ≤ (zeroDomRLLLeadingSet ℓ n 0).card := by
  cases n with
  | zero => omega
  | succ m =>
    let w : Fin (m + 1) → ZMod 2 := fun i ↦ if i.val % 3 = 0 then 1 else 0
    refine Finset.card_pos.mpr ⟨w, mem_zeroDomRLLLeadingSet.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [isZeroDominant_iff_mul]
      intro p hp
      rw [zeroWeight_eq_sum, Fin.sum_univ_three]
      have h0 : (0 : Fin 3).val = 0 := rfl
      have h1 : (1 : Fin 3).val = 1 := rfl
      have h2 : (2 : Fin 3).val = 2 := rfl
      simp only [subword_apply, h0, h1, h2, add_zero, w]
      have hm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hm with hp0 | hp1 | hp2
      · simp [hp0, show (p + 1) % 3 ≠ 0 by omega, show (p + 2) % 3 ≠ 0 by omega]
      · simp [show p % 3 ≠ 0 by omega, show (p + 1) % 3 ≠ 0 by omega,
          show (p + 2) % 3 = 0 by omega]
      · simp [show p % 3 ≠ 0 by omega, show (p + 1) % 3 = 0 by omega,
          show (p + 2) % 3 ≠ 0 by omega]
    · rw [isRunLengthLimited_def]
      intro i k hi hconst
      by_contra hk
      have hk3 : 3 ≤ k := by omega
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with hi0 | hi1 | hi2
      · have h := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
        simp [w, hi0, show (i + 1) % 3 ≠ 0 by omega] at h
      · have h := hconst ⟨0, by omega⟩ ⟨2, by omega⟩
        simp [w, show i % 3 ≠ 0 by omega, show (i + 2) % 3 = 0 by omega] at h
      · have h := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
        simp [w, show i % 3 ≠ 0 by omega, show (i + 1) % 3 = 0 by omega] at h
    · rw [leadingZeroRun_def, List.ofFn_succ, List.leadingRun_cons]
      have hw0 : w 0 ≠ 0 := by simp [w]
      simp [hw0]

private lemma sum_rllDomGrowthBase_rec_pow {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : ℓ + 1 ≤ n) :
    ∑ i ∈ Finset.range (ℓ - 1), (rllDomGrowthBase ℓ) ^ (n - 3 - i) =
      (rllDomGrowthBase ℓ) ^ n := by
  let ρ : ℝ := rllDomGrowthBase ℓ
  have hchar : ∑ j ∈ Finset.range (ℓ - 1), ρ ^ j = ρ ^ (ℓ + 1) := by
    have hroot := (rllDomGrowthBase_spec hℓ).2.2
    rw [rllDomCharFunction_def] at hroot
    linarith
  calc ∑ i ∈ Finset.range (ℓ - 1), ρ ^ (n - 3 - i)
    _ = ∑ j ∈ Finset.range (ℓ - 1), ρ ^ (n - 3 - (ℓ - 1 - 1 - j)) :=
        (Finset.sum_range_reflect (fun i ↦ ρ ^ (n - 3 - i)) (ℓ - 1)).symm
    _ = ∑ j ∈ Finset.range (ℓ - 1), ρ ^ (n - (ℓ + 1)) * ρ ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [show n - 3 - (ℓ - 1 - 1 - j) = (n - (ℓ + 1)) + j by omega, pow_add]
    _ = ρ ^ (n - (ℓ + 1)) * ∑ j ∈ Finset.range (ℓ - 1), ρ ^ j := (Finset.mul_sum _ _ _).symm
    _ = ρ ^ (n - (ℓ + 1)) * ρ ^ (ℓ + 1) := by rw [hchar]
    _ = ρ ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]

/-- Exponential envelope for $|f_0(\ell, n)|$ for every $\ell \ge 3$: there exist constants
$m, M > 0$ such that $m \rho_\ell^n \le |f_0(\ell, n)| \le M \rho_\ell^n$ for all $n \ge 3$. -/
theorem card_zeroDomRLLLeadingSet_zero_bounds {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {n : ℕ}, 3 ≤ n →
      m * (rllDomGrowthBase ℓ) ^ n ≤ ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) ∧
        ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) ≤ M * (rllDomGrowthBase ℓ) ^ n := by
  obtain ⟨hρ1, hρ2, _⟩ := rllDomGrowthBase_spec hℓ
  let ρ : ℝ := rllDomGrowthBase ℓ
  let m : ℝ := (2 : ℝ)⁻¹ ^ (ℓ + 3)
  let M : ℝ := (2 : ℝ) ^ (ℓ + 3)
  have hm : 0 < m := by positivity
  have hM : 0 < M := by positivity
  refine ⟨m, M, hm, hM, ?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hbase : n ≤ ℓ + 3
    · have hρ_le_pow : ρ ^ n ≤ (2 : ℝ) ^ (ℓ + 3) :=
        (pow_le_pow_left₀ (by linarith) hρ2.le n).trans
          (pow_le_pow_right₀ (by norm_num) hbase)
      have hm_le_one : m * ρ ^ n ≤ 1 := by
        calc m * ρ ^ n
          _ ≤ (2 : ℝ)⁻¹ ^ (ℓ + 3) * (2 : ℝ) ^ (ℓ + 3) :=
              mul_le_mul_of_nonneg_left hρ_le_pow (by positivity)
          _ = ((2 : ℝ)⁻¹ * 2) ^ (ℓ + 3) := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      have hone_le_card : (1 : ℝ) ≤ ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) := by
        exact_mod_cast one_le_card_zeroDomRLLLeadingSet_zero (by omega) (by omega)
      have hcard_le_pow : ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) ≤ (2 : ℝ) ^ (ℓ + 3) := by
        have hnat : (zeroDomRLLLeadingSet ℓ n 0).card ≤ 2 ^ n := by
          calc (zeroDomRLLLeadingSet ℓ n 0).card
            _ ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_le_univ _
            _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        have hreal : ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast hnat
        exact hreal.trans (pow_le_pow_right₀ (by norm_num) hbase)
      have hM_le : M ≤ M * ρ ^ n := le_mul_of_one_le_right hM.le (one_le_pow₀ hρ1.le)
      exact ⟨hm_le_one.trans hone_le_card, hcard_le_pow.trans hM_le⟩
    · have hge : ℓ + 4 ≤ n := by omega
      have hrec : ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) =
          ∑ i ∈ Finset.range (ℓ - 1), ((zeroDomRLLLeadingSet ℓ (n - 3 - i) 0).card : ℝ) := by
        rw [card_zeroDomRLLLeadingSet_zero_rec (by omega) hge, Nat.cast_sum]
      have hsum_rec : ∑ i ∈ Finset.range (ℓ - 1), ρ ^ (n - 3 - i) = ρ ^ n :=
        sum_rllDomGrowthBase_rec_pow hℓ (by omega)
      rw [hrec]
      refine ⟨?_, ?_⟩
      · calc m * ρ ^ n
          _ = m * ∑ i ∈ Finset.range (ℓ - 1), ρ ^ (n - 3 - i) := by rw [hsum_rec]
          _ = ∑ i ∈ Finset.range (ℓ - 1), m * ρ ^ (n - 3 - i) := Finset.mul_sum _ _ _
          _ ≤ ∑ i ∈ Finset.range (ℓ - 1), ((zeroDomRLLLeadingSet ℓ (n - 3 - i) 0).card : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              exact (ih (n - 3 - i) (by omega) (by omega)).1
      · calc ∑ i ∈ Finset.range (ℓ - 1), ((zeroDomRLLLeadingSet ℓ (n - 3 - i) 0).card : ℝ)
          _ ≤ ∑ i ∈ Finset.range (ℓ - 1), M * ρ ^ (n - 3 - i) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              exact (ih (n - 3 - i) (by omega) (by omega)).2
          _ = M * ∑ i ∈ Finset.range (ℓ - 1), ρ ^ (n - 3 - i) := (Finset.mul_sum _ _ _).symm
          _ = M * ρ ^ n := by rw [hsum_rec]

/-- Exponential envelope for $|f(\ell, n)|$ for every $\ell \ge 3$: there exist constants
$m, M > 0$ such that $m \rho_\ell^n \le |f(\ell, n)| \le M \rho_\ell^n$ for all $n \ge \ell + 3$.
-/
theorem card_zeroDomRLLSet_bounds {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {n : ℕ}, ℓ + 3 ≤ n →
      m * (rllDomGrowthBase ℓ) ^ n ≤ ((zeroDomRLLSet ℓ n).card : ℝ) ∧
        ((zeroDomRLLSet ℓ n).card : ℝ) ≤ M * (rllDomGrowthBase ℓ) ^ n := by
  obtain ⟨m, M, hm, hM, hlead⟩ := card_zeroDomRLLLeadingSet_zero_bounds hℓ
  have hρ1 : 1 < rllDomGrowthBase ℓ := (rllDomGrowthBase_spec hℓ).1
  refine ⟨m, ((ℓ : ℝ) + 1) * M, hm, by positivity, fun {n} hn ↦ ⟨?_, ?_⟩⟩
  · have hsub : (zeroDomRLLLeadingSet ℓ n 0).card ≤ (zeroDomRLLSet ℓ n).card := by
      rw [zeroDomRLLLeadingSet_def]
      exact Finset.card_filter_le _ _
    have hcast : ((zeroDomRLLLeadingSet ℓ n 0).card : ℝ) ≤ ((zeroDomRLLSet ℓ n).card : ℝ) := by
      exact_mod_cast hsub
    exact (hlead (by omega)).1.trans hcast
  · rw [card_zeroDomRLLSet_eq_sum_zero hn, Nat.cast_sum]
    calc ∑ i ∈ Finset.range (ℓ + 1), ((zeroDomRLLLeadingSet ℓ (n - i) 0).card : ℝ)
      _ ≤ ∑ i ∈ Finset.range (ℓ + 1), M * (rllDomGrowthBase ℓ) ^ n := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hle := (hlead (n := n - i) (by omega)).2
          have hpow : (rllDomGrowthBase ℓ) ^ (n - i) ≤ (rllDomGrowthBase ℓ) ^ n :=
            pow_le_pow_right₀ hρ1.le (Nat.sub_le n i)
          exact hle.trans (mul_le_mul_of_nonneg_left hpow hM.le)
      _ = (((ℓ : ℝ) + 1) * M) * (rllDomGrowthBase ℓ) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

/-- Exact asymptotic binary entropy rate $\lim_{n \to \infty} \frac{\log_2 |f(\ell, n)|}{n} =
\log_2 \rho_\ell$ for every $\ell \ge 3$. -/
theorem tendsto_logb_card_zeroDomRLLSet {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Filter.Tendsto (fun n ↦ Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase ℓ))) := by
  obtain ⟨m, M, hm, hM, hbds⟩ := card_zeroDomRLLSet_bounds hℓ
  have hρ_pos : 0 < rllDomGrowthBase ℓ := by linarith [(rllDomGrowthBase_spec hℓ).1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlo_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 m / (n : ℝ) + Real.logb 2 (rllDomGrowthBase ℓ) ≤
        Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨ℓ + 3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hbd := (hbds hn).1
    have hc_pos : 0 < m * (rllDomGrowthBase ℓ) ^ n := by positivity
    have hlog_le : Real.log (m * (rllDomGrowthBase ℓ) ^ n) ≤
        Real.log ((zeroDomRLLSet ℓ n).card : ℝ) := Real.log_le_log hc_pos hbd
    have hlogb_eq : Real.log (m * (rllDomGrowthBase ℓ) ^ n) / Real.log 2 =
        Real.logb 2 m + (n : ℝ) * Real.logb 2 (rllDomGrowthBase ℓ) := by
      rw [Real.log_mul hm.ne' (pow_ne_zero n hρ_pos.ne'), Real.log_pow, Real.logb, Real.logb,
        add_div, mul_div_assoc]
    have hdiv : (Real.logb 2 m + (n : ℝ) * Real.logb 2 (rllDomGrowthBase ℓ)) / (n : ℝ) ≤
        Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right (hlogb_eq ▸ div_le_div_of_nonneg_right hlog_le hlog2.le)
        hn_pos.le
    simpa [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] using hdiv
  have hhi_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ) ≤
        Real.logb 2 M / (n : ℝ) + Real.logb 2 (rllDomGrowthBase ℓ) := by
    refine Filter.eventually_atTop.mpr ⟨ℓ + 3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hbd := hbds hn
    have hc_pos : 0 < ((zeroDomRLLSet ℓ n).card : ℝ) := by
      have : 0 < m * (rllDomGrowthBase ℓ) ^ n := by positivity
      linarith [hbd.1]
    have hlog_le : Real.log ((zeroDomRLLSet ℓ n).card : ℝ) ≤
        Real.log (M * (rllDomGrowthBase ℓ) ^ n) := Real.log_le_log hc_pos hbd.2
    have hlogb_eq : Real.log (M * (rllDomGrowthBase ℓ) ^ n) / Real.log 2 =
        Real.logb 2 M + (n : ℝ) * Real.logb 2 (rllDomGrowthBase ℓ) := by
      rw [Real.log_mul hM.ne' (pow_ne_zero n hρ_pos.ne'), Real.log_pow, Real.logb, Real.logb,
        add_div, mul_div_assoc]
    have hdiv : Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ) ≤
        (Real.logb 2 M + (n : ℝ) * Real.logb 2 (rllDomGrowthBase ℓ)) / (n : ℝ) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hlog_le hlog2.le).trans_eq
        hlogb_eq) hn_pos.le
    simpa [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] using hdiv
  have hlim_lo : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 m / (n : ℝ) + Real.logb 2 (rllDomGrowthBase ℓ))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase ℓ))) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 m / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := Real.logb 2 m)).div_atTop tendsto_natCast_atTop_atTop
    simpa using ht.add (tendsto_const_nhds (x := Real.logb 2 (rllDomGrowthBase ℓ)))
  have hlim_hi : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 M / (n : ℝ) + Real.logb 2 (rllDomGrowthBase ℓ))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase ℓ))) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 M / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := Real.logb 2 M)).div_atTop tendsto_natCast_atTop_atTop
    simpa using ht.add (tendsto_const_nhds (x := Real.logb 2 (rllDomGrowthBase ℓ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo_ev hhi_ev

/-- Remark 2 asymptotic code rate for every $\ell \ge 3$ and $\varepsilon > 0$: the rate of
$\mathcal{C}_{\ell, \varepsilon}$ converges to $1 + \log_2 \rho_\ell$ as $n \to \infty$. -/
theorem tendsto_codeRate_codeC {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ codeRate n (codeC ℓ ε n)) Filter.atTop
      (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) := by
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      codeRate n (codeC ℓ ε n) =
        ((1 : ℝ) - 1 / (n : ℝ)) +
          Real.logb 2 ((zeroDomRLLSet ℓ n).card : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_inv_sq_mul_log_lt hε, Filter.eventually_ge_atTop 2] with
      n hn_log hn2
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [codeRate_codeC ℓ (by omega) hε hn2 hn_log,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_ne]
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  exact (hlim1.add (tendsto_logb_card_zeroDomRLLSet hℓ)).congr'
    (h_ev.mono fun _ h ↦ h.symm)

/-- Remark 2 (`main.tex:331–333`) for $\ell = 4$: for every $\varepsilon > 0$, the code rate of
$\mathcal{C}_{4, \varepsilon}$ converges to $1 + \log_2 \rho_4$ as $n \to \infty$. -/
theorem tendsto_codeRate_codeC_four {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ codeRate n (codeC 4 ε n)) Filter.atTop
      (nhds (1 + Real.logb 2 (rllDomGrowthBase 4))) := by
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      codeRate n (codeC 4 ε n) =
        ((1 : ℝ) - 1 / (n : ℝ)) +
          Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_inv_sq_mul_log_lt hε, Filter.eventually_ge_atTop 2] with
      n hn_log hn2
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [codeRate_codeC 4 (by norm_num) hε hn2 hn_log,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_ne]
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  exact (hlim1.add tendsto_logb_card_zeroDomRLLSet_four).congr'
    (h_ev.mono fun _ h ↦ h.symm)

/-- Remark 2 (`main.tex:332`) numerical bracket:
$1.4056 < 1 + \log_2 \rho_4 < 1.4058$ (matching $\approx 1.4057$). -/
theorem remark2_codeRate_limit_four_bounds :
    (1.4056 : ℝ) < 1 + Real.logb 2 (rllDomGrowthBase 4) ∧
      1 + Real.logb 2 (rllDomGrowthBase 4) < 1.4058 :=
  one_add_logb_rllDomGrowthBase_four_bounds

/-- Refutation of Example 1's asymptotic prefactor claim $|f(4, n)| \approx 5 \rho_4^n$
(`main.tex:311`, `arXiv:2307.00221v1`): $|f(4, n)| / \rho_4^n$ does not converge to $5$ (in fact
$|f(4, n)| / \rho_4^n < 2$ for all $n \ge 10$). -/
theorem not_tendsto_card_zeroDomRLLSet_four_div_pow_five :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ ((zeroDomRLLSet 4 n).card : ℝ) / (rllDomGrowthBase 4) ^ n)
      Filter.atTop (nhds 5) := by
  intro hlim
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith [rllDomGrowthBase_four_bounds.1]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((zeroDomRLLSet 4 n).card : ℝ) / (rllDomGrowthBase 4) ^ n ≤ 2 := by
    refine Filter.eventually_atTop.mpr ⟨10, fun n hn ↦ ?_⟩
    exact (div_le_iff₀ (pow_pos hρ_pos n)).mpr
      (card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow hn).le
  have hle : (5 : ℝ) ≤ 2 := le_of_tendsto hlim hev
  norm_num at hle

/-- Refutation of Example 1's numerical estimates (`main.tex:310–311`, `arXiv:2307.00221v1`):
$|f(4, 100)| = 3059961912097 < 0.35 \cdot 2^{43}$ (so $|f(4, 100)| < 2^{42}$, rather than
$\approx 2^{43}$), $|f_0(4, n)| \le \frac{3}{4} \rho_4^n$ for all $n \ge 3$ (rather than
$\approx \rho_4^n$), and $|f(4, n)| < 2 \rho_4^n$ for all $n \ge 10$ (so $|f(4, n)| / \rho_4^n$
does not tend to $5$). -/
theorem example1_estimates_refuted :
    ¬ ((2 : ℝ) ^ 42 ≤ ((zeroDomRLLSet 4 100).card : ℝ)) ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ ((zeroDomRLLSet 4 n).card : ℝ) / (rllDomGrowthBase 4) ^ n)
        Filter.atTop (nhds 5) ∧
      ((zeroDomRLLSet 4 100).card : ℝ) < (0.35 : ℝ) * 2 ^ 43 ∧
      (∀ n : ℕ, 3 ≤ n →
        ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ≤ (3 / 4 : ℝ) * (rllDomGrowthBase 4) ^ n) ∧
      (∀ n : ℕ, 10 ≤ n →
        ((zeroDomRLLSet 4 n).card : ℝ) < (2 : ℝ) * (rllDomGrowthBase 4) ^ n) := by
  refine ⟨?_, not_tendsto_card_zeroDomRLLSet_four_div_pow_five,
    card_zeroDomRLLSet_four_100_lt_two_pow_43,
    fun _ hn ↦ card_zeroDomRLLLeadingSet_four_le_three_fourths_pow hn,
    fun _ hn ↦ card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow hn⟩
  have hlt : ((zeroDomRLLSet 4 100).card : ℝ) < (2 : ℝ) ^ 42 := by
    exact_mod_cast card_zeroDomRLLSet_four_100_bounds.2
  linarith

end Papers.arxiv_2307_00221
