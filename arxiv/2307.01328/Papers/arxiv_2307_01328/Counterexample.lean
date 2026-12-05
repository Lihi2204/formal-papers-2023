module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01328.CounterexampleSuprema
public import Papers.arxiv_2307_01328.Defs
public import Papers.arxiv_2307_01328.LazyGraphWalk
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples Refuting Lemma 1 and Theorem 1 (`arXiv:2307.01328v1`)

Combines the $\Omega(\sqrt{n})$ $\psi_1$-Orlicz lower bounds from `CounterexampleSuprema.lean`
with $O(n^{1/4})$ upper bounds on the right-hand complexity-penalty sums of `Lemma 1`
(`\label{lemma_maximal}`, lines 189–205) and `Theorem 1` (`\label{theorem_main}`, lines 95–114)
of Luis Alvarez and Cristine Pinto, *"A maximal inequality for local empirical processes under
weak dependence"* (`arXiv:2307.01328v1`), to obtain explicit counterexamples and literal disproofs
retaining every standing hypothesis under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) only.

## Main declarations

- `Papers.arxiv_2307_01328.lemmaPsiTerm_nonneg`, `Papers.arxiv_2307_01328.thmPsiTerm_nonneg`:
  nonnegativity of `lemmaPsiTerm` and `thmPsiTerm` for `δ ≥ 0`.
- `Papers.arxiv_2307_01328.sum_sInf_lemmaPsiTerm_le`: $O(n^{1/4})$ upper bound on the summed
  $\psi_l(\delta)$ complexity infima at $\delta = 1/n$.
- `Papers.arxiv_2307_01328.counterexample_lemma_maximal`,
  `Papers.arxiv_2307_01328.not_lemma_maximal`,
  `Papers.arxiv_2307_01328.not_lemma_maximal_strictLt`: counterexample and literal disproofs of
  `Lemma 1` (`K ≤ upperLevel n` and `K < upperLevel n`).
- `Papers.arxiv_2307_01328.counterexample_theorem_main`,
  `Papers.arxiv_2307_01328.not_theorem_main`: counterexample and literal disproof of
  `Theorem 1`.

## Source correspondence

- `document.tex` (`\label{lemma_maximal}`, lines 189–205):
  `counterexample_lemma_maximal`, `not_lemma_maximal`, `not_lemma_maximal_strictLt`.
- `document.tex` (`\label{theorem_main}`, lines 95–114):
  `counterexample_theorem_main`, `not_theorem_main`.

## Formalization Notes

See `README.md#formalization-notes`. This module formalizes the refutations of
`\label{lemma_maximal}` and `\label{theorem_main}` under all standing hypotheses of the paper.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2307_01328

section RHSUpperAndDisproofs

/-- Nonnegativity of `lemmaPsiTerm` for every `δ ≥ 0`. -/
theorem lemmaPsiTerm_nonneg (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ lemmaPsiTerm n l q ω δ := by
  rw [lemmaPsiTerm_def]
  have hent : 0 ≤ max ((l + 1 : ℝ)) (Real.log (ω δ)) := le_trans (by positivity) (le_max_left _ _)
  have h1 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
      max ((l + 1 : ℝ)) (Real.log (ω δ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _)) hent
  have h2 : 0 ≤ Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) *
      Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ω δ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ Real.sqrt (n : ℝ) * δ *
      (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
        Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
        ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ)
      (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (inv_nonneg.mpr (Real.rpow_nonneg zero_le_two _)))
  dsimp only; linarith

/-- Nonnegativity of `thmPsiTerm` for every `δ ≥ 0`. -/
theorem thmPsiTerm_nonneg (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ thmPsiTerm n l q ω δ := by
  rw [thmPsiTerm_def]
  have hent : 0 ≤ max ((l + 1 : ℝ)) (Real.log (ω δ)) := le_trans (by positivity) (le_max_left _ _)
  have h1 : 0 ≤ (Real.log (n : ℝ)) ^ 2 * max ((l + 1 : ℝ)) (Real.log (ω δ)) :=
    mul_nonneg (sq_nonneg _) hent
  have h2 : 0 ≤ Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) *
      Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ω δ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ (n : ℝ) * δ *
      (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
        Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
        ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ)
      (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (inv_nonneg.mpr (Real.rpow_nonneg zero_le_two _)))
  dsimp only; linarith

private lemma one_lt_log_of_eight_le {n : ℕ} (hn : 8 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (8 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le hn8)

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (Real.log_le_log zero_lt_two h2).trans_eq (Real.log_exp 1)

private lemma half_lt_log_two' : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h1 : (1 : ℝ) < Real.log (4 : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma nat_le_two_pow (l : ℕ) : l ≤ 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      rw [pow_succ']; omega

private lemma upperLevel_add_one_lt_four_mul_log {n : ℕ} (hn : 8 ≤ n) :
    (upperLevel n : ℝ) + 1 < 4 * Real.log (n : ℝ) := by
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_eight_le hn
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  have hup_def : upperLevel n = ⌈Real.logb 2 (n : ℝ)⌉₊ := rfl
  have hup : (upperLevel n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
    rw [hup_def]; exact Nat.ceil_lt_add_one hlogb_nn
  have hlogb_lt : Real.logb 2 (n : ℝ) < 2 * Real.log (n : ℝ) := by
    rw [Real.logb]
    calc Real.log (n : ℝ) / Real.log 2 < Real.log (n : ℝ) / (1 / 2) :=
          div_lt_div_of_pos_left (by linarith) (by norm_num) half_lt_log_two'
      _ = 2 * Real.log (n : ℝ) := by ring
  linarith

private lemma log_pow_four_le {n : ℕ} (hn : 8 ≤ n) :
    (Real.log (n : ℝ)) ^ 4 ≤ 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (n : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hlog_le : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hr_pos
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_lt_log_of_eight_le hn).le.trans' zero_le_one
  have h4 := pow_le_pow_left₀ hlog_nn hlog_le 4
  have hr4 : (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num,
      ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
    norm_num
  exact h4.trans_eq hr4

/-- $O(n^{1/4})$ upper bound on the summed $\psi_l(\delta)$ complexity infima at $\delta = 1/n$
when $n \ge 8$ and $\omega(1/n) \le 141^2 n^8$. -/
theorem sum_sInf_lemmaPsiTerm_le {n : ℕ} (hn : 8 ≤ n) {ωFn : ℝ → ℝ}
    (hω_nonneg : 0 ≤ ωFn (1 / (n : ℝ)))
    (hω_le : ωFn (1 / (n : ℝ)) ≤ (141 : ℝ) ^ 2 * (n : ℝ) ^ (8 : ℕ)) :
    ∑ l ∈ Finset.Icc 1 (upperLevel n),
      sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) ≤
      10485760 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let δ : ℝ := 1 / (n : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hL : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_eight_le hn
  have hup_lt : (upperLevel n : ℝ) + 1 < 4 * Real.log (n : ℝ) :=
    upperLevel_add_one_lt_four_mul_log hn
  have hlogω_le : Real.log (ωFn δ) ≤ 23 * Real.log (n : ℝ) := by
    rcases eq_or_lt_of_le hω_nonneg with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · have h1 := Real.log_le_log hpos hω_le
      have h2 : Real.log ((141 : ℝ) ^ 2 * (n : ℝ) ^ (8 : ℕ)) ≤ 23 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_pos hn_pos 8).ne', Real.log_pow (n : ℝ) 8]
        have h141 : Real.log ((141 : ℝ) ^ 2) ≤ 15 * Real.log 2 := by
          have hle := Real.log_le_log (by positivity : (0 : ℝ) < 141 ^ 2)
            (by norm_num : (141 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (15 : ℕ))
          rw [Real.log_pow (2 : ℝ) 15] at hle
          norm_num at hle ⊢
          exact hle
        have h15 : 15 * Real.log 2 ≤ 15 * Real.log (n : ℝ) := by nlinarith [log_two_le_one]
        norm_num at h141 ⊢
        linarith
      exact h1.trans h2
  have hterm_le : ∀ l ∈ Finset.Icc 1 (upperLevel n),
      sInf ((fun δ' : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ') '' Set.Ici 0) ≤
        40 * (Real.log (n : ℝ)) ^ 3 := fun l hl ↦ by
    have hbdd : BddBelow ((fun δ' : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ') '' Set.Ici 0) :=
      ⟨0, by rintro y ⟨δ', hδ', rfl⟩; exact lemmaPsiTerm_nonneg n l 2 ωFn hδ'⟩
    refine (csInf_le hbdd ⟨δ, hδ0, rfl⟩).trans ?_
    have hl_up : l ≤ upperLevel n := (Finset.mem_Icc.mp hl).2
    have hl_le : (l : ℝ) + 1 ≤ 4 * Real.log (n : ℝ) := by
      have : (l : ℝ) ≤ (upperLevel n : ℝ) := by exact_mod_cast hl_up
      linarith
    have hent_le : max ((l + 1 : ℝ)) (Real.log (ωFn δ)) ≤ 23 * Real.log (n : ℝ) :=
      max_le (by linarith) hlogω_le
    have hent_nn : 0 ≤ max ((l + 1 : ℝ)) (Real.log (ωFn δ)) :=
      le_trans (by positivity) (le_max_left _ _)
    have hn_rpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have ht1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
        max ((l + 1 : ℝ)) (Real.log (ωFn δ)) ≤ 23 * (Real.log (n : ℝ)) ^ 3 := by
      calc _ ≤ 1 * (Real.log (n : ℝ)) ^ 2 * (23 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hn_rpow (sq_nonneg _)) hent_le hent_nn
              (by positivity)
        _ = 23 * (Real.log (n : ℝ)) ^ 3 := by ring
    have h2l : (l : ℝ) / (2 : ℝ) ^ l ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast nat_le_two_pow l
    have hmax1 : Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) ≤ 1 :=
      Real.sqrt_le_iff.mpr
        ⟨zero_le_one, max_le h2l (inv_le_one_of_one_le₀ hn1) |>.trans (by norm_num)⟩
    have hsqrt_ent : Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ωFn δ))) ≤
        5 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq : max ((l + 1 : ℝ)) (Real.log (ωFn δ)) ≤ (5 * (Real.log (n : ℝ)) ^ 3) ^ 2 := by
        have hL6 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := by
          have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := one_le_pow₀ hL.le
          nlinarith
        calc max ((l + 1 : ℝ)) (Real.log (ωFn δ))
            ≤ 23 * Real.log (n : ℝ) := hent_le
          _ ≤ 25 * (Real.log (n : ℝ)) ^ 6 := by nlinarith
          _ = (5 * (Real.log (n : ℝ)) ^ 3) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have ht2 : Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) *
        Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ωFn δ))) ≤ 5 * (Real.log (n : ℝ)) ^ 3 :=
      (mul_le_mul hmax1 hsqrt_ent (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsqrt_n_delta : Real.sqrt (n : ℝ) * δ ≤ 1 := by
      dsimp only [δ]; rw [mul_one_div, div_le_one hn_pos]
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
    have hmax2 : Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) ≤ 1 := by
      refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
      rw [one_pow]
      refine max_le ?_ ?_
      · rw [div_le_one (by positivity)]
        have hle_2l : (l : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast nat_le_two_pow l
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ l by positivity]
      · exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
    have hsqrt_l1 : Real.sqrt (l + 1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hL2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc (l + 1 : ℝ) ≤ 4 * Real.log (n : ℝ) := hl_le
        _ ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by linarith
        _ = (2 * Real.log (n : ℝ)) ^ 2 := by ring
    have hpow_half :
        ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
            Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
              Real.sqrt (l + 1 : ℝ)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) ≤
          3 * (Real.log (n : ℝ)) ^ 3 := by
      rw [show (((2 : ℝ) - 1) / (2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hA : (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) ≤
          4 * (Real.log (n : ℝ)) ^ 3 := by
        calc _ ≤ 1 * (Real.log (n : ℝ)) ^ 2 * (4 * Real.log (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1) (sq_nonneg _))
                hl_le (by positivity) (by positivity)
          _ = 4 * (Real.log (n : ℝ)) ^ 3 := by ring
      have hB : Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt (l + 1 : ℝ) ≤ 2 * (Real.log (n : ℝ)) :=
        (mul_le_mul hmax2 hsqrt_l1 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hL3 : (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        nlinarith
      have hL6 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 6 := by
        have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hL.le
        nlinarith
      calc _ ≤ 4 * (Real.log (n : ℝ)) ^ 3 + 2 * Real.log (n : ℝ) := add_le_add hA hB
        _ ≤ 6 * (Real.log (n : ℝ)) ^ 3 := by linarith
        _ ≤ 9 * (Real.log (n : ℝ)) ^ 6 := by linarith
        _ = (3 * (Real.log (n : ℝ)) ^ 3) ^ 2 := by ring
    have h2_inv : ((2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * (l + 1 : ℝ)))⁻¹ ≤
        (Real.log (n : ℝ)) ^ 3 := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * (l + 1 : ℝ)) :=
        Real.one_le_rpow one_le_two (by positivity)
      exact (inv_le_one_of_one_le₀ h2ge1).trans (one_le_pow₀ hL.le)
    have ht3 : Real.sqrt (n : ℝ) * δ *
        (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
            Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
              Real.sqrt (l + 1 : ℝ)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) +
          ((2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * (l + 1 : ℝ)))⁻¹) ≤
        4 * (Real.log (n : ℝ)) ^ 3 :=
      (mul_le_mul hsqrt_n_delta (add_le_add hpow_half h2_inv)
        (add_nonneg (Real.rpow_nonneg (by positivity) _)
          (inv_nonneg.mpr (Real.rpow_nonneg zero_le_two _))) zero_le_one).trans_eq
        (by ring)
    dsimp only
    rw [lemmaPsiTerm_def]
    dsimp only
    refine (add_le_add (add_le_add ht1 ht2) ht3).trans ?_
    have hlog3 : 0 ≤ (Real.log (n : ℝ)) ^ 3 := by positivity
    linarith
  calc ∑ l ∈ Finset.Icc 1 (upperLevel n),
        sInf ((fun δ' : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ') '' Set.Ici 0)
      ≤ ∑ _ ∈ Finset.Icc 1 (upperLevel n), 40 * (Real.log (n : ℝ)) ^ 3 :=
        Finset.sum_le_sum hterm_le
    _ = (upperLevel n : ℝ) * (40 * (Real.log (n : ℝ)) ^ 3) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ (4 * Real.log (n : ℝ)) * (40 * (Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 160 * (Real.log (n : ℝ)) ^ 4 := by ring
    _ ≤ 160 * (65536 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_pow_four_le hn) (by norm_num)
    _ = 10485760 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← mul_assoc]; norm_num

private lemma thmLowerLevel_one_half : thmLowerLevel 1 (1 / 2) = 1 := by
  have hlow : thmLowerLevel 1 (1 / 2) = ⌈-Real.logb 2 ((1 : ℝ) * (1 / 2))⌉ := rfl
  rw [hlow, one_mul, Real.logb, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
    neg_div, div_self (Real.log_pos one_lt_two).ne', neg_neg, Int.ceil_one]

private lemma two_mul_k_pow_four_rpow {k : ℕ} :
    ((((2 * k) ^ 4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = ((2 * k : ℕ) : ℝ) ∧
      Real.sqrt ((((2 * k) ^ 4 : ℕ) : ℝ)) = ((2 * k : ℕ) : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · push_cast
    rw [← Real.rpow_natCast (2 * (k : ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  · push_cast
    rw [show (2 * (k : ℝ)) ^ 4 = ((2 * (k : ℝ)) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

private lemma upperLevel_pos_of_eight_le {n : ℕ} (hn : 8 ≤ n) : 0 < upperLevel n := by
  have hup : upperLevel n = ⌈Real.logb 2 (n : ℝ)⌉₊ := rfl
  rw [hup, Nat.ceil_pos, Real.logb]
  exact div_pos (by linarith [one_lt_log_of_eight_le hn]) (Real.log_pos one_lt_two)

/-- Explicit counterexample violating `Lemma 1`'s maximal inequality at `K = 0`, `M_κ = 1`,
`q = 2` for any given constant `D : ℝ`. -/
theorem counterexample_lemma_maximal (D : ℝ) :
    ∃ (r m : ℕ) (G : SimpleGraph (Fin m)),
      let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ (hdeg : ∀ v : Fin m, G.degree v ≤ 20),
        let P := walkSpaceMeasure G hdeg
        let U := unifCoord (m := m)
        let Z := walkCoord (m := m)
        let ℱ := ballIndicatorClass G r
        let ωFn := fun ε : ℝ ↦ ((uniformLqCoveringNumber 2 1 ℱ ε).toNat : ℝ)
        let n := 2 * r
        4 ≤ r ∧ 10 * 21 ^ r ≤ m ∧ 2 ≤ m ∧ (6 * r : ℕ∞) < G.egirth ∧
          HasExpAlphaMixing P U Z (1 / 12800) ∧ 0 < upperLevel n ∧
          (1 : ℝ) / Real.sqrt (n : ℝ) +
            D * (1 : ℝ) * ∑ l ∈ Finset.Icc (0 + 1) (upperLevel n),
              sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) <
            ProbabilityTheory.psiOrliczNorm 1 (lemmaSupVar P U Z ℱ n 0) P := by
  classical
  let Dpos := max D 0
  let A : ℝ := 1 + Dpos * 10485760
  let k : ℕ := max 2 (Nat.ceil ((80 / 17 : ℝ) * A) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  let r : ℕ := 8 * k ^ 4
  have hr4 : 4 ≤ r := by
    have : 16 ≤ k ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ k ^ 4 := Nat.pow_le_pow_left hk2 4
    omega
  obtain ⟨m, G, hm, hm2, hgirth, hdeg_all, hexp_all⟩ :=
    exists_expanderWalk_counterexample_graph r (by omega)
  let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨r, m, G, hdeg_all, hr4, hm, hm2, hgirth,
    hasExpAlphaMixing_walkSpace hm2 G hdeg_all hexp_all,
    upperLevel_pos_of_eight_le (by omega : 8 ≤ 2 * r), ?_⟩
  let P := walkSpaceMeasure G hdeg_all
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let ωFn := fun ε : ℝ ↦ ((uniformLqCoveringNumber 2 1 ℱ ε).toNat : ℝ)
  let n := 2 * r
  have hn_eq : n = (2 * k) ^ 4 := by dsimp only [n, r]; ring
  have hn8 : 8 ≤ n := by omega
  have hpoly : ωFn (1 / (n : ℝ)) ≤ (141 : ℝ) ^ 2 * (n : ℝ) ^ (8 : ℕ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := uniformLqCoveringNumber_ballIndicatorClass_le_poly G r hgirth
      (ε := 1 / (n : ℝ)) (one_div_pos.mpr hn_pos)
      (one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n)))
    simpa [ωFn, one_div_one_div] using h1
  have hsum_le : ∑ l ∈ Finset.Icc (0 + 1) (upperLevel n),
      sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) ≤
      10485760 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [zero_add] using sum_sInf_lemmaPsiTerm_le hn8 (Nat.cast_nonneg _) hpoly
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc (0 + 1) (upperLevel n),
      sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) := by
    refine Finset.sum_nonneg fun l _ ↦ Real.sInf_nonneg ?_
    rintro y ⟨δ, hδ, rfl⟩; exact lemmaPsiTerm_nonneg n l 2 ωFn hδ
  have ⟨hrpow, hsqrt⟩ := two_mul_k_pow_four_rpow (k := k)
  rw [← hn_eq] at hrpow hsqrt
  have h1_le : (1 : ℝ) / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hk1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    rw [hrpow, hsqrt]
    exact (div_le_self zero_le_one (one_le_pow₀ hk1)).trans hk1
  have hrhs_le : (1 : ℝ) / Real.sqrt (n : ℝ) +
      D * (1 : ℝ) * ∑ l ∈ Finset.Icc (0 + 1) (upperLevel n),
        sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) ≤
      A * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hD_le : D * (1 : ℝ) ≤ Dpos := by rw [mul_one]; exact le_max_left D 0
    have hmul := mul_le_mul hD_le hsum_le hsum_nn (le_max_right D 0)
    dsimp only [A]; linarith
  have hk_gt : (80 / 17 : ℝ) * A < 2 * (k : ℝ) := by
    have hceil : (80 / 17 : ℝ) * A < (Nat.ceil ((80 / 17 : ℝ) * A) + 1 : ℝ) := by
      linarith [Nat.le_ceil ((80 / 17 : ℝ) * A)]
    have hk_ge : (Nat.ceil ((80 / 17 : ℝ) * A) + 1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil ((80 / 17 : ℝ) * A) + 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hgap : A * (n : ℝ) ^ (1 / 4 : ℝ) < (17 / 80 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [hrpow, hsqrt]
    have h2k_eq : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h2k_eq]
    have hn4_pos : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    nlinarith
  exact (hrhs_le.trans_lt hgap).trans_le (lemma_lhs_ge hr4 hm G hdeg_all)

private lemma not_lemma_maximal_aux (KCond : ℕ → ℕ → Prop)
    (hK0 : ∀ n, 0 < upperLevel n → KCond n 0) :
    ¬ ∀ (c : ℝ), 0 < c →
      ∃ D : ℝ, 0 < D ∧
        ∀ {Ω 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
          (ℱ : Set (𝒵 → ℝ)) (κ : 𝒵 → ℝ) (Mκ : ℝ) (q : ℝ≥0∞),
          1 < q → ∀ [Fact (1 ≤ q)], q ≠ ⊤ →
          (∀ i : ℕ, Measurable (U i)) →
          (∀ i : ℕ, Measurable (Z i)) →
          HasExpAlphaMixing P U Z c →
          (∀ i : ℕ, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) →
          ℱ.Nonempty →
          (∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ (∀ h ∈ ℱ₀, Measurable h) ∧
            ∀ f ∈ ℱ, ∃ seq : ℕ → 𝒵 → ℝ, (∀ k : ℕ, seq k ∈ ℱ₀) ∧
              ∀ z : 𝒵, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z))) →
          (∀ f ∈ ℱ, ∀ z : 𝒵, 0 ≤ f z ∧ |f z| ≤ κ z) →
          Measurable κ →
          0 < Mκ →
          (∀ z : 𝒵, |κ z| ≤ Mκ) →
          (⨆ z : 𝒵, κ z) = Mκ →
          (∀ ε : ℝ, 0 < ε → uniformLqCoveringNumber q Mκ ℱ ε < ⊤) →
          ∀ (n K : ℕ), 2 ≤ n → KCond n K →
            ProbabilityTheory.psiOrliczNorm 1 (lemmaSupVar P U Z ℱ n K) P ≤
              Mκ / Real.sqrt (n : ℝ) +
                D * Mκ *
                  ∑ l ∈ Finset.Icc (K + 1) (upperLevel n),
                    sInf ((fun δ : ℝ ↦
                      lemmaPsiTerm n l q.toReal
                        (fun ε ↦ ((uniformLqCoveringNumber q Mκ ℱ ε).toNat : ℝ)) δ) ''
                      Set.Ici 0) := by
  classical
  intro H
  obtain ⟨D, _, hD⟩ := H (1 / 12800) (by norm_num)
  obtain ⟨r, m, G, hdeg, hr4, hm, hm2, _, hmix, hup_pos, hlt⟩ :=
    counterexample_lemma_maximal D
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hbound := hD (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
    (ballIndicatorClass G r) (fun _ ↦ 1) 1 2 (by norm_num) (by norm_num)
    measurable_unifCoord measurable_walkCoord hmix (hasLaw_unifCoord G hdeg)
    (ballIndicatorClass_nonempty (by omega) G r)
    (ballIndicatorClass_pointwiseMeasurable G r)
    (fun f hf z ↦ ⟨ballIndicatorClass_nonneg hf z, ballIndicatorClass_abs_le_one hf z⟩)
    measurable_const zero_lt_one (fun _ ↦ by norm_num) ciSup_const
    (fun ε _ ↦ lt_top_iff_ne_top.mpr (uniformLqCoveringNumber_ballIndicatorClass_ne_top G r ε))
    (2 * r) 0 (by omega) (hK0 (2 * r) hup_pos)
  simp only [ENNReal.toReal_ofNat] at hbound
  linarith

/-- Literal disproof of `Lemma 1` (`\label{lemma_maximal}`, lines 189–205) with all standing
hypotheses intact (`K ≤ upperLevel n`). -/
theorem not_lemma_maximal :
    ¬ ∀ (c : ℝ), 0 < c →
      ∃ D : ℝ, 0 < D ∧
        ∀ {Ω 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
          (ℱ : Set (𝒵 → ℝ)) (κ : 𝒵 → ℝ) (Mκ : ℝ) (q : ℝ≥0∞),
          1 < q → ∀ [Fact (1 ≤ q)], q ≠ ⊤ →
          (∀ i : ℕ, Measurable (U i)) →
          (∀ i : ℕ, Measurable (Z i)) →
          HasExpAlphaMixing P U Z c →
          (∀ i : ℕ, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) →
          ℱ.Nonempty →
          (∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ (∀ h ∈ ℱ₀, Measurable h) ∧
            ∀ f ∈ ℱ, ∃ seq : ℕ → 𝒵 → ℝ, (∀ k : ℕ, seq k ∈ ℱ₀) ∧
              ∀ z : 𝒵, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z))) →
          (∀ f ∈ ℱ, ∀ z : 𝒵, 0 ≤ f z ∧ |f z| ≤ κ z) →
          Measurable κ →
          0 < Mκ →
          (∀ z : 𝒵, |κ z| ≤ Mκ) →
          (⨆ z : 𝒵, κ z) = Mκ →
          (∀ ε : ℝ, 0 < ε → uniformLqCoveringNumber q Mκ ℱ ε < ⊤) →
          ∀ (n K : ℕ), 2 ≤ n → K ≤ upperLevel n →
            ProbabilityTheory.psiOrliczNorm 1 (lemmaSupVar P U Z ℱ n K) P ≤
              Mκ / Real.sqrt (n : ℝ) +
                D * Mκ *
                  ∑ l ∈ Finset.Icc (K + 1) (upperLevel n),
                    sInf ((fun δ : ℝ ↦
                      lemmaPsiTerm n l q.toReal
                        (fun ε ↦ ((uniformLqCoveringNumber q Mκ ℱ ε).toNat : ℝ)) δ) ''
                      Set.Ici 0) :=
  not_lemma_maximal_aux (fun n K ↦ K ≤ upperLevel n) (fun _ h ↦ h.le)

/-- Literal disproof of `Lemma 1` even under the repaired strict index condition
`K < upperLevel n`. -/
theorem not_lemma_maximal_strictLt :
    ¬ ∀ (c : ℝ), 0 < c →
      ∃ D : ℝ, 0 < D ∧
        ∀ {Ω 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
          (ℱ : Set (𝒵 → ℝ)) (κ : 𝒵 → ℝ) (Mκ : ℝ) (q : ℝ≥0∞),
          1 < q → ∀ [Fact (1 ≤ q)], q ≠ ⊤ →
          (∀ i : ℕ, Measurable (U i)) →
          (∀ i : ℕ, Measurable (Z i)) →
          HasExpAlphaMixing P U Z c →
          (∀ i : ℕ, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) →
          ℱ.Nonempty →
          (∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ (∀ h ∈ ℱ₀, Measurable h) ∧
            ∀ f ∈ ℱ, ∃ seq : ℕ → 𝒵 → ℝ, (∀ k : ℕ, seq k ∈ ℱ₀) ∧
              ∀ z : 𝒵, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z))) →
          (∀ f ∈ ℱ, ∀ z : 𝒵, 0 ≤ f z ∧ |f z| ≤ κ z) →
          Measurable κ →
          0 < Mκ →
          (∀ z : 𝒵, |κ z| ≤ Mκ) →
          (⨆ z : 𝒵, κ z) = Mκ →
          (∀ ε : ℝ, 0 < ε → uniformLqCoveringNumber q Mκ ℱ ε < ⊤) →
          ∀ (n K : ℕ), 2 ≤ n → K < upperLevel n →
            ProbabilityTheory.psiOrliczNorm 1 (lemmaSupVar P U Z ℱ n K) P ≤
              Mκ / Real.sqrt (n : ℝ) +
                D * Mκ *
                  ∑ l ∈ Finset.Icc (K + 1) (upperLevel n),
                    sInf ((fun δ : ℝ ↦
                      lemmaPsiTerm n l q.toReal
                        (fun ε ↦ ((uniformLqCoveringNumber q Mκ ℱ ε).toNat : ℝ)) δ) ''
                      Set.Ici 0) :=
  not_lemma_maximal_aux (fun n K ↦ K < upperLevel n) (fun _ h ↦ h)

/-- Explicit counterexample violating `Theorem 1`'s maximal inequality at
`(a_n, b_n) = (1/4, 1/2)`, `M_g = 1`, `M_κ = 1`, `q = 2` for any given constants `C, D : ℝ`. -/
theorem counterexample_theorem_main (C D : ℝ) :
    ∃ (r m : ℕ) (G : SimpleGraph (Fin m)),
      let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ (hdeg : ∀ v : Fin m, G.degree v ≤ 20),
        let P := walkSpaceMeasure G hdeg
        let U := unifCoord (m := m)
        let Z := walkCoord (m := m)
        let ℱ := ballIndicatorClass G r
        let ωFn := fun ε : ℝ ↦ ((uniformLqCoveringNumber 2 1 ℱ ε).toNat : ℝ)
        let n := 2 * r
        4 ≤ r ∧ 10 * 21 ^ r ≤ m ∧ 2 ≤ m ∧ (6 * r : ℕ∞) < G.egirth ∧
          HasExpAlphaMixing P U Z (1 / 12800) ∧
          1 / ((1 : ℝ) * (n : ℝ)) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 / (1 : ℝ) ∧
          C * (1 : ℝ) / Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)) +
            D * (1 : ℝ) / Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)) *
              ∑ l ∈ Finset.Icc (thmLowerLevel 1 (1 / 2)) (upperLevel n : ℤ),
                sInf ((fun δ : ℝ ↦ thmPsiTerm n l.toNat 2 ωFn δ) '' Set.Ici 0) <
            ProbabilityTheory.psiOrliczNorm 1 (thmSupVar P U Z ℱ n (1 / 4) (1 / 2)) P := by
  classical
  let Cpos := max C 0
  let Dpos := max D 0
  let A : ℝ := 2 * Cpos + 2 * Dpos * 10485760
  let k : ℕ := max 2 (Nat.ceil (5 * A) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  let r : ℕ := 8 * k ^ 4
  have hr4 : 4 ≤ r := by
    have : 16 ≤ k ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ k ^ 4 := Nat.pow_le_pow_left hk2 4
    omega
  obtain ⟨m, G, hm, hm2, hgirth, hdeg_all, hexp_all⟩ :=
    exists_expanderWalk_counterexample_graph r (by omega)
  let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let P := walkSpaceMeasure G hdeg_all
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let ωFn := fun ε : ℝ ↦ ((uniformLqCoveringNumber 2 1 ℱ ε).toNat : ℝ)
  let n := 2 * r
  have hn_eq : n = (2 * k) ^ 4 := by dsimp only [n, r]; ring
  have hn8 : 8 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨r, m, G, hdeg_all, hr4, hm, hm2, hgirth,
    hasExpAlphaMixing_walkSpace hm2 G hdeg_all hexp_all, ?_, by norm_num, ?_⟩
  · rw [one_mul]
    exact one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
  · have hpoly : ωFn (1 / (n : ℝ)) ≤ (141 : ℝ) ^ 2 * (n : ℝ) ^ (8 : ℕ) := by
      have h1 := uniformLqCoveringNumber_ballIndicatorClass_le_poly G r hgirth
        (ε := 1 / (n : ℝ)) (one_div_pos.mpr hn_pos)
        (one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n)))
      simpa [ωFn, one_div_one_div] using h1
    have hsum_lemma := sum_sInf_lemmaPsiTerm_le hn8 (Nat.cast_nonneg _) hpoly
    have hsum_thm :
        ∑ l ∈ Finset.Icc (thmLowerLevel 1 (1 / 2)) (upperLevel n : ℤ),
          sInf ((fun δ : ℝ ↦ thmPsiTerm n l.toNat 2 ωFn δ) '' Set.Ici 0) ≤
          Real.sqrt (n : ℝ) * (10485760 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [thmLowerLevel_one_half]
      have hmap : Finset.Icc (1 : ℤ) (upperLevel n : ℤ) =
          (Finset.Icc 1 (upperLevel n)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hmap, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast]
      have hterm : ∀ l ∈ Finset.Icc 1 (upperLevel n),
          sInf ((fun δ : ℝ ↦ thmPsiTerm n l 2 ωFn δ) '' Set.Ici 0) ≤
            Real.sqrt (n : ℝ) * sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) :=
        fun l _ ↦ by
          have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hbdd_t : BddBelow ((fun δ : ℝ ↦ thmPsiTerm n l 2 ωFn δ) '' Set.Ici 0) :=
            ⟨0, by rintro y ⟨δ, hδ, rfl⟩; exact thmPsiTerm_nonneg n l 2 ωFn hδ⟩
          have hdiv_le : sInf ((fun δ : ℝ ↦ thmPsiTerm n l 2 ωFn δ) '' Set.Ici 0) /
              Real.sqrt (n : ℝ) ≤
              sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) := by
            refine le_csInf ⟨lemmaPsiTerm n l 2 ωFn 0, 0, le_rfl, rfl⟩ ?_
            rintro y ⟨δ, hδ, rfl⟩
            rw [div_le_iff₀ hsqrt_pos, mul_comm,
              ← thmPsiTerm_eq_sqrt_mul_lemmaPsiTerm (by omega) l 2 ωFn δ]
            exact csInf_le hbdd_t ⟨δ, hδ, rfl⟩
          exact ((div_le_iff₀ hsqrt_pos).mp hdiv_le).trans_eq (mul_comm _ _)
      calc ∑ l ∈ Finset.Icc 1 (upperLevel n),
            sInf ((fun δ : ℝ ↦ thmPsiTerm n l 2 ωFn δ) '' Set.Ici 0)
          ≤ ∑ l ∈ Finset.Icc 1 (upperLevel n),
              Real.sqrt (n : ℝ) * sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) :=
            Finset.sum_le_sum hterm
        _ = Real.sqrt (n : ℝ) * ∑ l ∈ Finset.Icc 1 (upperLevel n),
              sInf ((fun δ : ℝ ↦ lemmaPsiTerm n l 2 ωFn δ) '' Set.Ici 0) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.sqrt (n : ℝ) * (10485760 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_lemma (Real.sqrt_nonneg _)
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc (thmLowerLevel 1 (1 / 2)) (upperLevel n : ℤ),
        sInf ((fun δ : ℝ ↦ thmPsiTerm n l.toNat 2 ωFn δ) '' Set.Ici 0) := by
      refine Finset.sum_nonneg fun l _ ↦ Real.sInf_nonneg ?_
      rintro y ⟨δ, hδ, rfl⟩; exact thmPsiTerm_nonneg n l.toNat 2 ωFn hδ
    have hsqrt_quarter : Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)) = Real.sqrt (n : ℝ) / 2 := by
      rw [show (n : ℝ) * (1 / 4 : ℝ) = (n : ℝ) / 4 by ring, Real.sqrt_div hn_pos.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have ⟨hrpow, hsqrt⟩ := two_mul_k_pow_four_rpow (k := k)
    rw [← hn_eq] at hrpow hsqrt
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [hsqrt]; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))
    have h1_le : (2 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hrpow]; exact_mod_cast (by omega : 1 ≤ 2 * k)
      have hdiv1 : (2 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 := div_le_self zero_le_two hsqrt_ge1
      nlinarith
    have hrhs_le :
        C * (1 : ℝ) / Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)) +
          D * (1 : ℝ) / Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)) *
            ∑ l ∈ Finset.Icc (thmLowerLevel 1 (1 / 2)) (upperLevel n : ℤ),
              sInf ((fun δ : ℝ ↦ thmPsiTerm n l.toNat 2 ωFn δ) '' Set.Ici 0) ≤
          A * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hsqrt_quarter]
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hC_term :
          C * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2) ≤ 2 * Cpos * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hC_le : C ≤ Cpos := le_max_left C 0
        have hdiv : C * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2) ≤ Cpos * (2 / Real.sqrt (n : ℝ)) :=
          calc C * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2)
              = (C * 1) * (2 / Real.sqrt (n : ℝ)) := by ring
            _ ≤ Cpos * (2 / Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact hdiv.trans <|
          (mul_le_mul_of_nonneg_left h1_le (le_max_right C 0)).trans_eq (by ring)
      have hD_term :
          D * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2) *
              ∑ l ∈ Finset.Icc (thmLowerLevel 1 (1 / 2)) (upperLevel n : ℤ),
                sInf ((fun δ : ℝ ↦ thmPsiTerm n l.toNat 2 ωFn δ) '' Set.Ici 0) ≤
            2 * Dpos * 10485760 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hD_le : D * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2) ≤ 2 * Dpos / Real.sqrt (n : ℝ) := by
          have h1 : D ≤ Dpos := le_max_left D 0
          calc D * (1 : ℝ) / (Real.sqrt (n : ℝ) / 2)
              = D * (2 / Real.sqrt (n : ℝ)) := by ring
            _ ≤ Dpos * (2 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 * Dpos / Real.sqrt (n : ℝ) := by ring
        calc _ ≤ (2 * Dpos / Real.sqrt (n : ℝ)) *
                (Real.sqrt (n : ℝ) * (10485760 * (n : ℝ) ^ (1 / 4 : ℝ))) :=
              mul_le_mul hD_le hsum_thm hsum_nn (by positivity)
          _ = 2 * Dpos * 10485760 * (n : ℝ) ^ (1 / 4 : ℝ) := by
              field_simp [hsqrt_pos.ne']
      dsimp only [A]; linarith
    have hk_gt : 5 * A < 2 * (k : ℝ) := by
      have hceil : 5 * A < (Nat.ceil (5 * A) + 1 : ℝ) := by linarith [Nat.le_ceil (5 * A)]
      have hk_ge : (Nat.ceil (5 * A) + 1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (5 * A) + 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      linarith
    have hgap : A * (n : ℝ) ^ (1 / 4 : ℝ) < (1 / 5 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [hrpow, hsqrt]
      have h2k_eq : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h2k_eq]
      have hn4_pos : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      nlinarith
    exact (hrhs_le.trans_lt hgap).trans_le (thm_lhs_ge hr4 hm G hdeg_all)

/-- Literal disproof of `Theorem 1` (`\label{theorem_main}`, lines 95–114) with all standing
hypotheses intact. -/
theorem not_theorem_main :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℝ), 0 < c →
        ∃ D : ℝ, 0 < D ∧
          ∀ {Ω 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
            (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (g : ℝ → ℝ) (Mg : ℝ)
            (ℱ : Set (𝒵 → ℝ)) (κ : 𝒵 → ℝ) (Mκ : ℝ) (q : ℝ≥0∞),
            1 < q → ∀ [Fact (1 ≤ q)], q ≠ ⊤ →
            (∀ i : ℕ, Measurable (X i)) →
            (∀ i : ℕ, Measurable (Z i)) →
            HasExpAlphaMixing P X Z c →
            (∀ i : ℕ, MeasureTheory.HasPDF (X i) P volume) →
            Measurable g →
            (∀ t : ℝ, 0 ≤ g t) →
            0 < Mg →
            (∀ t : ℝ, |g t| ≤ Mg) →
            (⨆ t : ℝ, |g t|) = Mg →
            (∀ i : ℕ, P.map (X i) = volume.withDensity fun t ↦ ENNReal.ofReal (g t)) →
            ℱ.Nonempty →
            (∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ (∀ h ∈ ℱ₀, Measurable h) ∧
              ∀ f ∈ ℱ, ∃ seq : ℕ → 𝒵 → ℝ, (∀ k : ℕ, seq k ∈ ℱ₀) ∧
                ∀ z : 𝒵, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z))) →
            (∀ f ∈ ℱ, ∀ z : 𝒵, |f z| ≤ κ z) →
            Measurable κ →
            0 < Mκ →
            (∀ z : 𝒵, |κ z| ≤ Mκ) →
            (⨆ z : 𝒵, κ z) = Mκ →
            (∀ ε : ℝ, 0 < ε → uniformLqCoveringNumber q Mκ ℱ ε < ⊤) →
            ∀ (n : ℕ) (an bn : ℝ), 2 ≤ n →
              0 < an → an ≤ bn → 1 / (Mg * (n : ℝ)) ≤ bn → bn < 1 / Mg →
              ProbabilityTheory.psiOrliczNorm 1 (thmSupVar P X Z ℱ n an bn) P ≤
                C * Mκ / Real.sqrt ((n : ℝ) * an) +
                  D * Mκ / Real.sqrt ((n : ℝ) * an) *
                    ∑ l ∈ Finset.Icc (thmLowerLevel Mg bn) (upperLevel n : ℤ),
                      sInf ((fun δ : ℝ ↦
                        thmPsiTerm n l.toNat q.toReal
                          (fun ε ↦ ((uniformLqCoveringNumber q Mκ ℱ ε).toNat : ℝ)) δ) ''
                        Set.Ici 0) := by
  classical
  rintro ⟨C, _, hC⟩
  obtain ⟨D, _, hD⟩ := hC (1 / 12800) (by norm_num)
  obtain ⟨r, m, G, hdeg, hr4, hm, hm2, _, hmix, hbn_lo, hbn_hi, hlt⟩ :=
    counterexample_theorem_main C D
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hbound := hD (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
    (TauCeti.Probability.uniformPDFReal 0 1) 1 (ballIndicatorClass G r) (fun _ ↦ 1) 1 2
    (by norm_num) (by norm_num) measurable_unifCoord measurable_walkCoord hmix
    (hasPDF_unifCoord G hdeg) measurable_uniformPDFReal_zero_one
    uniformPDFReal_zero_one_nonneg zero_lt_one abs_uniformPDFReal_zero_one_le
    iSup_abs_uniformPDFReal_zero_one_eq (map_unifCoord_eq_withDensity G hdeg)
    (ballIndicatorClass_nonempty (by omega) G r) (ballIndicatorClass_pointwiseMeasurable G r)
    (fun f hf z ↦ ballIndicatorClass_abs_le_one hf z) measurable_const zero_lt_one
    (fun _ ↦ by norm_num) ciSup_const
    (fun ε _ ↦ lt_top_iff_ne_top.mpr (uniformLqCoveringNumber_ballIndicatorClass_ne_top G r ε))
    (2 * r) (1 / 4) (1 / 2) (by omega) (by norm_num) (by norm_num) hbn_lo hbn_hi
  simp only [ENNReal.toReal_ofNat] at hbound
  linarith

end RHSUpperAndDisproofs

end Papers.arxiv_2307_01328
