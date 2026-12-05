module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00322.GuardedTropical

import Mathlib.Data.Fin.Basic

/-!
# Reasoning About Weighted Programs: The Ski Rental Problem (Section 6)

This module formalizes Section 6 (`sec:using`, Examples 7 and 8, `main.tex:548-619, 886-920`) of
*Kleene Algebra With Tests for Weighted Programs* (`arXiv:2303.00322` by Igor Sedlár).

## Main definitions

- `Papers.arxiv_2303_00322.evalSumPow`: semantic bounded sum `1 + a + ... + a^n` in any semiring.
- `Papers.arxiv_2303_00322.skiRentalTS`: concrete `TropicalENat`-weighted transition system over
  `Fin (n + 1)` modeling the `n`-day ski rental problem with buy cost `y`.
- `Papers.arxiv_2303_00322.skiGTValuation`: canonical valuation in `GT SkiBoolVar SkiProgVar`
  from Example 8 (`main.tex:595`).
- `Papers.arxiv_2303_00322.optimalWeight`: the optimal-trace operator `ϑ_G(Y)` on `GT`
  (`main.tex:608-611`).
- `Papers.arxiv_2303_00322.skiExactCounterTraces`: exact-`n`-step counter-consistent trace
  restriction of Example 8 in `GT`.

## Main results

- `kstar_add_eq`: Kozen's denesting rule `(a + b)∗ = a∗ * (b * a∗)∗` in any `KleeneAlgebra`.
- `example7_skiProgram_eq_skiProgramStar`: Example 7, part 1 (`main.tex:553-560`).
- `example7_skiProgramStar_eq_skiProgramPlus`, `example7_skiProgram_eq_skiProgramPlus`:
  Example 7, part 2 (`main.tex:578-584, 886-920`), proved for arbitrary KAWTs (without needing
  `*`-continuity).
- `skiRental_example7_nonvacuous`, `skiRental_relational_optimal_weight`: unconditional
  non-degenerate joint non-vacuity witness for Example 7 in `TropicalRel (Fin (n + 1))`, showing
  exact optimal weight `min n y` from state `n` and `0` from state `0`.
- `example8_skiPlus_gt_mem_iff`: exact trace enumeration of `X = v(skiProgramPlus n)` in `GT`
  (`main.tex:597-605`).
- `example8_optimalWeight_neg`, `example8_optimalWeight_pos_zero`,
  `example8_optimalWeight_pos_succ`, `example8_optimalWeight_literal_counterexample`,
  `example8_exactCounter_optimalWeight`: exact `ϑ_X` calculations, counterexample to literal
  `main.tex:616`, and sharp counter-consistent repair achieving `min n y`.
-/

public section

namespace Papers.arxiv_2303_00322

universe u v

open scoped Computability

/-! ### General Kleene algebra lemmas for Section 6 -/

/-- Kozen (1994), Proposition 2.7 (denesting rule, `main.tex:553`):
in every Kleene algebra, `(a + b)∗ = a∗ * (b * a∗)∗`. -/
theorem kstar_add_eq {K : Type*} [KleeneAlgebra K] (a b : K) :
    (a + b)∗ = a∗ * (b * a∗)∗ := by
  apply le_antisymm
  · refine kstar_le_of_mul_le_right ?_ ?_
    · calc
        (1 : K) = 1 * 1 := (one_mul 1).symm
        _ ≤ a∗ * (b * a∗)∗ := mul_le_mul' one_le_kstar one_le_kstar
    · rw [right_distrib]
      refine add_le ?_ ?_
      · rw [← mul_assoc]
        exact mul_le_mul_left mul_kstar_le_kstar _
      · rw [← mul_assoc]
        calc
          b * a∗ * (b * a∗)∗ ≤ (b * a∗)∗ := mul_kstar_le_kstar
          _ = 1 * (b * a∗)∗ := (one_mul _).symm
          _ ≤ a∗ * (b * a∗)∗ := mul_le_mul_left one_le_kstar _
  · have ha : a∗ ≤ (a + b)∗ := kstar_mono (le_self_add (a := a) (b := b))
    have hb : b ≤ (a + b)∗ := (le_add_self (a := b) (b := a)).trans le_kstar
    have hba : (b * a∗)∗ ≤ (a + b)∗ := by
      calc
        (b * a∗)∗ ≤ ((a + b)∗ * (a + b)∗)∗ := kstar_mono (mul_le_mul' hb ha)
        _ = (a + b)∗∗ := by rw [kstar_mul_kstar]
        _ = (a + b)∗ := kstar_idem _
    calc
      a∗ * (b * a∗)∗ ≤ (a + b)∗ * (a + b)∗ := mul_le_mul' ha hba
      _ = (a + b)∗ := kstar_mul_kstar _

/-- If `b * a = 0` in a Kleene algebra, then `b * a∗ = b` (`main.tex:888-895`). -/
theorem mul_kstar_of_mul_eq_zero {K : Type*} [KleeneAlgebra K] {a b : K} (h : b * a = 0) :
    b * a∗ = b := by
  apply le_antisymm
  · refine mul_kstar_le_self ?_
    rw [h, ← idemSemiring_bot_eq_zero]
    exact bot_le
  · simpa only [mul_one] using mul_le_mul_right (one_le_kstar (a := a)) b

/-- If `b * b = 0` in a Kleene algebra, then `b∗ = 1 + b` (`main.tex:896-899`). -/
theorem kstar_of_mul_self_eq_zero {K : Type*} [KleeneAlgebra K] {b : K} (h : b * b = 0) :
    b∗ = 1 + b := by
  apply le_antisymm
  · refine kstar_le_of_mul_le_left (le_self_add (a := 1) (b := b)) ?_
    rw [right_distrib, one_mul, h, add_zero]
    exact le_add_self
  · exact add_le one_le_kstar le_kstar

/-- Semantic bounded sum `1 + a + a^2 + ... + a^n` (`main.tex:571`). -/
def evalSumPow {K : Type*} [Semiring K] (a : K) : ℕ → K
  | 0 => 1
  | n + 1 => evalSumPow a n + a ^ (n + 1)

@[simp]
theorem evalSumPow_zero {K : Type*} [Semiring K] (a : K) : evalSumPow a 0 = 1 := by rfl

@[simp]
theorem evalSumPow_succ {K : Type*} [Semiring K] (a : K) (n : ℕ) :
    evalSumPow a (n + 1) = evalSumPow a n + a ^ (n + 1) := by rfl

theorem evalProg_sumPow {P B F K : Type*} [KAWT K] (v : Valuation P B F K)
    (p : WeightedProg P B F) (n : ℕ) :
    v.evalProg (p.sumPow n) = evalSumPow (v.evalProg p) n := by
  induction n with
  | zero => simp [WeightedProg.sumPow_zero, evalSumPow_zero]
  | succ n ih =>
    rw [WeightedProg.sumPow_succ, evalSumPow_succ, Valuation.evalProg_add, ih,
      Valuation.evalProg_pow]

/-- If `a ^ (n + 1) = 0` in a Kleene algebra, then `a∗ = 1 + a + ... + a^n`
(`main.tex:900-919`, without requiring `*`-continuity). -/
theorem kstar_eq_evalSumPow_of_pow_succ_eq_zero {K : Type*} [KleeneAlgebra K]
    {a : K} {n : ℕ} (h : a ^ (n + 1) = 0) :
    a∗ = evalSumPow a n := by
  have hone_le : ∀ k : ℕ, (1 : K) ≤ evalSumPow a k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans le_self_add
  have hsum_le : ∀ k : ℕ, evalSumPow a k ≤ a∗ := by
    intro k
    induction k with
    | zero => exact one_le_kstar
    | succ k ih => exact add_le ih pow_le_kstar
  have hmul_step : ∀ k : ℕ, evalSumPow a k * a ≤ evalSumPow a k + a ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [evalSumPow_zero, one_mul, pow_one]
      exact le_add_self
    | succ k ih =>
      rw [evalSumPow_succ, right_distrib, ← pow_succ]
      exact add_le (ih.trans le_self_add) le_add_self
  apply le_antisymm
  · refine kstar_le_of_mul_le_left (hone_le n) ?_
    have hm := hmul_step n
    rwa [h, add_zero] at hm
  · exact hsum_le n

/-! ### Example 7: Algebraic equivalence of ski rental programs (`main.tex:552-591, 886-920`) -/

/-- **Example 7, part 1** (`main.tex:553-560`): in any KAWT `K` and any valuation `v`, the ski
rental program (`eq:ski`) is equivalent to its denested form (`eq:ski_star`). -/
theorem example7_skiProgram_eq_skiProgramStar {K : Type*} [KAWT K]
    (v : Valuation SkiProgVar SkiBoolVar SkiWeightVar K) :
    v.evalProg skiProgram = v.evalProg skiProgramStar := by
  simp only [Valuation.evalProg_mul, Valuation.evalProg_star, Valuation.evalProg_add,
    Valuation.evalProg_test, Valuation.evalProg_atom, Valuation.evalProg_weight]
  have hdist :
      v.evalBool skiNeq0 *
        (v.valProg .sub1 *
          (v.evalWeight (.var .one) + v.evalWeight (.var .skis) * v.valProg .endLoop)) =
      v.evalBool skiNeq0 * v.valProg .sub1 * v.evalWeight (.var .one) +
        v.evalBool skiNeq0 * v.valProg .sub1 * v.evalWeight (.var .skis) *
          v.valProg .endLoop := by
    rw [left_distrib, left_distrib, mul_assoc, mul_assoc, mul_assoc]
  rw [hdist, kstar_add_eq]

/-- **Example 7, part 2** (`main.tex:578-584, 886-920`): in any KAWT `K` where `1` is the top
element of `S^K` and equations `sub1^n {neq0} = 0` (`eq:ski_assumption1`) and
`end {neq0} = 0` (`eq:ski_assumption2`) hold under `v`, `skiProgramStar` (`eq:ski_star`) is
equivalent to the star-free program `skiProgramPlus n` (`eq:ski_plus`).
(This holds for every `KAWT`, hence in particular for every `*`-continuous KAWT.) -/
theorem example7_skiProgramStar_eq_skiProgramPlus {K : Type*} [KAWT K]
    (v : Valuation SkiProgVar SkiBoolVar SkiWeightVar K) (n : ℕ)
    (h1_top : ∀ w ∈ KAWT.weights (K := K), w ≤ 1)
    (h_sub1 : v.evalProg (.mul ((WeightedProg.atom .sub1).pow n) (.test skiNeq0)) = 0)
    (h_end : v.evalProg (.mul (.atom .endLoop) (.test skiNeq0)) = 0) :
    v.evalProg skiProgramStar = v.evalProg (skiProgramPlus n) := by
  let t : K := v.evalBool skiNeq0
  let s : K := v.valProg .sub1
  let w₁ : K := v.evalWeight (.var .one)
  let wy : K := v.evalWeight (.var .skis)
  let e : K := v.valProg .endLoop
  let p : K := v.evalProg skiRentStep
  let q : K := v.evalProg skiBuyStep
  have hp_eq : p = t * s * w₁ := by
    simp only [p, t, s, w₁, Valuation.evalProg_mul, Valuation.evalProg_test,
      Valuation.evalProg_atom, Valuation.evalProg_weight]
  have hq_eq : q = t * s * wy * e := by
    simp only [q, t, s, wy, e, Valuation.evalProg_mul, Valuation.evalProg_test,
      Valuation.evalProg_atom, Valuation.evalProg_weight]
  have ht_le : t ≤ 1 := v.evalBool_le_one skiNeq0
  have hw₁_le : w₁ ≤ 1 := h1_top w₁ (v.evalWeight_mem_weights (.var .one))
  have het : e * t = 0 := by
    simpa only [e, t, Valuation.evalProg_mul, Valuation.evalProg_atom, Valuation.evalProg_test]
      using h_end
  have hsnt : s ^ n * t = 0 := by
    simpa only [s, t, Valuation.evalProg_mul, Valuation.evalProg_pow, Valuation.evalProg_atom,
      Valuation.evalProg_test] using h_sub1
  have hqp : q * p = 0 := by
    rw [hq_eq, hp_eq]
    calc
      t * s * wy * e * (t * s * w₁)
        = t * s * wy * (e * t) * s * w₁ := by simp only [mul_assoc]
      _ = 0 := by rw [het, mul_zero, zero_mul, zero_mul]
  have hqq : q * q = 0 := by
    rw [hq_eq]
    calc
      t * s * wy * e * (t * s * wy * e)
        = t * s * wy * (e * t) * s * wy * e := by simp only [mul_assoc]
      _ = 0 := by rw [het, mul_zero, zero_mul, zero_mul, zero_mul]
  have hqp_star : q * p∗ = q := mul_kstar_of_mul_eq_zero hqp
  have hq_star : q∗ = 1 + q := kstar_of_mul_self_eq_zero hqq
  have hp_le_s : p ≤ s := by
    rw [hp_eq]
    calc
      t * s * w₁ ≤ 1 * s * 1 := mul_le_mul' (mul_le_mul_left ht_le s) hw₁_le
      _ = s := by rw [one_mul, mul_one]
  have hpow_le : ∀ k : ℕ, p ^ k ≤ s ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul' ih hp_le_s
  have hp_nilp : p ^ (n + 1) = 0 := by
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    calc
      p ^ (n + 1) = p ^ n * p := pow_succ p n
      _ = p ^ n * (t * s * w₁) := by rw [hp_eq]
      _ ≤ s ^ n * (t * s * w₁) := mul_le_mul_left (hpow_le n) _
      _ = (s ^ n * t) * s * w₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hsnt, zero_mul, zero_mul]
  have hp_star : p∗ = v.evalProg (skiRentStep.sumPow n) := by
    rw [evalProg_sumPow]
    exact kstar_eq_evalSumPow_of_pow_succ_eq_zero hp_nilp
  calc
    v.evalProg skiProgramStar
      = p∗ * (q * p∗)∗ * v.evalBool (.neg skiNeq0) := by
        rw [Valuation.evalProg_mul, Valuation.evalProg_mul, Valuation.evalProg_star,
          Valuation.evalProg_star, Valuation.evalProg_mul (p := skiBuyStep),
          Valuation.evalProg_star, Valuation.evalProg_test]
    _ = v.evalProg (skiRentStep.sumPow n) * (1 + q) * v.evalBool (.neg skiNeq0) := by
        rw [hqp_star, hq_star, hp_star]
    _ = v.evalProg (skiProgramPlus n) := by
        rw [Valuation.evalProg_mul, Valuation.evalProg_mul, Valuation.evalProg_add,
          Valuation.evalProg_test, Valuation.evalBool_one, Valuation.evalProg_test]

/-- Combined Example 7 (`main.tex:552-591`): under the hypotheses of Example 7, the original ski
rental program (`eq:ski`) equals the star-free program `skiProgramPlus n` (`eq:ski_plus`). -/
theorem example7_skiProgram_eq_skiProgramPlus {K : Type*} [KAWT K]
    (v : Valuation SkiProgVar SkiBoolVar SkiWeightVar K) (n : ℕ)
    (h1_top : ∀ w ∈ KAWT.weights (K := K), w ≤ 1)
    (h_sub1 : v.evalProg (.mul ((WeightedProg.atom .sub1).pow n) (.test skiNeq0)) = 0)
    (h_end : v.evalProg (.mul (.atom .endLoop) (.test skiNeq0)) = 0) :
    v.evalProg skiProgram = v.evalProg (skiProgramPlus n) :=
  (example7_skiProgram_eq_skiProgramStar v).trans
    (example7_skiProgramStar_eq_skiProgramPlus v n h1_top h_sub1 h_end)

/-! ### Concrete relational model (`TropicalRel (Fin (n + 1))`): joint non-vacuity & `min n y` -/

/-- The `TropicalENat`-weighted transition system over state space `Fin (n + 1)` modeling the
`n`-day ski rental problem with purchase price `y : ℕ` (`main.tex:166-184, 569`). -/
@[expose] def skiRentalTS (n y : ℕ) :
    TransitionSystem.{0} SkiProgVar SkiBoolVar SkiWeightVar TropicalENat where
  State := Fin (n + 1)
  nonempty := ⟨0⟩
  progRel
    | .sub1 => {p | p.1.val = p.2.val + 1}
    | .endLoop => {p | p.2.val = 0}
  boolSet
    | .neq0 => {s | 0 < s.val}
  weightVal
    | .one => TropicalENat.ofNat 1
    | .skis => TropicalENat.ofNat y

/-- Valuation induced by `skiRentalTS n y` in the `*`-continuous KAWT
`TropicalRel (Fin (n + 1))`. -/
noncomputable def skiRentalRelVal (n y : ℕ) :
    Valuation SkiProgVar SkiBoolVar SkiWeightVar (TropicalRel (Fin (n + 1))) :=
  (skiRentalTS n y).toValuation

private theorem skiRentalRelVal_sub1 (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).valProg .sub1 (i, j) =
      if i.val = j.val + 1 then 1 else 0 := by
  have h := (skiRentalTS n y).toValuation_valProg_apply .sub1 i j
  change (skiRentalTS n y).toValuation.valProg .sub1 (i, j) = _
  rw [h]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

private theorem skiRentalRelVal_endLoop (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).valProg .endLoop (i, j) =
      if j.val = 0 then 1 else 0 := by
  have h := (skiRentalTS n y).toValuation_valProg_apply .endLoop i j
  change (skiRentalTS n y).toValuation.valProg .endLoop (i, j) = _
  rw [h]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

private theorem skiRentalRelVal_neq0 (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).evalBool skiNeq0 (i, j) =
      if i = j ∧ 0 < i.val then 1 else 0 := by
  rw [Valuation.evalBool_var]
  have h := (skiRentalTS n y).toValuation_valBool_apply .neq0 i j
  change ((skiRentalTS n y).toValuation.valBool .neq0).1 (i, j) = _
  rw [h]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

private theorem skiRentalRelVal_weight (n y : ℕ) (w : SkiWeightVar) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).evalWeight (.var w) (i, j) =
      if i = j then (skiRentalTS n y).weightVal w else 0 := by
  rw [Valuation.evalWeight_var]
  have h := (skiRentalTS n y).toValuation_valWeight_apply w i j
  change ((skiRentalTS n y).toValuation.valWeight w).1 (i, j) = _
  rw [h]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

private theorem skiRentalRelVal_sub1_pow (n y k : ℕ) (i j : Fin (n + 1)) :
    ((skiRentalRelVal n y).valProg .sub1 ^ k) (i, j) =
      if i.val = j.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, RelWeightedKA.one_apply_eq]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, RelWeightedKA.mul_apply_eq]
    by_cases h : i.val = j.val + (k + 1)
    · have hu_lt : j.val + 1 < n + 1 := by omega
      let u : Fin (n + 1) := ⟨j.val + 1, hu_lt⟩
      simp only [h, ↓reduceIte]
      apply le_antisymm (TropicalENat.le_one _)
      refine le_iSup_of_le u ?_
      rw [ih i u, skiRentalRelVal_sub1]
      have hiu : i.val = u.val + k := by dsimp only [u]; omega
      have huj : u.val = j.val + 1 := rfl
      simp [hiu, huj]
    · simp only [h, ↓reduceIte]
      apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
      refine iSup_le fun u ↦ ?_
      rw [ih i u, skiRentalRelVal_sub1]
      by_cases hiu : i.val = u.val + k
      · have hnot : u.val ≠ j.val + 1 := fun huj ↦ h (by omega)
        simp [hiu, hnot]
      · simp [hiu]

/-- Unconditional joint non-vacuity witness for Example 7 (`main.tex:578-584, 886`): for every
`n, y : ℕ`, the non-degenerate `*`-continuous KAWT `TropicalRel (Fin (n + 1))` with valuation
`skiRentalRelVal n y` simultaneously satisfies all three hypotheses of
`example7_skiProgramStar_eq_skiProgramPlus`. -/
theorem skiRental_example7_nonvacuous (n y : ℕ) :
    (∀ w ∈ KAWT.weights (K := TropicalRel (Fin (n + 1))), w ≤ 1) ∧
    (skiRentalRelVal n y).evalProg (.mul ((WeightedProg.atom .sub1).pow n) (.test skiNeq0)) = 0 ∧
    (skiRentalRelVal n y).evalProg (.mul (.atom .endLoop) (.test skiNeq0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw p
    rw [PartialSemigroupFun.mem_weights_iff] at hw
    by_cases hp : p ∈ (cartPartialSemigroup (Fin (n + 1))).I
    · rw [PartialSemigroupFun.one_apply_of_mem hp]
      exact TropicalENat.le_one _
    · rw [hw.1 p hp, PartialSemigroupFun.one_apply_of_notMem hp]
  · rw [Valuation.evalProg_mul, Valuation.evalProg_pow, Valuation.evalProg_atom,
      Valuation.evalProg_test]
    apply PartialSemigroupFun.ext
    intro p
    rw [PartialSemigroupFun.zero_apply]
    rcases p with ⟨i, j⟩
    rw [RelWeightedKA.mul_apply_eq]
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun u ↦ ?_
    rw [skiRentalRelVal_sub1_pow, skiRentalRelVal_neq0]
    by_cases hiu : i.val = u.val + n
    · have hu0 : u.val = 0 := by have := i.isLt; omega
      simp [hiu, hu0]
    · simp [hiu]
  · rw [Valuation.evalProg_mul, Valuation.evalProg_atom, Valuation.evalProg_test]
    apply PartialSemigroupFun.ext
    intro p
    rw [PartialSemigroupFun.zero_apply]
    rcases p with ⟨i, j⟩
    rw [RelWeightedKA.mul_apply_eq]
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun u ↦ ?_
    rw [skiRentalRelVal_endLoop, skiRentalRelVal_neq0]
    by_cases hu0 : u.val = 0
    · simp [hu0]
    · simp [hu0]

private theorem skiRentalRelVal_neq0_sub1 (n y : ℕ) (i j : Fin (n + 1)) :
    ((skiRentalRelVal n y).evalBool skiNeq0 *
      (skiRentalRelVal n y).valProg .sub1) (i, j) =
      if i.val = j.val + 1 then 1 else 0 := by
  rw [RelWeightedKA.mul_apply_eq]
  by_cases hij : i.val = j.val + 1
  · simp only [hij, ↓reduceIte]
    apply le_antisymm (TropicalENat.le_one _)
    refine le_iSup_of_le i ?_
    rw [skiRentalRelVal_neq0, skiRentalRelVal_sub1]
    simp [hij]
  · simp only [hij, ↓reduceIte]
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun u ↦ ?_
    rw [skiRentalRelVal_neq0, skiRentalRelVal_sub1]
    by_cases hiu : i = u ∧ 0 < i.val
    · have hnot : u.val ≠ j.val + 1 := fun hs ↦ hij (hiu.1 ▸ hs)
      simp only [hiu, hnot, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hiu, ↓reduceIte, zero_mul, le_rfl]

private theorem skiRentalRelVal_rent_apply (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).evalProg skiRentStep (i, j) =
      if i.val = j.val + 1 then TropicalENat.ofNat 1 else 0 := by
  simp only [Valuation.evalProg_mul, Valuation.evalProg_test,
    Valuation.evalProg_atom, Valuation.evalProg_weight]
  rw [RelWeightedKA.mul_apply_eq]
  apply le_antisymm
  · refine iSup_le fun u ↦ ?_
    rw [skiRentalRelVal_neq0_sub1, skiRentalRelVal_weight]
    by_cases huj : u = j
    · subst huj
      by_cases hij : i.val = u.val + 1 <;> simp [hij, skiRentalTS]
    · simp [huj]
  · by_cases hij : i.val = j.val + 1
    · simp only [hij, ↓reduceIte]
      refine le_iSup_of_le j ?_
      rw [skiRentalRelVal_neq0_sub1, skiRentalRelVal_weight]
      simp [hij, skiRentalTS]
    · simp only [hij, ↓reduceIte, ← idemSemiring_bot_eq_zero]
      exact bot_le

private theorem skiRentalRelVal_rent_pow (n y k : ℕ) (i j : Fin (n + 1)) :
    ((skiRentalRelVal n y).evalProg skiRentStep ^ k) (i, j) =
      if i.val = j.val + k then TropicalENat.ofNat k else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, RelWeightedKA.one_apply_eq, TropicalENat.ofNat_zero]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, RelWeightedKA.mul_apply_eq]
    by_cases h : i.val = j.val + (k + 1)
    · have hu_lt : j.val + 1 < n + 1 := by omega
      let u : Fin (n + 1) := ⟨j.val + 1, hu_lt⟩
      simp only [h, ↓reduceIte]
      apply le_antisymm
      · refine iSup_le fun w ↦ ?_
        rw [ih i w, skiRentalRelVal_rent_apply]
        by_cases h1 : i.val = w.val + k <;> by_cases h2 : w.val = j.val + 1
        · simp [h1, h2]
        · simp [h1, h2, ← idemSemiring_bot_eq_zero]
        · simp [h1, ← idemSemiring_bot_eq_zero]
        · simp [h1, ← idemSemiring_bot_eq_zero]
      · refine le_iSup_of_le u ?_
        rw [ih i u, skiRentalRelVal_rent_apply]
        have h1 : i.val = u.val + k := by dsimp only [u]; omega
        have h2 : u.val = j.val + 1 := rfl
        simp [h1, h2]
    · simp only [h, ↓reduceIte]
      apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
      refine iSup_le fun w ↦ ?_
      rw [ih i w, skiRentalRelVal_rent_apply]
      by_cases h1 : i.val = w.val + k
      · have h2 : w.val ≠ j.val + 1 := fun hw ↦ h (by omega)
        simp [h1, h2]
      · simp [h1]

private theorem skiRentalRelVal_buy_apply (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).evalProg skiBuyStep (i, j) =
      if 0 < i.val ∧ j.val = 0 then TropicalENat.ofNat y else 0 := by
  simp only [Valuation.evalProg_mul, Valuation.evalProg_test,
    Valuation.evalProg_atom, Valuation.evalProg_weight]
  have hmid : ∀ a b : Fin (n + 1),
      (((skiRentalRelVal n y).evalBool skiNeq0 * (skiRentalRelVal n y).valProg .sub1) *
        (skiRentalRelVal n y).evalWeight (.var .skis)) (a, b) =
        if a.val = b.val + 1 then TropicalENat.ofNat y else 0 := by
    intro a b
    rw [RelWeightedKA.mul_apply_eq]
    apply le_antisymm
    · refine iSup_le fun u ↦ ?_
      rw [skiRentalRelVal_neq0_sub1, skiRentalRelVal_weight]
      by_cases hub : u = b
      · subst hub
        by_cases hab : a.val = u.val + 1 <;> simp [hab, skiRentalTS]
      · simp [hub]
    · by_cases hab : a.val = b.val + 1
      · simp only [hab, ↓reduceIte]
        refine le_iSup_of_le b ?_
        rw [skiRentalRelVal_neq0_sub1, skiRentalRelVal_weight]
        simp [hab, skiRentalTS]
      · simp only [hab, ↓reduceIte, ← idemSemiring_bot_eq_zero]
        exact bot_le
  rw [RelWeightedKA.mul_apply_eq]
  by_cases h : 0 < i.val ∧ j.val = 0
  · let u : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    simp only [h, and_self, ↓reduceIte]
    apply le_antisymm
    · refine iSup_le fun w ↦ ?_
      rw [hmid i w, skiRentalRelVal_endLoop]
      by_cases h1 : i.val = w.val + 1
      · simp [h1, h.2]
      · simp [h1, ← idemSemiring_bot_eq_zero]
    · refine le_iSup_of_le u ?_
      rw [hmid i u, skiRentalRelVal_endLoop]
      have h1 : i.val = u.val + 1 := by dsimp only [u]; omega
      simp [h1, h.2]
  · simp only [h, ↓reduceIte]
    apply le_antisymm _ (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)
    refine iSup_le fun w ↦ ?_
    rw [hmid i w, skiRentalRelVal_endLoop]
    by_cases h1 : i.val = w.val + 1
    · have hj : j.val ≠ 0 := fun hj' ↦ h ⟨by omega, hj'⟩
      simp [h1, hj]
    · simp [h1]

private theorem skiRentalRelVal_sumPow_apply (n y k : ℕ) (i j : Fin (n + 1)) :
    (evalSumPow ((skiRentalRelVal n y).evalProg skiRentStep) k) (i, j) =
      if j.val ≤ i.val ∧ i.val - j.val ≤ k then TropicalENat.ofNat (i.val - j.val) else 0 := by
  induction k with
  | zero =>
    rw [evalSumPow_zero, RelWeightedKA.one_apply_eq]
    by_cases h : i = j
    · subst h; simp
    · have hnot : ¬ (j.val ≤ i.val ∧ i.val - j.val ≤ 0) := by
        intro hc; exact h (Fin.ext (by omega))
      simp only [h, hnot, ↓reduceIte]
  | succ k ih =>
    rw [evalSumPow_succ, RelWeightedKA.add_apply_eq, ih, skiRentalRelVal_rent_pow]
    by_cases h1 : j.val ≤ i.val ∧ i.val - j.val ≤ k
    · have h2 : i.val ≠ j.val + (k + 1) := by omega
      have h3 : j.val ≤ i.val ∧ i.val - j.val ≤ k + 1 := ⟨h1.1, by omega⟩
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
    · by_cases h2 : i.val = j.val + (k + 1)
      · have h3 : j.val ≤ i.val ∧ i.val - j.val ≤ k + 1 := ⟨by omega, by omega⟩
        have hsub : i.val - j.val = k + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd h3 hc), hsub, zero_add]
      · have h3 : ¬ (j.val ≤ i.val ∧ i.val - j.val ≤ k + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, zero_add]

private theorem skiRentalRelVal_negNeq0_apply (n y : ℕ) (i j : Fin (n + 1)) :
    (skiRentalRelVal n y).evalBool (.neg skiNeq0) (i, j) =
      if i = j ∧ i.val = 0 then 1 else 0 := by
  rw [Valuation.evalBool_neg, Valuation.evalBoolSub_var, RelWeightedKA.compl_apply_eq]
  have hv : ((skiRentalRelVal n y).valBool .neq0 : TropicalRel (Fin (n + 1))) (i, j) =
      if i = j ∧ 0 < i.val then 1 else 0 := by
    have := skiRentalRelVal_neq0 n y i j
    rwa [Valuation.evalBool_var] at this
  rw [hv]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i.val = 0
    · simp [h0]
    · have hpos : i = i ∧ 0 < i.val := ⟨rfl, by omega⟩
      simp [h0, hpos]
  · simp [hij]

/-- Exact relational optimal-weight theorem for the ski rental program (`main.tex:614-618`):
in `TropicalRel (Fin (n + 1))`, running `skiProgram` from initial day count `n` to halting state
`0` has exact tropical weight `min n y`, and running from `0` to `0` has weight `0` (`1` in
`TropicalENat`). -/
theorem skiRental_relational_optimal_weight (n y : ℕ) :
    ((skiRentalTS n y).evalProg skiProgram) (Fin.last n, (0 : Fin (n + 1))) =
      TropicalENat.ofNat (min n y) ∧
    ((skiRentalTS n y).evalProg skiProgram) ((0 : Fin (n + 1)), (0 : Fin (n + 1))) = 1 := by
  have hnv := skiRental_example7_nonvacuous n y
  have heq : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((skiRentalTS n y).evalProg skiProgram) p =
        ((skiRentalRelVal n y).evalProg (skiProgramPlus n)) p := fun p ↦ by
    have h : (skiRentalTS n y).evalProg skiProgram =
        (skiRentalRelVal n y).evalProg (skiProgramPlus n) := by
      rw [TransitionSystem.evalProg_eq_toValuation]
      exact example7_skiProgram_eq_skiProgramPlus (skiRentalRelVal n y) n hnv.1 hnv.2.1 hnv.2.2
    exact congrArg (fun f : TropicalRel (Fin (n + 1)) ↦ f p) h
  have heval : ∀ a : Fin (n + 1),
      (skiRentalRelVal n y).evalProg (skiProgramPlus n) (a, 0) =
        ⨆ u : Fin (n + 1),
          (if u.val ≤ a.val then TropicalENat.ofNat (a.val - u.val) else 0) *
            ((if u.val = 0 then (1 : TropicalENat) else 0) +
              (if 0 < u.val then TropicalENat.ofNat y else 0)) := by
    intro a
    rw [Valuation.evalProg_mul, Valuation.evalProg_mul, Valuation.evalProg_add,
      Valuation.evalProg_test, Valuation.evalBool_one, Valuation.evalProg_test]
    rw [mul_assoc, RelWeightedKA.mul_apply_eq]
    congr 1
    funext u
    rw [evalProg_sumPow, skiRentalRelVal_sumPow_apply]
    have hle_n : ∀ _ : u.val ≤ a.val, a.val - u.val ≤ n := fun _ ↦ by
      have := a.isLt; omega
    have hleft : (if u.val ≤ a.val ∧ a.val - u.val ≤ n then
        TropicalENat.ofNat (a.val - u.val) else 0) =
        if u.val ≤ a.val then TropicalENat.ofNat (a.val - u.val) else 0 := by
      by_cases h : u.val ≤ a.val
      · simp [h, hle_n h]
      · simp [h]
    rw [hleft]
    congr 1
    have hzero : (1 + (skiRentalRelVal n y).evalProg skiBuyStep) (u, 0) *
        (skiRentalRelVal n y).evalBool (.neg skiNeq0) (0, 0) =
        (if u.val = 0 then (1 : TropicalENat) else 0) +
          (if 0 < u.val then TropicalENat.ofNat y else 0) := by
      rw [RelWeightedKA.add_apply_eq, RelWeightedKA.one_apply_eq,
        skiRentalRelVal_buy_apply, skiRentalRelVal_negNeq0_apply]
      simp only [Fin.val_zero, and_self, ↓reduceIte, mul_one, and_true]
      by_cases hu0 : u.val = 0
      · have hu_eq : u = 0 := Fin.ext hu0
        simp [hu_eq]
      · have hu_pos : 0 < u.val := by omega
        have hu_ne : u ≠ 0 := fun h ↦ hu0 (congrArg Fin.val h)
        simp [hu0, hu_pos, hu_ne]
    rw [RelWeightedKA.mul_apply_eq]
    apply le_antisymm
    · refine iSup_le fun w ↦ ?_
      by_cases hw : w = 0
      · subst hw; exact hzero.le
      · rw [skiRentalRelVal_negNeq0_apply]
        have hnot : ¬ (w = 0 ∧ w.val = 0) := fun hc ↦ hw hc.1
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), mul_zero, ← idemSemiring_bot_eq_zero]
        exact bot_le
    · exact le_iSup_of_le 0 hzero.ge
  refine ⟨(heq (Fin.last n, 0)).trans ?_, (heq (0, 0)).trans ?_⟩
  · rw [heval (Fin.last n)]
    cases n with
    | zero =>
      apply le_antisymm
      · refine iSup_le fun u ↦ ?_
        have hu : u = 0 := Fin.eq_zero u
        subst hu; simp
      · refine le_iSup_of_le 0 ?_
        simp
    | succ m =>
      apply le_antisymm
      · refine iSup_le fun u ↦ ?_
        have hle : u.val ≤ m + 1 := Nat.le_of_lt_succ u.isLt
        simp only [Fin.val_last, hle, ↓reduceIte]
        by_cases hu0 : u.val = 0
        · simp only [hu0, Nat.lt_irrefl, ↓reduceIte, add_zero, mul_one, Nat.sub_zero]
          rw [TropicalENat.le_iff, TropicalENat.ofNat_val, TropicalENat.ofNat_val, Nat.cast_le]
          exact Nat.min_le_left _ _
        · have hpos : 0 < u.val := by omega
          simp only [hu0, hpos, ↓reduceIte, zero_add, TropicalENat.ofNat_add]
          rw [TropicalENat.le_iff, TropicalENat.ofNat_val, TropicalENat.ofNat_val, Nat.cast_le]
          exact (Nat.min_le_right _ _).trans (Nat.le_add_left _ _)
      · rw [← TropicalENat.ofNat_min]
        refine add_le ?_ ?_
        · refine le_iSup_of_le 0 ?_
          simp [Fin.val_last]
        · refine le_iSup_of_le (Fin.last (m + 1)) ?_
          simp [Fin.val_last]
  · rw [heval 0]
    apply le_antisymm
    · refine iSup_le fun u ↦ ?_
      by_cases hu : u.val ≤ 0
      · have hu0 : u.val = 0 := Nat.eq_zero_of_le_zero hu
        simp [hu0]
      · simp [hu, ← idemSemiring_bot_eq_zero]
    · refine le_iSup_of_le 0 ?_
      simp

/-! ### Example 8: Canonical valuation and optimal-weight analysis in `GT` (`main.tex:594-619`) -/

/-- The positive atom `{neq0}` over `SkiBoolVar` (`main.tex:595`). -/
def skiAtomPos : Atom SkiBoolVar := fun _ ↦ true

/-- The negative atom `{¬neq0}` over `SkiBoolVar` (`main.tex:595`). -/
def skiAtomNeg : Atom SkiBoolVar := fun _ ↦ false

theorem skiAtom_eq_pos_or_neg (a : Atom SkiBoolVar) : a = skiAtomPos ∨ a = skiAtomNeg := by
  cases h : a .neq0
  · right; funext b; cases b; exact h
  · left; funext b; cases b; exact h

theorem skiAtomPos_ne_neg : skiAtomPos ≠ skiAtomNeg := by
  intro h
  have := congrFun h .neq0
  exact Bool.noConfusion this

/-- Canonical valuation in `GT SkiBoolVar SkiProgVar` for Example 8 (`main.tex:595`), assigning
`v(one) = {A(1)}` and `v(skis) = {A(y)}`. -/
def skiGTValuation (y : ℕ) :
    Valuation SkiProgVar SkiBoolVar SkiWeightVar (GT SkiBoolVar SkiProgVar) :=
  canonicalValuation fun
    | .one => ⟨GT.ofWeightNat 1, GT.ofWeightNat_mem_weights 1⟩
    | .skis => ⟨GT.ofWeightNat y, GT.ofWeightNat_mem_weights y⟩

theorem skiGTValuation_isCanonical (y : ℕ) : IsCanonicalValuation (skiGTValuation y) :=
  canonicalValuation_isCanonical _

/-- Guarded string `({neq0} sub1)^{j+1} b` (with `j` intermediate `{neq0}` atoms and final atom
`b`), used to express the traces of Example 8 (`main.tex:599-605`). -/
def skiRentTrace (j : ℕ) (b : Atom SkiBoolVar) : GuardedString SkiBoolVar SkiProgVar :=
  ⟨skiAtomPos, List.replicate j (.sub1, skiAtomPos) ++ [(.sub1, b)]⟩

/-- Guarded string `({neq0} sub1)^k {neq0} sub1 b end {¬neq0}` (for `k` rent steps followed by a
buy step with intermediate atom `b`), matching `main.tex:597-605`. -/
def skiBuyTrace (k : ℕ) (b : Atom SkiBoolVar) : GuardedString SkiBoolVar SkiProgVar :=
  ⟨skiAtomPos, List.replicate k (.sub1, skiAtomPos) ++ [(.sub1, b), (.endLoop, skiAtomNeg)]⟩

@[simp]
theorem skiRentTrace_head (j : ℕ) (b : Atom SkiBoolVar) :
    (skiRentTrace j b).head = skiAtomPos := by rfl

@[simp]
theorem skiRentTrace_tail (j : ℕ) (b : Atom SkiBoolVar) :
    (skiRentTrace j b).tail = List.replicate j (.sub1, skiAtomPos) ++ [(.sub1, b)] := by rfl

@[simp]
theorem skiRentTrace_last (j : ℕ) (b : Atom SkiBoolVar) :
    (skiRentTrace j b).last = b := by
  induction j generalizing b with
  | zero =>
    have heq : skiRentTrace 0 b = GuardedString.singleStep skiAtomPos .sub1 b := by
      apply GuardedString.ext <;> simp [skiRentTrace_tail]
    rw [heq, GuardedString.singleStep_last]
  | succ j ih =>
    have hmul : GuardedString.coalescedMul (skiRentTrace j skiAtomPos)
        (GuardedString.singleStep skiAtomPos .sub1 b) = skiRentTrace (j + 1) b := by
      apply GuardedString.ext <;> simp [skiRentTrace_tail, List.replicate_succ']
    rw [← hmul, GuardedString.coalescedMul_last (by simp [ih]), GuardedString.singleStep_last]

@[simp]
theorem skiBuyTrace_head (k : ℕ) (b : Atom SkiBoolVar) :
    (skiBuyTrace k b).head = skiAtomPos := by rfl

@[simp]
theorem skiBuyTrace_tail (k : ℕ) (b : Atom SkiBoolVar) :
    (skiBuyTrace k b).tail =
      List.replicate k (.sub1, skiAtomPos) ++ [(.sub1, b), (.endLoop, skiAtomNeg)] := by rfl

@[simp]
theorem skiBuyTrace_last (k : ℕ) (b : Atom SkiBoolVar) :
    (skiBuyTrace k b).last = skiAtomNeg := by
  have hmul : GuardedString.coalescedMul (skiRentTrace k b)
      (GuardedString.singleStep b .endLoop skiAtomNeg) = skiBuyTrace k b := by
    apply GuardedString.ext <;> simp [skiRentTrace, skiBuyTrace]
  rw [← hmul, GuardedString.coalescedMul_last (by simp), GuardedString.singleStep_last]

private theorem skiRentTrace_tail_length (j : ℕ) (b : Atom SkiBoolVar) :
    (skiRentTrace j b).tail.length = j + 1 := by
  simp [skiRentTrace_tail]

private theorem skiBuyTrace_tail_length (k : ℕ) (b : Atom SkiBoolVar) :
    (skiBuyTrace k b).tail.length = k + 2 := by
  simp [skiBuyTrace_tail]

private theorem skiRentTrace_ne_ofAtom_neg (j : ℕ) :
    skiRentTrace j skiAtomNeg ≠ GuardedString.ofAtom skiAtomNeg := by
  intro h
  have := congrArg (fun s ↦ s.tail.length) h
  simp [skiRentTrace_tail] at this

private theorem skiBuyTrace_ne_ofAtom_neg (k : ℕ) (b : Atom SkiBoolVar) :
    skiBuyTrace k b ≠ GuardedString.ofAtom skiAtomNeg := by
  intro h
  have := congrArg (fun s ↦ s.tail.length) h
  simp [skiBuyTrace_tail] at this

private theorem skiRentTrace_ne_skiBuyTrace (j k : ℕ) (b : Atom SkiBoolVar) :
    skiRentTrace j skiAtomNeg ≠ skiBuyTrace k b := by
  intro h
  have ht := congrArg (fun s ↦ s.tail.getLast?) h
  simp [skiRentTrace_tail, skiBuyTrace_tail] at ht

private theorem skiRentTrace_inj {j₁ j₂ : ℕ} {b₁ b₂ : Atom SkiBoolVar}
    (h : skiRentTrace j₁ b₁ = skiRentTrace j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hlen : j₁ + 1 = j₂ + 1 := by
    simpa [skiRentTrace_tail_length] using congrArg (fun s ↦ s.tail.length) h
  have hj : j₁ = j₂ := Nat.succ.inj hlen
  have hlast : b₁ = b₂ := by
    simpa [skiRentTrace_last] using congrArg GuardedString.last h
  exact ⟨hj, hlast⟩

private theorem skiBuyTrace_inj {k₁ k₂ : ℕ} {b₁ b₂ : Atom SkiBoolVar}
    (h : skiBuyTrace k₁ b₁ = skiBuyTrace k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ := by
  have hlen : k₁ + 2 = k₂ + 2 := by
    simpa [skiBuyTrace_tail_length] using congrArg (fun s ↦ s.tail.length) h
  have hk : k₁ = k₂ := by omega
  subst hk
  have ht : List.replicate k₁ (SkiProgVar.sub1, skiAtomPos) ++
        [(SkiProgVar.sub1, b₁), (SkiProgVar.endLoop, skiAtomNeg)] =
      List.replicate k₁ (SkiProgVar.sub1, skiAtomPos) ++
        [(SkiProgVar.sub1, b₂), (SkiProgVar.endLoop, skiAtomNeg)] := by
    simpa [skiBuyTrace_tail] using congrArg GuardedString.tail h
  have h2 := List.append_cancel_left ht
  have hb : (SkiProgVar.sub1, b₁) = (SkiProgVar.sub1, b₂) := List.head_eq_of_cons_eq h2
  exact ⟨rfl, congrArg Prod.snd hb⟩

private theorem mulEq_ofAtom_left {A : Type u} {T : Type v} (a : Atom A)
    (s : GuardedString A T) (h : a = s.head) :
    (guardedPartialSemigroup A T).MulEq (GuardedString.ofAtom a) s s := by
  refine ⟨by change (GuardedString.ofAtom a).last = s.head; simp [h], ?_⟩
  change GuardedString.coalescedMul (GuardedString.ofAtom a) s = s
  apply GuardedString.ext <;> simp [h]

private theorem mulEq_ofAtom_right {A : Type u} {T : Type v} (s : GuardedString A T)
    (a : Atom A) (h : s.last = a) :
    (guardedPartialSemigroup A T).MulEq s (GuardedString.ofAtom a) s := by
  refine ⟨by change s.last = (GuardedString.ofAtom a).head; simp [h], ?_⟩
  change GuardedString.coalescedMul s (GuardedString.ofAtom a) = s
  apply GuardedString.ext <;> simp

private theorem eq_of_mulEq_ofAtom_left {A : Type u} {T : Type v} {a : Atom A}
    {s u : GuardedString A T}
    (h : (guardedPartialSemigroup A T).MulEq (GuardedString.ofAtom a) s u) :
    a = s.head ∧ u = s := by
  have hhead : a = s.head := by
    have hd : (GuardedString.ofAtom a).last = s.head := h.1
    simpa using hd
  have hu : u = s := by
    have hm : GuardedString.coalescedMul (GuardedString.ofAtom a) s = u := h.2
    rw [← hm]
    apply GuardedString.ext <;> simp [hhead]
  exact ⟨hhead, hu⟩

private theorem eq_of_mulEq_ofAtom_right {A : Type u} {T : Type v} {s u : GuardedString A T}
    {a : Atom A} (h : (guardedPartialSemigroup A T).MulEq s (GuardedString.ofAtom a) u) :
    s.last = a ∧ u = s := by
  have hlast : s.last = a := by
    have hd : s.last = (GuardedString.ofAtom a).head := h.1
    simpa using hd
  have hu : u = s := by
    have hm : GuardedString.coalescedMul s (GuardedString.ofAtom a) = u := h.2
    rw [← hm]
    apply GuardedString.ext <;> simp
  exact ⟨hlast, hu⟩

private theorem skiGT_evalBool_neq0 (y : ℕ) :
    (skiGTValuation y).evalBool skiNeq0 = GT.ofAtomSet {skiAtomPos} := by
  rw [Valuation.evalBool_var, skiGTValuation, canonicalValuation_valBool]
  apply GT.ext
  ext ⟨s, m⟩
  rw [GT.mem_ofAtomSet, GT.mem_ofAtomSet]
  constructor
  · rintro ⟨a, ha, hs, hm⟩
    have ha_pos : a = skiAtomPos := by funext b; cases b; exact ha
    exact ⟨skiAtomPos, rfl, ha_pos ▸ hs, hm⟩
  · rintro ⟨a, ha, hs, hm⟩
    have ha_eq : a = skiAtomPos := ha
    exact ⟨skiAtomPos, rfl, ha_eq ▸ hs, hm⟩

private theorem skiGT_evalBool_neg_neq0 (y : ℕ) :
    (skiGTValuation y).evalBool (.neg skiNeq0) = GT.ofAtomSet {skiAtomNeg} := by
  rw [Valuation.evalBool_neg, Valuation.evalBoolSub_var]
  apply GT.ext
  ext ⟨s, m⟩
  rw [GT.compl_mem_iff, GT.mem_ofAtomSet]
  have hv : ((skiGTValuation y).valBool .neq0 : GT SkiBoolVar SkiProgVar) =
      GT.ofAtomSet {skiAtomPos} := by
    simpa [Valuation.evalBool_var] using skiGT_evalBool_neq0 y
  rw [hv, GT.mem_ofAtomSet]
  constructor
  · rintro ⟨hsI, rfl, hnot⟩
    obtain ⟨a, rfl⟩ := (GuardedString.isAtom_iff s).mp hsI
    rcases skiAtom_eq_pos_or_neg a with rfl | rfl
    · exact absurd ⟨skiAtomPos, rfl, rfl, rfl⟩ hnot
    · exact ⟨skiAtomNeg, rfl, rfl, rfl⟩
  · rintro ⟨a, ha, rfl, rfl⟩
    have ha_eq : a = skiAtomNeg := ha
    subst ha_eq
    refine ⟨(GuardedString.isAtom_iff _).mpr ⟨_, rfl⟩, rfl, ?_⟩
    rintro ⟨b, hb, hs, _⟩
    have hb_eq : b = skiAtomPos := hb
    exact skiAtomPos_ne_neg ((GuardedString.ofAtom_injective hs).trans hb_eq).symm

private theorem skiGT_neq0_sub1_mem_iff (y : ℕ)
    (u : GuardedString SkiBoolVar SkiProgVar) (k : ℕ) :
    (u, k) ∈ ((skiGTValuation y).evalBool skiNeq0 * (skiGTValuation y).valProg .sub1).carrier ↔
      (∃ b : Atom SkiBoolVar, u = skiRentTrace 0 b) ∧ k = 0 := by
  rw [GT.mul_carrier, mem_unambClosure, mem_wgsProd, skiGT_evalBool_neq0, skiGTValuation,
    canonicalValuation_valProg]
  constructor
  · rintro ⟨⟨t, kt, v, kv, ht, hv, htv, hktv⟩, _⟩
    rw [GT.mem_ofAtomSet] at ht
    rcases ht with ⟨a, ha, rfl, rfl⟩
    have ha_eq : a = skiAtomPos := ha
    subst ha_eq
    rw [GT.mem_ofProgAtom] at hv
    rcases hv with ⟨⟨a', b, rfl⟩, rfl⟩
    obtain ⟨ha', rfl⟩ := eq_of_mulEq_ofAtom_left htv
    simp only [GuardedString.singleStep_head] at ha'
    subst ha'
    have hu : GuardedString.singleStep skiAtomPos .sub1 b = skiRentTrace 0 b := by
      apply GuardedString.ext <;> simp [skiRentTrace_tail]
    exact ⟨⟨b, hu⟩, hktv.symm⟩
  · rintro ⟨⟨b, rfl⟩, rfl⟩
    have heq : skiRentTrace 0 b = GuardedString.singleStep skiAtomPos .sub1 b := by
      apply GuardedString.ext <;> simp [skiRentTrace_tail]
    rw [heq]
    refine ⟨⟨GuardedString.ofAtom skiAtomPos, 0, GuardedString.singleStep skiAtomPos .sub1 b, 0,
      (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomPos, rfl, rfl, rfl⟩,
      (GT.mem_ofProgAtom _ _ _).mpr ⟨⟨skiAtomPos, b, rfl⟩, rfl⟩,
      mulEq_ofAtom_left _ _ (by simp), rfl⟩, fun _ _ ↦ Nat.zero_le _⟩

private theorem skiGT_neq0_sub1_weight_mem_iff (y c : ℕ)
    (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ (((skiGTValuation y).evalBool skiNeq0 * (skiGTValuation y).valProg .sub1) *
      GT.ofWeightNat c).carrier ↔ (∃ b : Atom SkiBoolVar, s = skiRentTrace 0 b) ∧ m = c := by
  rw [GT.mul_carrier, mem_unambClosure, mem_wgsProd]
  constructor
  · rintro ⟨⟨t, kt, v, kv, ht, hv, htv, hktv⟩, _⟩
    obtain ⟨⟨b, rfl⟩, rfl⟩ := (skiGT_neq0_sub1_mem_iff y t kt).mp ht
    obtain ⟨hvI, hkv⟩ := (GT.mem_ofWeightNat _ _ _).mp hv
    subst kv
    obtain ⟨a, rfl⟩ := (GuardedString.isAtom_iff v).mp hvI
    obtain ⟨_, rfl⟩ := eq_of_mulEq_ofAtom_right htv
    exact ⟨⟨b, rfl⟩, (zero_add c).symm.trans hktv |>.symm⟩
  · rintro ⟨⟨b, rfl⟩, hmc⟩
    subst m
    refine ⟨⟨skiRentTrace 0 b, 0, GuardedString.ofAtom b, c,
      (skiGT_neq0_sub1_mem_iff y _ _).mpr ⟨⟨b, rfl⟩, rfl⟩,
      (GT.mem_ofWeightNat _ _ _).mpr ⟨(GuardedString.isAtom_iff _).mpr ⟨b, rfl⟩, rfl⟩,
      mulEq_ofAtom_right _ _ (by simp), zero_add c⟩, ?_⟩
    intro m' hm'
    rw [mem_wgsProd] at hm'
    rcases hm' with ⟨t', kt', v', kv', ht', hv', _, hm'⟩
    obtain ⟨_, rfl⟩ := (skiGT_neq0_sub1_mem_iff y t' kt').mp ht'
    obtain ⟨_, hkv'⟩ := (GT.mem_ofWeightNat _ _ _).mp hv'
    omega

private theorem skiGT_rentStep_mem_iff (y : ℕ) (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ ((skiGTValuation y).evalProg skiRentStep).carrier ↔
      (∃ b : Atom SkiBoolVar, s = skiRentTrace 0 b) ∧ m = 1 := by
  simp only [Valuation.evalProg_mul, Valuation.evalProg_test,
    Valuation.evalProg_atom, Valuation.evalProg_weight, Valuation.evalWeight_var]
  have hw : ((skiGTValuation y).valWeight .one : GT SkiBoolVar SkiProgVar) = GT.ofWeightNat 1 := by
    rw [skiGTValuation, canonicalValuation_valWeight]
  rw [hw]
  exact skiGT_neq0_sub1_weight_mem_iff y 1 s m

private theorem skiGT_rentStep_pow_succ_mem_iff (y j : ℕ)
    (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ (((skiGTValuation y).evalProg skiRentStep) ^ (j + 1)).carrier ↔
      (∃ b : Atom SkiBoolVar, s = skiRentTrace j b) ∧ m = j + 1 := by
  induction j generalizing s m with
  | zero =>
    rw [pow_one]
    exact skiGT_rentStep_mem_iff y s m
  | succ j ih =>
    rw [pow_succ, GT.mul_carrier, mem_unambClosure, mem_wgsProd]
    constructor
    · rintro ⟨⟨t, kt, v, kv, ht, hv, ⟨htv, hmul⟩, hktv⟩, _⟩
      obtain ⟨⟨b₁, rfl⟩, rfl⟩ := (ih t kt).mp ht
      obtain ⟨⟨b₂, rfl⟩, rfl⟩ := (skiGT_rentStep_mem_iff y v kv).mp hv
      have hb₁ : b₁ = skiAtomPos := by
        have hd : (skiRentTrace j b₁).last = (skiRentTrace 0 b₂).head := htv
        simpa using hd
      subst hb₁
      have hs : s = skiRentTrace (j + 1) b₂ := by
        have hm : GuardedString.coalescedMul (skiRentTrace j skiAtomPos) (skiRentTrace 0 b₂) = s :=
          hmul
        rw [← hm]
        apply GuardedString.ext <;> simp [skiRentTrace_tail, List.replicate_succ']
      exact ⟨⟨b₂, hs⟩, hktv.symm⟩
    · rintro ⟨⟨b, rfl⟩, rfl⟩
      have hmul : (guardedPartialSemigroup SkiBoolVar SkiProgVar).MulEq
          (skiRentTrace j skiAtomPos) (skiRentTrace 0 b) (skiRentTrace (j + 1) b) := by
        refine ⟨by change (skiRentTrace j skiAtomPos).last = (skiRentTrace 0 b).head; simp, ?_⟩
        change GuardedString.coalescedMul (skiRentTrace j skiAtomPos) (skiRentTrace 0 b) =
          skiRentTrace (j + 1) b
        apply GuardedString.ext <;> simp [skiRentTrace_tail, List.replicate_succ']
      refine ⟨⟨skiRentTrace j skiAtomPos, j + 1, skiRentTrace 0 b, 1,
        (ih _ _).mpr ⟨⟨skiAtomPos, rfl⟩, rfl⟩,
        (skiGT_rentStep_mem_iff y _ _).mpr ⟨⟨b, rfl⟩, rfl⟩, hmul, rfl⟩, ?_⟩
      intro m' hm'
      rw [mem_wgsProd] at hm'
      rcases hm' with ⟨t', kt', v', kv', ht', hv', _, hm'⟩
      obtain ⟨_, rfl⟩ := (ih t' kt').mp ht'
      obtain ⟨_, rfl⟩ := (skiGT_rentStep_mem_iff y v' kv').mp hv'
      omega

private theorem skiGT_sumPow_mem_iff (y n : ℕ)
    (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ ((skiGTValuation y).evalProg (skiRentStep.sumPow n)).carrier ↔
      (s.IsAtom ∧ m = 0) ∨ (∃ j < n, ∃ b : Atom SkiBoolVar, s = skiRentTrace j b ∧ m = j + 1) := by
  rw [evalProg_sumPow]
  induction n generalizing s m with
  | zero =>
    rw [evalSumPow_zero, GT.one_carrier]
    simp
  | succ n ih =>
    rw [evalSumPow_succ, GT.add_carrier, mem_unambUnion]
    have hdisj : ∀ (t : GuardedString SkiBoolVar SkiProgVar) (k₁ k₂ : ℕ),
        (t, k₁) ∈ (evalSumPow ((skiGTValuation y).evalProg skiRentStep) n).carrier →
        (t, k₂) ∈ (((skiGTValuation y).evalProg skiRentStep) ^ (n + 1)).carrier → False := by
      intro t k₁ k₂ h1 h2
      obtain ⟨⟨b₂, rfl⟩, _⟩ := (skiGT_rentStep_pow_succ_mem_iff y n t k₂).mp h2
      rcases (ih _ k₁).mp h1 with ⟨hI, _⟩ | ⟨j, hj, b₁, heq, _⟩
      · obtain ⟨a, ha⟩ := (GuardedString.isAtom_iff _).mp hI
        have := congrArg (fun u ↦ u.tail.length) ha
        simp [skiRentTrace_tail] at this
      · have := (skiRentTrace_inj heq).1
        omega
    constructor
    · rintro ⟨h1 | h2, _⟩
      · rcases (ih s m).mp h1 with hI | ⟨j, hj, b, hs, hm⟩
        · exact Or.inl hI
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, b, hs, hm⟩
      · obtain ⟨⟨b, hs⟩, hm⟩ := (skiGT_rentStep_pow_succ_mem_iff y n s m).mp h2
        exact Or.inr ⟨n, Nat.lt_succ_self n, b, hs, hm⟩
    · rintro (hI | ⟨j, hj, b, rfl, rfl⟩)
      · refine ⟨Or.inl ((ih s m).mpr (Or.inl hI)), fun m' hm' ↦ ?_⟩
        rcases hm' with h1 | h2
        · exact ((evalSumPow ((skiGTValuation y).evalProg skiRentStep) n).unambiguous.eq
            ((ih s m).mpr (Or.inl hI)) h1).le
        · exact (hdisj s m m' ((ih s m).mpr (Or.inl hI)) h2).elim
      · by_cases hjn : j < n
        · have hmem := (ih (skiRentTrace j b) (j + 1)).mpr (Or.inr ⟨j, hjn, b, rfl, rfl⟩)
          refine ⟨Or.inl hmem, fun m' hm' ↦ ?_⟩
          rcases hm' with h1 | h2
          · exact ((evalSumPow ((skiGTValuation y).evalProg skiRentStep) n).unambiguous.eq
              hmem h1).le
          · exact (hdisj _ _ _ hmem h2).elim
        · have hjeq : j = n := by omega
          subst hjeq
          have hmem := (skiGT_rentStep_pow_succ_mem_iff y j (skiRentTrace j b) (j + 1)).mpr
            ⟨⟨b, rfl⟩, rfl⟩
          refine ⟨Or.inr hmem, fun m' hm' ↦ ?_⟩
          rcases hm' with h1 | h2
          · exact (hdisj _ _ _ h1 hmem).elim
          · exact (((skiGTValuation y).evalProg skiRentStep ^ (j + 1)).unambiguous.eq hmem h2).le

private theorem skiGT_buyEnd_mem_iff (y : ℕ) (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ ((skiGTValuation y).evalProg skiBuyStep *
      (skiGTValuation y).evalBool (.neg skiNeq0)).carrier ↔
      (∃ b : Atom SkiBoolVar, s = skiBuyTrace 0 b) ∧ m = y := by
  have h1 : ∀ u k, (u, k) ∈ (((skiGTValuation y).evalBool skiNeq0 *
      (skiGTValuation y).valProg .sub1) *
      (skiGTValuation y).evalWeight (.var .skis)).carrier ↔
      (∃ b : Atom SkiBoolVar, u = skiRentTrace 0 b) ∧ k = y := by
    intro u k
    rw [Valuation.evalWeight_var]
    have hw : ((skiGTValuation y).valWeight .skis : GT SkiBoolVar SkiProgVar) =
        GT.ofWeightNat y := by
      rw [skiGTValuation, canonicalValuation_valWeight]
    rw [hw]
    exact skiGT_neq0_sub1_weight_mem_iff y y u k
  have h2 : ∀ u k, (u, k) ∈ ((skiGTValuation y).evalProg skiBuyStep).carrier ↔
      (∃ b c : Atom SkiBoolVar, u = ⟨skiAtomPos, [(.sub1, b), (.endLoop, c)]⟩) ∧ k = y := by
    intro u k
    simp only [Valuation.evalProg_mul, Valuation.evalProg_test,
      Valuation.evalProg_atom, Valuation.evalProg_weight]
    rw [GT.mul_carrier, mem_unambClosure, mem_wgsProd]
    have he : (skiGTValuation y).valProg .endLoop = GT.ofProgAtom .endLoop := by
      rw [skiGTValuation, canonicalValuation_valProg]
    rw [he]
    constructor
    · rintro ⟨⟨t, kt, v, kv, ht, hv, ⟨htv, hmul⟩, hktv⟩, _⟩
      obtain ⟨⟨b, rfl⟩, hkt⟩ := (h1 t kt).mp ht
      subst kt
      obtain ⟨⟨b', c, rfl⟩, rfl⟩ := (GT.mem_ofProgAtom _ _ _).mp hv
      have hb : b = b' := by
        have hd : (skiRentTrace 0 b).last =
            (GuardedString.singleStep b' SkiProgVar.endLoop c).head := htv
        simpa using hd
      subst hb
      have hu : u = ⟨skiAtomPos, [(.sub1, b), (.endLoop, c)]⟩ := by
        have hm : GuardedString.coalescedMul (skiRentTrace 0 b)
            (GuardedString.singleStep b SkiProgVar.endLoop c) = u := hmul
        rw [← hm]
        apply GuardedString.ext <;> simp [skiRentTrace_tail]
      exact ⟨⟨b, c, hu⟩, (add_zero y).symm.trans hktv |>.symm⟩
    · rintro ⟨⟨b, c, rfl⟩, hky⟩
      subst k
      have hmul : (guardedPartialSemigroup SkiBoolVar SkiProgVar).MulEq (skiRentTrace 0 b)
          (GuardedString.singleStep b SkiProgVar.endLoop c)
          ⟨skiAtomPos, [(.sub1, b), (.endLoop, c)]⟩ := by
        refine ⟨by change (skiRentTrace 0 b).last =
                     (GuardedString.singleStep b SkiProgVar.endLoop c).head; simp, ?_⟩
        change GuardedString.coalescedMul (skiRentTrace 0 b)
          (GuardedString.singleStep b SkiProgVar.endLoop c) = _
        apply GuardedString.ext <;> simp [skiRentTrace_tail]
      refine ⟨⟨skiRentTrace 0 b, y, GuardedString.singleStep b SkiProgVar.endLoop c, 0,
        (h1 _ _).mpr ⟨⟨b, rfl⟩, rfl⟩,
        (GT.mem_ofProgAtom _ _ _).mpr ⟨⟨b, c, rfl⟩, rfl⟩, hmul, add_zero y⟩, ?_⟩
      intro m' hm'
      rw [mem_wgsProd] at hm'
      rcases hm' with ⟨t', kt', v', kv', ht', hv', _, hm'⟩
      obtain ⟨_, hkt'⟩ := (h1 t' kt').mp ht'
      obtain ⟨_, rfl⟩ := (GT.mem_ofProgAtom _ _ _).mp hv'
      omega
  rw [GT.mul_carrier, mem_unambClosure, mem_wgsProd, skiGT_evalBool_neg_neq0]
  constructor
  · rintro ⟨⟨t, kt, v, kv, ht, hv, htv, hktv⟩, _⟩
    obtain ⟨⟨b, c, rfl⟩, hkt⟩ := (h2 t kt).mp ht
    subst kt
    obtain ⟨a, ha, rfl, rfl⟩ := (GT.mem_ofAtomSet _ _ _).mp hv
    have ha_eq : a = skiAtomNeg := ha
    subst ha_eq
    obtain ⟨hc_last, rfl⟩ := eq_of_mulEq_ofAtom_right htv
    have hc : c = skiAtomNeg := by
      have hm : GuardedString.coalescedMul (skiRentTrace 0 b)
          (GuardedString.singleStep b SkiProgVar.endLoop c) =
          ⟨skiAtomPos, [(.sub1, b), (.endLoop, c)]⟩ := by
        apply GuardedString.ext <;> simp [skiRentTrace_tail]
      rw [← hm, GuardedString.coalescedMul_last (by simp), GuardedString.singleStep_last] at hc_last
      exact hc_last
    subst hc
    have hs : (⟨skiAtomPos, [(.sub1, b), (.endLoop, skiAtomNeg)]⟩ :
        GuardedString SkiBoolVar SkiProgVar) = skiBuyTrace 0 b := by
      apply GuardedString.ext <;> simp [skiBuyTrace_tail]
    exact ⟨⟨b, hs⟩, (add_zero y).symm.trans hktv |>.symm⟩
  · rintro ⟨⟨b, rfl⟩, hmy⟩
    subst m
    have hsb : skiBuyTrace 0 b = ⟨skiAtomPos, [(.sub1, b), (.endLoop, skiAtomNeg)]⟩ := by
      apply GuardedString.ext <;> simp [skiBuyTrace_tail]
    refine ⟨⟨skiBuyTrace 0 b, y, GuardedString.ofAtom skiAtomNeg, 0,
      (h2 _ _).mpr ⟨⟨b, skiAtomNeg, hsb⟩, rfl⟩,
      (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomNeg, rfl, rfl, rfl⟩,
      mulEq_ofAtom_right _ _ (by simp), add_zero y⟩, ?_⟩
    intro m' hm'
    rw [mem_wgsProd] at hm'
    rcases hm' with ⟨t', kt', v', kv', ht', hv', _, hm'⟩
    obtain ⟨_, hkt'⟩ := (h2 t' kt').mp ht'
    obtain ⟨_, _, _, rfl⟩ := (GT.mem_ofAtomSet _ _ _).mp hv'
    omega

/-- **Example 8, trace enumeration** (`main.tex:597-605`): under the canonical valuation
`skiGTValuation y` in `GT`, the set `X = v(skiProgramPlus n)` consists of exactly the `3n + 3`
weighted guarded strings listed in Example 8. -/
theorem example8_skiPlus_gt_mem_iff (y n : ℕ)
    (s : GuardedString SkiBoolVar SkiProgVar) (m : ℕ) :
    (s, m) ∈ ((skiGTValuation y).evalProg (skiProgramPlus n)).carrier ↔
      (s = GuardedString.ofAtom skiAtomNeg ∧ m = 0) ∨
      (∃ j < n, s = skiRentTrace j skiAtomNeg ∧ m = j + 1) ∨
      (∃ k ≤ n, ∃ b : Atom SkiBoolVar, s = skiBuyTrace k b ∧ m = k + y) := by
  have hRHS : ∀ u k, (u, k) ∈ ((1 + (skiGTValuation y).evalProg skiBuyStep) *
      (skiGTValuation y).evalBool (.neg skiNeq0)).carrier ↔
      (u = GuardedString.ofAtom skiAtomNeg ∧ k = 0) ∨
      (∃ b : Atom SkiBoolVar, u = skiBuyTrace 0 b ∧ k = y) := by
    intro u k
    rw [right_distrib, one_mul, GT.add_carrier, mem_unambUnion]
    simp_rw [skiGT_buyEnd_mem_iff, skiGT_evalBool_neg_neq0, GT.mem_ofAtomSet]
    constructor
    · rintro ⟨⟨a, ha, rfl, rfl⟩ | ⟨⟨b, rfl⟩, hky⟩, _⟩
      · have ha_eq : a = skiAtomNeg := ha; subst ha_eq; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨b, rfl, hky⟩
    · rintro (⟨rfl, rfl⟩ | ⟨b, rfl, hky⟩)
      · refine ⟨Or.inl ⟨skiAtomNeg, rfl, rfl, rfl⟩, fun m' _ ↦ Nat.zero_le m'⟩
      · subst k
        refine ⟨Or.inr ⟨⟨b, rfl⟩, rfl⟩, fun m' hm' ↦ ?_⟩
        rcases hm' with ⟨a, ha, hbad, _⟩ | ⟨_, hm'⟩
        · have ha_eq : a = skiAtomNeg := ha
          exact absurd (ha_eq ▸ hbad) (skiBuyTrace_ne_ofAtom_neg 0 b)
        · exact hm'.symm.le
  rw [Valuation.evalProg_mul, Valuation.evalProg_mul, Valuation.evalProg_add,
    Valuation.evalProg_test, Valuation.evalBool_one, Valuation.evalProg_test,
    mul_assoc, GT.mul_carrier, mem_unambClosure, mem_wgsProd]
  have hprod : ∀ (u : GuardedString SkiBoolVar SkiProgVar) (k : ℕ),
      (∃ t kt v kv, (t, kt) ∈ ((skiGTValuation y).evalProg (skiRentStep.sumPow n)).carrier ∧
        (v, kv) ∈ ((1 + (skiGTValuation y).evalProg skiBuyStep) *
          (skiGTValuation y).evalBool (.neg skiNeq0)).carrier ∧
        (guardedPartialSemigroup SkiBoolVar SkiProgVar).MulEq t v u ∧ kt + kv = k) ↔
      (u = GuardedString.ofAtom skiAtomNeg ∧ k = 0) ∨
      (∃ j < n, u = skiRentTrace j skiAtomNeg ∧ k = j + 1) ∨
      (∃ j ≤ n, ∃ b : Atom SkiBoolVar, u = skiBuyTrace j b ∧ k = j + y) := by
    intro u k
    constructor
    · rintro ⟨t, kt, v, kv, ht, hv, htv, hktv⟩
      rw [hRHS] at hv
      rcases (skiGT_sumPow_mem_iff y n t kt).mp ht with ⟨htI, rfl⟩ | ⟨j, hj, c, rfl, rfl⟩
      · obtain ⟨a, rfl⟩ := (GuardedString.isAtom_iff t).mp htI
        rcases hv with ⟨rfl, rfl⟩ | ⟨b, rfl, hkv⟩
        · obtain ⟨_, rfl⟩ := eq_of_mulEq_ofAtom_left htv
          exact Or.inl ⟨rfl, hktv.symm⟩
        · subst kv
          obtain ⟨_, rfl⟩ := eq_of_mulEq_ofAtom_left htv
          exact Or.inr (Or.inr ⟨0, Nat.zero_le n, b, rfl, hktv.symm⟩)
      · rcases hv with ⟨rfl, rfl⟩ | ⟨b, rfl, hkv⟩
        · obtain ⟨hc, rfl⟩ := eq_of_mulEq_ofAtom_right htv
          simp only [skiRentTrace_last] at hc
          subst hc
          exact Or.inr (Or.inl ⟨j, hj, rfl, (add_zero _).symm.trans hktv |>.symm⟩)
        · subst kv
          have hc : c = skiAtomPos := by
            have hd : (skiRentTrace j c).last = (skiBuyTrace 0 b).head := htv.1
            simpa using hd
          subst hc
          have hu : u = skiBuyTrace (j + 1) b := by
            have hm : GuardedString.coalescedMul (skiRentTrace j skiAtomPos)
                (skiBuyTrace 0 b) = u := htv.2
            rw [← hm]
            apply GuardedString.ext <;>
              simp [skiRentTrace_tail, skiBuyTrace_tail, List.replicate_succ']
          exact Or.inr (Or.inr ⟨j + 1, hj, b, hu, hktv.symm⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩)
      · exact ⟨GuardedString.ofAtom skiAtomNeg, 0, GuardedString.ofAtom skiAtomNeg, 0,
          (skiGT_sumPow_mem_iff y n _ _).mpr
            (Or.inl ⟨(GuardedString.isAtom_iff _).mpr ⟨_, rfl⟩, rfl⟩),
          (hRHS _ _).mpr (Or.inl ⟨rfl, rfl⟩), mulEq_ofAtom_left _ _ (by simp), rfl⟩
      · exact ⟨skiRentTrace j skiAtomNeg, j + 1, GuardedString.ofAtom skiAtomNeg, 0,
          (skiGT_sumPow_mem_iff y n _ _).mpr (Or.inr ⟨j, hj, skiAtomNeg, rfl, rfl⟩),
          (hRHS _ _).mpr (Or.inl ⟨rfl, rfl⟩), mulEq_ofAtom_right _ _ (by simp), add_zero _⟩
      · cases j with
        | zero =>
          exact ⟨GuardedString.ofAtom skiAtomPos, 0, skiBuyTrace 0 b, y,
            (skiGT_sumPow_mem_iff y n _ _).mpr
              (Or.inl ⟨(GuardedString.isAtom_iff _).mpr ⟨_, rfl⟩, rfl⟩),
            (hRHS _ _).mpr (Or.inr ⟨b, rfl, rfl⟩), mulEq_ofAtom_left _ _ (by simp), rfl⟩
        | succ j =>
          refine ⟨skiRentTrace j skiAtomPos, j + 1, skiBuyTrace 0 b, y,
            (skiGT_sumPow_mem_iff y n _ _).mpr (Or.inr ⟨j, hj, skiAtomPos, rfl, rfl⟩),
            (hRHS _ _).mpr (Or.inr ⟨b, rfl, rfl⟩), ?_, rfl⟩
          refine ⟨by change (skiRentTrace j skiAtomPos).last = (skiBuyTrace 0 b).head; simp, ?_⟩
          change GuardedString.coalescedMul (skiRentTrace j skiAtomPos) (skiBuyTrace 0 b) =
            skiBuyTrace (j + 1) b
          apply GuardedString.ext <;>
            simp [skiRentTrace_tail, skiBuyTrace_tail, List.replicate_succ']
  have hunamb : ∀ u m₁ m₂,
      ((u = GuardedString.ofAtom skiAtomNeg ∧ m₁ = 0) ∨
        (∃ j < n, u = skiRentTrace j skiAtomNeg ∧ m₁ = j + 1) ∨
        (∃ j ≤ n, ∃ b : Atom SkiBoolVar, u = skiBuyTrace j b ∧ m₁ = j + y)) →
      ((u = GuardedString.ofAtom skiAtomNeg ∧ m₂ = 0) ∨
        (∃ j < n, u = skiRentTrace j skiAtomNeg ∧ m₂ = j + 1) ∨
        (∃ j ≤ n, ∃ b : Atom SkiBoolVar, u = skiBuyTrace j b ∧ m₂ = j + y)) →
      m₁ = m₂ := by
    intro u m₁ m₂ h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨j₁, _, rfl, rfl⟩ | ⟨k₁, _, b₁, rfl, rfl⟩ <;>
      rcases h2 with ⟨heq, rfl⟩ | ⟨j₂, _, heq, rfl⟩ | ⟨k₂, _, b₂, heq, rfl⟩
    · rfl
    · exact absurd heq.symm (skiRentTrace_ne_ofAtom_neg j₂)
    · exact absurd heq.symm (skiBuyTrace_ne_ofAtom_neg k₂ b₂)
    · exact absurd heq (skiRentTrace_ne_ofAtom_neg j₁)
    · rw [(skiRentTrace_inj heq).1]
    · exact absurd heq (skiRentTrace_ne_skiBuyTrace j₁ k₂ b₂)
    · exact absurd heq (skiBuyTrace_ne_ofAtom_neg k₁ b₁)
    · exact absurd heq.symm (skiRentTrace_ne_skiBuyTrace j₂ k₁ b₁)
    · rw [(skiBuyTrace_inj heq).1]
  have hmem : ∀ k, (s, k) ∈ wgsProd ((skiGTValuation y).evalProg (skiRentStep.sumPow n)).carrier
      ((1 + (skiGTValuation y).evalProg skiBuyStep) *
        (skiGTValuation y).evalBool (.neg skiNeq0)).carrier ↔
      (s = GuardedString.ofAtom skiAtomNeg ∧ k = 0) ∨
      (∃ j < n, s = skiRentTrace j skiAtomNeg ∧ k = j + 1) ∨
      (∃ j ≤ n, ∃ b : Atom SkiBoolVar, s = skiBuyTrace j b ∧ k = j + y) :=
    fun k ↦ (mem_wgsProd).trans (hprod s k)
  rw [hprod s m]
  simp_rw [hmem]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m' hm' ↦ (hunamb s m m' h hm').le⟩⟩

/-- The optimal-weight operator `ϑ_G(Y) = {A(n) | ∃ x, x A(n) ∈ Y ⋄ G}^Cup` on `GT`
(Example 8, `main.tex:608-611`). -/
def optimalWeight {A : Type u} {T : Type v} (G Y : GT A T) : GT A T :=
  ⟨unambClosure {p | ∃ s, (s, p.2) ∈ wgsProd Y.carrier G.carrier ∧
      p.1 = GuardedString.ofAtom s.last},
    by exact unambClosure_isUnambiguous _⟩

/-- Membership characterization for `optimalWeight`. -/
theorem mem_optimalWeight_iff {A : Type u} {T : Type v} (G Y : GT A T)
    (a : GuardedString A T) (n : ℕ) :
    (a, n) ∈ (optimalWeight G Y).carrier ↔
      (∃ s, (s, n) ∈ wgsProd Y.carrier G.carrier ∧ a = GuardedString.ofAtom s.last) ∧
      ∀ m, (∃ s, (s, m) ∈ wgsProd Y.carrier G.carrier ∧ a = GuardedString.ofAtom s.last) →
        n ≤ m :=
  mem_unambClosure

/-- Singleton weighted-atom element `{a(m)}` in `GT A T`. -/
def singletonWeightedAtom {A : Type u} {T : Type v} (a : Atom A) (m : ℕ) : GT A T :=
  ⟨{(GuardedString.ofAtom a, m)}, isUnambiguous_singleton _⟩

theorem mem_singletonWeightedAtom {A : Type u} {T : Type v} (a : Atom A) (m : ℕ)
    (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (singletonWeightedAtom (T := T) a m).carrier ↔
      s = GuardedString.ofAtom a ∧ n = m := by
  change (s, n) = (GuardedString.ofAtom a, m) ↔ _
  exact Prod.ext_iff

/-- **Example 8, halting branch** (`main.tex:614`):
`ϑ_X({¬neq0}) = {{¬neq0}(0)}` for every `y, n : ℕ`. -/
theorem example8_optimalWeight_neg (y n : ℕ) :
    optimalWeight ((skiGTValuation y).evalProg (skiProgramPlus n)) (GT.ofAtomSet {skiAtomNeg}) =
      singletonWeightedAtom skiAtomNeg 0 := by
  apply GT.ext
  ext ⟨a, m⟩
  rw [mem_optimalWeight_iff, mem_singletonWeightedAtom]
  have hprod : ∀ s k, (s, k) ∈ wgsProd (GT.ofAtomSet {skiAtomNeg}).carrier
      ((skiGTValuation y).evalProg (skiProgramPlus n)).carrier ↔
      s = GuardedString.ofAtom skiAtomNeg ∧ k = 0 := by
    intro s k
    rw [mem_wgsProd]
    constructor
    · rintro ⟨t, kt, u, ku, ht, hu, htu, hktu⟩
      obtain ⟨c, hc, rfl, rfl⟩ := (GT.mem_ofAtomSet _ _ _).mp ht
      have hc_eq : c = skiAtomNeg := hc
      subst hc_eq
      obtain ⟨hhead, rfl⟩ := eq_of_mulEq_ofAtom_left htu
      rcases (example8_skiPlus_gt_mem_iff y n s ku).mp hu with
        ⟨rfl, rfl⟩ | ⟨j, _, rfl, rfl⟩ | ⟨_, _, b, rfl, rfl⟩
      · exact ⟨rfl, hktu.symm⟩
      · exact absurd hhead skiAtomPos_ne_neg.symm
      · exact absurd hhead skiAtomPos_ne_neg.symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨GuardedString.ofAtom skiAtomNeg, 0, GuardedString.ofAtom skiAtomNeg, 0,
        (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomNeg, rfl, rfl, rfl⟩,
        (example8_skiPlus_gt_mem_iff y n _ _).mpr (Or.inl ⟨rfl, rfl⟩),
        mulEq_ofAtom_left _ _ (by simp), rfl⟩
  simp_rw [hprod]
  constructor
  · rintro ⟨⟨s, ⟨rfl, rfl⟩, rfl⟩, _⟩; exact ⟨by simp, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨GuardedString.ofAtom skiAtomNeg, ⟨rfl, rfl⟩, by simp⟩, fun _ _ ↦ Nat.zero_le _⟩

private theorem skiGT_wgsProd_pos_iff (y n : ℕ)
    (s : GuardedString SkiBoolVar SkiProgVar) (k : ℕ) :
    (s, k) ∈ wgsProd (GT.ofAtomSet {skiAtomPos}).carrier
      ((skiGTValuation y).evalProg (skiProgramPlus n)).carrier ↔
      (∃ j < n, s = skiRentTrace j skiAtomNeg ∧ k = j + 1) ∨
      (∃ j ≤ n, ∃ b : Atom SkiBoolVar, s = skiBuyTrace j b ∧ k = j + y) := by
  rw [mem_wgsProd]
  constructor
  · rintro ⟨t, kt, u, ku, ht, hu, htu, hktu⟩
    obtain ⟨c, hc, rfl, rfl⟩ := (GT.mem_ofAtomSet _ _ _).mp ht
    have hc_eq : c = skiAtomPos := hc
    subst hc_eq
    obtain ⟨hhead, rfl⟩ := eq_of_mulEq_ofAtom_left htu
    rcases (example8_skiPlus_gt_mem_iff y n s ku).mp hu with
      ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩
    · simp only [GuardedString.ofAtom_head] at hhead
      exact absurd hhead skiAtomPos_ne_neg
    · exact Or.inl ⟨j, hj, rfl, (zero_add _).symm.trans hktu |>.symm⟩
    · exact Or.inr ⟨j, hj, b, rfl, (zero_add _).symm.trans hktu |>.symm⟩
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩)
    · exact ⟨GuardedString.ofAtom skiAtomPos, 0, skiRentTrace j skiAtomNeg, j + 1,
        (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomPos, rfl, rfl, rfl⟩,
        (example8_skiPlus_gt_mem_iff y n _ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)),
        mulEq_ofAtom_left _ _ rfl, zero_add _⟩
    · exact ⟨GuardedString.ofAtom skiAtomPos, 0, skiBuyTrace j b, j + y,
        (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomPos, rfl, rfl, rfl⟩,
        (example8_skiPlus_gt_mem_iff y n _ _).mpr (Or.inr (Or.inr ⟨j, hj, b, rfl, rfl⟩)),
        mulEq_ofAtom_left _ _ rfl, zero_add _⟩

/-- Exact value of `ϑ_X({neq0})` in Example 8 for `n = 0`: `{{¬neq0}(y)}`. -/
theorem example8_optimalWeight_pos_zero (y : ℕ) :
    optimalWeight ((skiGTValuation y).evalProg (skiProgramPlus 0)) (GT.ofAtomSet {skiAtomPos}) =
      singletonWeightedAtom skiAtomNeg y := by
  apply GT.ext
  ext ⟨a, m⟩
  rw [mem_optimalWeight_iff, mem_singletonWeightedAtom]
  simp_rw [skiGT_wgsProd_pos_iff]
  constructor
  · rintro ⟨⟨s, ⟨j, hj, _⟩ | ⟨j, hj, b, rfl, rfl⟩, rfl⟩, _⟩
    · exact (Nat.not_lt_zero j hj).elim
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp
  · rintro ⟨rfl, hmy⟩
    subst m
    refine ⟨⟨skiBuyTrace 0 skiAtomPos, Or.inr ⟨0, le_rfl, skiAtomPos, rfl, (zero_add y).symm⟩,
      by simp⟩, ?_⟩
    rintro m' ⟨s, ⟨j, hj, _⟩ | ⟨j, hj, b, rfl, rfl⟩, _⟩
    · exact (Nat.not_lt_zero j hj).elim
    · omega

/-- Exact value of `ϑ_X({neq0})` in Example 8 for `n = k + 1 ≥ 1` under the canonical valuation in
`GT`: `{{¬neq0}(min 1 y)}` (because the 1-step rent trace `{neq0} sub1 {¬neq0}(1)` of `main.tex:599`
is present in `X` alongside the buy trace of weight `y`). -/
theorem example8_optimalWeight_pos_succ (y k : ℕ) :
    optimalWeight ((skiGTValuation y).evalProg (skiProgramPlus (k + 1)))
        (GT.ofAtomSet {skiAtomPos}) =
      singletonWeightedAtom skiAtomNeg (min 1 y) := by
  apply GT.ext
  ext ⟨a, m⟩
  rw [mem_optimalWeight_iff, mem_singletonWeightedAtom]
  simp_rw [skiGT_wgsProd_pos_iff]
  constructor
  · rintro ⟨⟨s, ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩, rfl⟩, hmin⟩
    · have hle1 : j + 1 ≤ 1 := hmin 1 ⟨skiRentTrace 0 skiAtomNeg,
        Or.inl ⟨0, Nat.zero_lt_succ k, rfl, rfl⟩, by simp⟩
      have hley : j + 1 ≤ y := hmin y ⟨skiBuyTrace 0 skiAtomPos,
        Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by simp, (Nat.min_eq_left hley).symm⟩
    · have hle1 : j + y ≤ 1 := hmin 1 ⟨skiRentTrace 0 skiAtomNeg,
        Or.inl ⟨0, Nat.zero_lt_succ k, rfl, rfl⟩, by simp⟩
      have hley : j + y ≤ y := hmin y ⟨skiBuyTrace 0 skiAtomPos,
        Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by simp, by simp [Nat.min_eq_right (by omega : y ≤ 1)]⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · rcases le_total 1 y with h1y | hy1
      · rw [Nat.min_eq_left h1y]
        exact ⟨skiRentTrace 0 skiAtomNeg, Or.inl ⟨0, Nat.zero_lt_succ k, rfl, rfl⟩, by simp⟩
      · rw [Nat.min_eq_right hy1]
        exact ⟨skiBuyTrace 0 skiAtomPos,
          Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
    · rintro m' ⟨s, ⟨j, _, rfl, rfl⟩ | ⟨j, _, b, rfl, rfl⟩, _⟩
      · exact (Nat.min_le_left 1 y).trans (by omega)
      · exact (Nat.min_le_right 1 y).trans (Nat.le_add_left y j)

/-- Formalization note disproof of the literal equation `main.tex:616` in Example 8:
for `n = 2` and `y = 2`, under the canonical valuation `skiGTValuation 2` in `GT`,
`ϑ_X({neq0}) = {{¬neq0}(1)} ≠ {{¬neq0}(min 2 2)}` because `X` contains the 1-step rent trace
`{neq0} sub1 {¬neq0}(1)` (`main.tex:599`). -/
theorem example8_optimalWeight_literal_counterexample :
    optimalWeight ((skiGTValuation 2).evalProg (skiProgramPlus 2)) (GT.ofAtomSet {skiAtomPos}) ≠
      singletonWeightedAtom skiAtomNeg (min 2 2) := by
  rw [example8_optimalWeight_pos_succ 2 1]
  intro h
  have hmem : (GuardedString.ofAtom skiAtomNeg, min 1 2) ∈
      (singletonWeightedAtom (T := SkiProgVar) skiAtomNeg (min 1 2)).carrier :=
    (mem_singletonWeightedAtom _ _ _ _).mpr ⟨rfl, rfl⟩
  rw [h, mem_singletonWeightedAtom] at hmem
  omega

/-- Exact-`n`-step counter-consistent trace subset of `X = v(skiProgramPlus n)` in `GT` for
`n = k + 1 ≥ 1`: retains `{¬neq0}(0)`, the `n`-step rent trace `({neq0} sub1)^n {¬neq0}(n)`, and
all buy traces (excluding premature termination `({neq0} sub1)^j {¬neq0}` for `1 ≤ j < n`). -/
def skiExactCounterTraces (y k : ℕ) : GT SkiBoolVar SkiProgVar :=
  ⟨{p ∈ ((skiGTValuation y).evalProg (skiProgramPlus (k + 1))).carrier |
      ∀ j < k, p.1 ≠ skiRentTrace j skiAtomNeg},
    ((skiGTValuation y).evalProg (skiProgramPlus (k + 1))).unambiguous.mono fun _ h ↦ h.1⟩

/-- Sharp `GT` repair of Example 8 (`main.tex:616`): on the counter-consistent subset
`skiExactCounterTraces y k` (for horizon `n = k + 1 ≥ 1`), the optimal-weight operator yields
exactly `{{¬neq0}(min (k + 1) y)}`. -/
theorem example8_exactCounter_optimalWeight (y k : ℕ) :
    optimalWeight (skiExactCounterTraces y k) (GT.ofAtomSet {skiAtomPos}) =
      singletonWeightedAtom skiAtomNeg (min (k + 1) y) := by
  have hprod : ∀ s m, (s, m) ∈ wgsProd (GT.ofAtomSet {skiAtomPos}).carrier
      (skiExactCounterTraces y k).carrier ↔
      (s = skiRentTrace k skiAtomNeg ∧ m = k + 1) ∨
      (∃ j ≤ k + 1, ∃ b : Atom SkiBoolVar, s = skiBuyTrace j b ∧ m = j + y) := by
    intro s m
    rw [mem_wgsProd]
    constructor
    · rintro ⟨t, kt, u, ku, ht, ⟨hu, hno⟩, htu, hktu⟩
      obtain ⟨c, hc, rfl, rfl⟩ := (GT.mem_ofAtomSet _ _ _).mp ht
      have hc_eq : c = skiAtomPos := hc
      subst hc_eq
      obtain ⟨hhead, rfl⟩ := eq_of_mulEq_ofAtom_left htu
      rcases (example8_skiPlus_gt_mem_iff y (k + 1) s ku).mp hu with
        ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩
      · simp only [GuardedString.ofAtom_head] at hhead
        exact absurd hhead skiAtomPos_ne_neg
      · have hjk : j = k := by
          by_contra hne
          exact hno j (by omega) rfl
        subst hjk
        exact Or.inl ⟨rfl, (zero_add _).symm.trans hktu |>.symm⟩
      · exact Or.inr ⟨j, hj, b, rfl, (zero_add _).symm.trans hktu |>.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩)
      · refine ⟨GuardedString.ofAtom skiAtomPos, 0, skiRentTrace k skiAtomNeg, k + 1,
          (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomPos, rfl, rfl, rfl⟩,
          ⟨(example8_skiPlus_gt_mem_iff y (k + 1) _ _).mpr
              (Or.inr (Or.inl ⟨k, Nat.lt_succ_self k, rfl, rfl⟩)),
            fun j hj hbad ↦ by have := (skiRentTrace_inj hbad).1; omega⟩,
          mulEq_ofAtom_left _ _ rfl, zero_add _⟩
      · refine ⟨GuardedString.ofAtom skiAtomPos, 0, skiBuyTrace j b, j + y,
          (GT.mem_ofAtomSet _ _ _).mpr ⟨skiAtomPos, rfl, rfl, rfl⟩,
          ⟨(example8_skiPlus_gt_mem_iff y (k + 1) _ _).mpr (Or.inr (Or.inr ⟨j, hj, b, rfl, rfl⟩)),
            fun j' _ hbad ↦ (skiRentTrace_ne_skiBuyTrace j' j b) hbad.symm⟩,
          mulEq_ofAtom_left _ _ rfl, zero_add _⟩
  apply GT.ext
  ext ⟨a, m⟩
  rw [mem_optimalWeight_iff, mem_singletonWeightedAtom]
  simp_rw [hprod]
  constructor
  · rintro ⟨⟨s, ⟨rfl, rfl⟩ | ⟨j, hj, b, rfl, rfl⟩, rfl⟩, hmin⟩
    · have hley : k + 1 ≤ y := hmin y ⟨skiBuyTrace 0 skiAtomPos,
        Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
      exact ⟨by simp, (Nat.min_eq_left hley).symm⟩
    · have hlek : j + y ≤ k + 1 := hmin (k + 1) ⟨skiRentTrace k skiAtomNeg,
        Or.inl ⟨rfl, rfl⟩, by simp⟩
      have hley : j + y ≤ y := hmin y ⟨skiBuyTrace 0 skiAtomPos,
        Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by simp, by simp [Nat.min_eq_right (by omega : y ≤ k + 1)]⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · rcases le_total (k + 1) y with hky | hyk
      · rw [Nat.min_eq_left hky]
        exact ⟨skiRentTrace k skiAtomNeg, Or.inl ⟨rfl, rfl⟩, by simp⟩
      · rw [Nat.min_eq_right hyk]
        exact ⟨skiBuyTrace 0 skiAtomPos,
          Or.inr ⟨0, Nat.zero_le _, skiAtomPos, rfl, (zero_add y).symm⟩, by simp⟩
    · rintro m' ⟨s, ⟨rfl, rfl⟩ | ⟨j, _, b, rfl, rfl⟩, _⟩
      · exact Nat.min_le_left (k + 1) y
      · exact (Nat.min_le_right (k + 1) y).trans (Nat.le_add_left y j)

end Papers.arxiv_2303_00322
