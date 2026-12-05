module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15157.ExistenceAndExact

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Division Inequalities, Exact-Remainder Identities, and Convex-Envelope Repairs

Algebraic and order-theoretic properties of canonical tropical polynomial division for composite
dividends and divisors (`arXiv:2306.15157v1`), verified under standard Lean axioms.

## Main declarations

* **Composite-dividend inequalities and monotonicity**: `quotientPoly_add_dividend_ge`,
  `quotientPoly_superadditive_of_nonneg`, `quotientPoly_sup_dividend_ge`,
  `quotientPoly_mono_left`, `quotientPoly_anti_right`.
* **Exact-remainder dividend equalities**: `eval_quotientPoly_add_eq_of_remainder_bot`,
  `quotientPoly_add_dividend_eq_of_remainder_bot`,
  `quotientPoly_sup_dividend_eq_of_remainder_bot`.
* **Composite-divisor sum counterexamples and convex-biconjugate repairs**:
  `cex17_p`, `cex17_d`, `counterexample_ineqProp_17`, `cex17Exact_p`, `cex17Exact_d`,
  `cex17Exact_q`, `counterexample_ineqProp_17_exact`, `add_quotientPoly_sub_le_polyDiff_add`,
  `quotientPoly_add_divisor_ge_convexBiconj`, `quotientPoly_add_divisor_eq_of_all_remainder_bot`.
* **Composite-divisor maximum counterexample, reverse bound, and biconjugate identity**:
  `cex18_p`, `cex18_d₁`, `cex18_d₂`, `counterexample_ineqProp_18`,
  `quotientPoly_sup_divisor_le_inf`, `quotientPoly_sup_divisor_eq_convexBiconj_inf`.
* **Monomial translation identities**: `quotientPoly_add_monomial_left`,
  `quotientPoly_sub_monomial_right`, `quotientPoly_monomial_shift_chain`.

## Source correspondence and errata

* Subsection VI-A (`\label{Sec:Composite}`, `TropicalDivisionArxiv.tex:661-688`, Appendix
  `\label{Proof6}` `L1546-1592`): Proposition 7 inequalities `(15)`, `(16)`, exact-remainder
  equalities for `(15)` and `(16)`
  (`L674`), monomial translation `(19)`, and Remark 7 (`L682-684`).
* Errata in Proposition 7 (`TropicalDivisionArxiv.tex:671-674`, Appendix `L1572-1592`):
  - Pointwise inequality `(17)` (`\label{Ineq3}`, `Q(p, d₁ + d₂) ≥ Q(p, d₁) + Q(p, d₂) - p`)
    and its exact-remainder equality claim (`L674`) do not hold in general because
    `Q(p, d₁) + Q(p, d₂) - p` need not be convex (`counterexample_ineqProp_17`,
    `counterexample_ineqProp_17_exact`). Taking the Legendre–Fenchel biconjugate yields the sharp
    bound `quotientPoly_add_divisor_ge_convexBiconj`, with equality when all three remainders are
    `⊥` (`quotientPoly_add_divisor_eq_of_all_remainder_bot`).
  - Pointwise inequality `(18)` (`\label{Ineq4}`, `Q(p, d₁ ∨ d₂) ≥ Q(p, d₁) ∧ Q(p, d₂)`) fails
    because the pointwise infimum of two convex functions need not be convex
    (`counterexample_ineqProp_18`); instead `Q(p, d₁ ∨ d₂)` satisfies the reverse pointwise bound
    `quotientPoly_sup_divisor_le_inf` and equals the convex biconjugate of `Q(p, d₁) ∧ Q(p, d₂)`
    (`quotientPoly_sup_divisor_eq_convexBiconj_inf`).
-/

public section

namespace Papers.arxiv_2306_15157

/-! ### 1. Private Algebraic and Evaluation Helpers -/

private lemma withBot_sup_add (a b c : WithBot ℝ) : (a ⊔ b) + c = (a + c) ⊔ (b + c) := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add h le_rfl)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add h le_rfl)]

private lemma withBot_le_of_add_right_le {a b c : WithBot ℝ} (hc : c ≠ ⊥)
    (h : a + c ≤ b + c) : a ≤ b := by
  cases c with
  | bot => exact absurd rfl hc
  | coe r =>
    cases a with
    | bot => exact bot_le
    | coe u =>
      cases b with
      | bot =>
        rw [← WithBot.coe_add, WithBot.bot_add] at h
        exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
      | coe v =>
        rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
        exact WithBot.coe_le_coe.mpr (by linarith)

private lemma add_eval_monomial_neg_cancel {n : ℕ} (z : WithBot ℝ) (a : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) :
    z + (TropPoly.monomial a b).eval x + (TropPoly.monomial (-a) (-b)).eval x = z := by
  rw [TropPoly.eval_monomial, TropPoly.eval_monomial, neg_dotProduct]
  cases z with
  | bot => simp
  | coe u => rw [← WithBot.coe_add, ← WithBot.coe_add]; exact congrArg WithBot.some (by ring)

private lemma add_eval_monomial_neg_cancel_swap {n : ℕ} (z : WithBot ℝ) (a : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) :
    z + (TropPoly.monomial (-a) (-b)).eval x + (TropPoly.monomial a b).eval x = z := by
  simpa [neg_neg] using add_eval_monomial_neg_cancel z (-a) (-b) x

private lemma isDivisionPair_of_add_eq {n : ℕ} {p d q : TropPoly n} (hd : 0 < d.numTerms)
    (heq : ∀ x : Fin n → ℝ, q.eval x + d.eval x = p.eval x) :
    IsDivisionPair p d q (TropPoly.bot n) := by
  rw [isDivisionPair_iff, isQuotient_iff, isRemainder_iff]
  refine ⟨⟨fun x ↦ (heq x).le, fun q' hq' x ↦ ?_⟩,
    ⟨fun x ↦ by simp [heq x], fun _ _ _ ↦ by simp⟩⟩
  exact withBot_le_of_add_right_le (TropPoly.eval_eq_bot_iff.not.mpr hd.ne')
    ((hq' x).trans_eq (heq x).symm)

private lemma numTerms_pos_of_coe_le_eval {n : ℕ} {q : TropPoly n} {c : ℝ} {x : Fin n → ℝ}
    (h : (c : WithBot ℝ) ≤ q.eval x) : 0 < q.numTerms := by
  by_contra h0
  rw [TropPoly.eval_eq_bot_iff.mpr (Nat.eq_zero_of_not_pos h0)] at h
  exact absurd h (not_le_of_gt (WithBot.bot_lt_coe c))

private lemma isNontrivialDivision_of_coe_le_eval {n : ℕ} {p d : TropPoly n} (hd : 0 < d.numTerms)
    {c : ℝ} {x : Fin n → ℝ} (h : (c : WithBot ℝ) ≤ (quotientPoly p d).eval x) :
    IsNontrivialDivision p d :=
  isNontrivialDivision_iff.mpr ⟨quotientPoly p d, quotientPoly_isQuotient p d hd,
    x, (WithBot.bot_lt_coe c).trans_le h⟩

private lemma evalReal_le_iff_terms {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (x : Fin n → ℝ) (c : ℝ) :
    p.evalReal hp x ≤ c ↔ ∀ i : Fin p.numTerms, dotProduct (p.slope i) x + p.intercept i ≤ c := by
  rw [TropPoly.evalReal_def, Finset.sup'_le_iff]; simp

private lemma term_val_le_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (k : Fin p.numTerms) (x : Fin n → ℝ) (val : ℝ)
    (hval : dotProduct (p.slope k) x + p.intercept k = val) : val ≤ p.evalReal hp x :=
  hval ▸ p.term_le_evalReal hp k x

private lemma eq_vec1 (v : Fin 1 → ℝ) : v = ![v 0] := by
  ext k; rw [Subsingleton.elim k 0]; rfl

private lemma eval_add_le_of_evalReal_1d {p d q : TropPoly 1} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (hq : 0 < q.numTerms)
    (h : ∀ x : ℝ, q.evalReal hq ![x] + d.evalReal hd ![x] ≤ p.evalReal hp ![x])
    (v : Fin 1 → ℝ) : q.eval v + d.eval v ≤ p.eval v := by
  rw [eq_vec1 v, ← q.coe_evalReal hq, ← d.coe_evalReal hd, ← p.coe_evalReal hp,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h (v 0)

private lemma quotientPoly_evalReal_zero_eq_of_pm_one {p d : TropPoly 1}
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms) (hq : 0 < (quotientPoly p d).numTerms) {c : ℝ}
    (hlb : (c : WithBot ℝ) ≤ (quotientPoly p d).eval 0)
    (hneg : p.evalReal hp ![-1] - d.evalReal hd ![-1] ≤ c)
    (hpos : p.evalReal hp ![1] - d.evalReal hd ![1] ≤ c) :
    (quotientPoly p d).evalReal hq 0 = c := by
  refine le_antisymm ?_ ?_
  · have hle_pt : ∀ v : Fin 1 → ℝ,
        (quotientPoly p d).evalReal hq v ≤ p.evalReal hp v - d.evalReal hd v := fun v ↦ by
      have h := eval_quotientPoly_add_le p d hd v
      rw [← (quotientPoly p d).coe_evalReal hq v, ← d.coe_evalReal hd v, ← p.coe_evalReal hp v,
        ← WithBot.coe_add, WithBot.coe_le_coe] at h
      linarith
    have h1 := (hle_pt ![-1]).trans hneg
    have h2 := (hle_pt ![1]).trans hpos
    have hmid : (0 : Fin 1 → ℝ) = (1 / 2 : ℝ) • ![-1] + (1 / 2 : ℝ) • ![1] := by
      ext k; rw [Subsingleton.elim k 0]; simp
    have hconv := ((quotientPoly p d).convexOn_evalReal hq).2 (Set.mem_univ ![-1])
      (Set.mem_univ ![1]) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [← hmid] at hconv; simp only [smul_eq_mul] at hconv; linarith
  · rwa [← (quotientPoly p d).coe_evalReal hq 0, WithBot.coe_le_coe] at hlb

/-! ### 2. Composite-Dividend Inequalities and Monotonicity -/

/-- Tropical quotient of a sum of dividends `p₁ + p₂` divided by `d` dominates
`Q(p₁, d) + Q(p₂, d) + d` pointwise. -/
theorem quotientPoly_add_dividend_ge {n : ℕ} (p₁ p₂ d : TropPoly n) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) :
    (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x + d.eval x ≤
      (quotientPoly (p₁.add p₂) d).eval x := by
  let q' := ((quotientPoly p₁ d).add (quotientPoly p₂ d)).add d
  have hq' : ∀ y : Fin n → ℝ, q'.eval y + d.eval y ≤ (p₁.add p₂).eval y := fun y ↦ by
    simp only [q', TropPoly.eval_add]
    calc (quotientPoly p₁ d).eval y + (quotientPoly p₂ d).eval y + d.eval y + d.eval y
        = ((quotientPoly p₁ d).eval y + d.eval y) + ((quotientPoly p₂ d).eval y + d.eval y) := by
            rw [add_assoc, add_add_add_comm]
      _ ≤ p₁.eval y + p₂.eval y :=
            add_le_add (eval_quotientPoly_add_le p₁ d hd y) (eval_quotientPoly_add_le p₂ d hd y)
  simpa only [q', TropPoly.eval_add] using le_eval_quotientPoly_of_add_le hd hq' x

/-- When the divisor satisfies `0 ≤ d(x)` everywhere, `p ↦ Q(p, d)` is superadditive on tropical
polynomial sums. -/
theorem quotientPoly_superadditive_of_nonneg {n : ℕ} (p₁ p₂ : TropPoly n) {d : TropPoly n}
    (hd : 0 < d.numTerms) (hd_nonneg : ∀ x : Fin n → ℝ, ((0 : ℝ) : WithBot ℝ) ≤ d.eval x)
    (x : Fin n → ℝ) :
    (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x ≤
      (quotientPoly (p₁.add p₂) d).eval x :=
  calc (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x
      = (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x + ((0 : ℝ) : WithBot ℝ) := by
          rw [WithBot.coe_zero, add_zero]
    _ ≤ (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x + d.eval x :=
          add_le_add le_rfl (hd_nonneg x)
    _ ≤ (quotientPoly (p₁.add p₂) d).eval x := quotientPoly_add_dividend_ge p₁ p₂ d hd x

/-- Tropical quotient of a pointwise maximum of dividends `p₁ ∨ p₂` divided by `d` dominates
`Q(p₁, d) ∨ Q(p₂, d)` pointwise. -/
theorem quotientPoly_sup_dividend_ge {n : ℕ} (p₁ p₂ d : TropPoly n) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) :
    (quotientPoly p₁ d).eval x ⊔ (quotientPoly p₂ d).eval x ≤
      (quotientPoly (p₁.sup p₂) d).eval x := by
  let q' := (quotientPoly p₁ d).sup (quotientPoly p₂ d)
  have hq' : ∀ y : Fin n → ℝ, q'.eval y + d.eval y ≤ (p₁.sup p₂).eval y := fun y ↦ by
    rw [TropPoly.eval_sup, TropPoly.eval_sup, withBot_sup_add]
    exact sup_le_sup (eval_quotientPoly_add_le p₁ d hd y) (eval_quotientPoly_add_le p₂ d hd y)
  simpa only [q', TropPoly.eval_sup] using le_eval_quotientPoly_of_add_le hd hq' x

/-- For a fixed divisor `d`, the tropical quotient operator `p ↦ Q(p, d)` is order-preserving. -/
theorem quotientPoly_mono_left {n : ℕ} {p₁ p₂ d : TropPoly n} (hd : 0 < d.numTerms)
    (hp : ∀ x : Fin n → ℝ, p₁.eval x ≤ p₂.eval x) (x : Fin n → ℝ) :
    (quotientPoly p₁ d).eval x ≤ (quotientPoly p₂ d).eval x := by
  have hsup_le : (quotientPoly (p₁.sup p₂) d).eval x ≤ (quotientPoly p₂ d).eval x :=
    le_eval_quotientPoly_of_add_le hd (fun y ↦
      (eval_quotientPoly_add_le (p₁.sup p₂) d hd y).trans_eq
        (by rw [TropPoly.eval_sup, sup_eq_right.mpr (hp y)])) x
  exact le_sup_left.trans ((quotientPoly_sup_dividend_ge p₁ p₂ d hd x).trans hsup_le)

/-- For a fixed dividend `p`, the tropical quotient operator `d ↦ Q(p, d)` is order-reversing. -/
theorem quotientPoly_anti_right {n : ℕ} (p : TropPoly n) {d₁ d₂ : TropPoly n}
    (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms)
    (hd : ∀ x : Fin n → ℝ, d₁.eval x ≤ d₂.eval x) (x : Fin n → ℝ) :
    (quotientPoly p d₂).eval x ≤ (quotientPoly p d₁).eval x :=
  le_eval_quotientPoly_of_add_le hd₁
    (fun y ↦ (add_le_add le_rfl (hd y)).trans (eval_quotientPoly_add_le p d₂ hd₂ y)) x

/-! ### 3. Exact-Remainder Equalities for Composite Dividends -/

/-- When the canonical remainder vanishes identically (`⊥`), tropical division is exact:
`Q(p, d)(x) + d(x) = p(x)` for all `x ∈ ℝ^n`. -/
theorem eval_quotientPoly_add_eq_of_remainder_bot {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) (hr : ∀ x : Fin n → ℝ, (remainderPoly p d).eval x = ⊥)
    (x : Fin n → ℝ) : (quotientPoly p d).eval x + d.eval x = p.eval x := by
  simpa [hr x] using eval_quotientPoly_add_sup_eval_remainderPoly p d hd x

/-- When both `p₁` and `p₂` have identically `-∞` remainders upon division by `d`,
`Q(p₁ + p₂, d) = Q(p₁, d) + Q(p₂, d) + d` holds with equality everywhere. -/
theorem quotientPoly_add_dividend_eq_of_remainder_bot {n : ℕ} {p₁ p₂ d : TropPoly n}
    (hd : 0 < d.numTerms) (hr₁ : ∀ x : Fin n → ℝ, (remainderPoly p₁ d).eval x = ⊥)
    (hr₂ : ∀ x : Fin n → ℝ, (remainderPoly p₂ d).eval x = ⊥) (x : Fin n → ℝ) :
    (quotientPoly (p₁.add p₂) d).eval x =
      (quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x + d.eval x := by
  refine le_antisymm ?_ (quotientPoly_add_dividend_ge p₁ p₂ d hd x)
  refine withBot_le_of_add_right_le (c := d.eval x) (TropPoly.eval_eq_bot_iff.not.mpr hd.ne') ?_
  calc (quotientPoly (p₁.add p₂) d).eval x + d.eval x
      ≤ (p₁.add p₂).eval x := eval_quotientPoly_add_le (p₁.add p₂) d hd x
    _ = ((quotientPoly p₁ d).eval x + (quotientPoly p₂ d).eval x + d.eval x) + d.eval x := by
        rw [TropPoly.eval_add, ← eval_quotientPoly_add_eq_of_remainder_bot hd hr₁ x,
          ← eval_quotientPoly_add_eq_of_remainder_bot hd hr₂ x, ← add_add_add_comm, ← add_assoc]

/-- When both `p₁` and `p₂` have identically `-∞` remainders upon division by `d`,
`Q(p₁ ∨ p₂, d) = Q(p₁, d) ∨ Q(p₂, d)` holds with equality everywhere. -/
theorem quotientPoly_sup_dividend_eq_of_remainder_bot {n : ℕ} {p₁ p₂ d : TropPoly n}
    (hd : 0 < d.numTerms) (hr₁ : ∀ x : Fin n → ℝ, (remainderPoly p₁ d).eval x = ⊥)
    (hr₂ : ∀ x : Fin n → ℝ, (remainderPoly p₂ d).eval x = ⊥) (x : Fin n → ℝ) :
    (quotientPoly (p₁.sup p₂) d).eval x =
      (quotientPoly p₁ d).eval x ⊔ (quotientPoly p₂ d).eval x := by
  refine le_antisymm ?_ (quotientPoly_sup_dividend_ge p₁ p₂ d hd x)
  refine withBot_le_of_add_right_le (c := d.eval x) (TropPoly.eval_eq_bot_iff.not.mpr hd.ne') ?_
  calc (quotientPoly (p₁.sup p₂) d).eval x + d.eval x
      ≤ (p₁.sup p₂).eval x := eval_quotientPoly_add_le (p₁.sup p₂) d hd x
    _ = ((quotientPoly p₁ d).eval x ⊔ (quotientPoly p₂ d).eval x) + d.eval x := by
        rw [TropPoly.eval_sup, ← eval_quotientPoly_add_eq_of_remainder_bot hd hr₁ x,
          ← eval_quotientPoly_add_eq_of_remainder_bot hd hr₂ x, ← withBot_sup_add]

/-! ### 4. Composite-Divisor Sum Counterexamples and Sharp Convex-Envelope Repairs -/

/-- One-dimensional dividend `p(x) = max(-4x - 3, -x, x, 4x - 3)`. -/
@[expose] def cex17_p : TropPoly 1 := ⟨4, ![![-4], ![-1], ![1], ![4]], ![-3, 0, 0, -3]⟩

theorem cex17_p_def : cex17_p = ⟨4, ![![-4], ![-1], ![1], ![4]], ![-3, 0, 0, -3]⟩ := (rfl)

/-- One-dimensional divisor `d(x) = max(-2x, 2x)`. -/
@[expose] def cex17_d : TropPoly 1 := ⟨2, ![![-2], ![2]], ![0, 0]⟩

theorem cex17_d_def : cex17_d = ⟨2, ![![-2], ![2]], ![0, 0]⟩ := (rfl)

/-- Counterexample showing that `Q(p, d₁) + Q(p, d₂) - p ≤ Q(p, d₁ + d₂)` can fail on nontrivial
tropical divisions: at `x = 0`, `Q(p, d₁)(0) + Q(p, d₂)(0) - p(0) = -2`, whereas
`Q(p, d₁ + d₂)(0) = -3`. -/
theorem counterexample_ineqProp_17 :
    let p := cex17_p; let d₁ := cex17_d; let d₂ := cex17_d
    0 < d₁.numTerms ∧ 0 < d₂.numTerms ∧
      ∃ (hp : 0 < p.numTerms) (hq1 : 0 < (quotientPoly p d₁).numTerms)
        (hq2 : 0 < (quotientPoly p d₂).numTerms)
        (hq12 : 0 < (quotientPoly p (d₁.add d₂)).numTerms),
        IsNontrivialDivision p (d₁.add d₂) ∧
          (quotientPoly p d₁).evalReal hq1 0 = -1 ∧ (quotientPoly p d₂).evalReal hq2 0 = -1 ∧
          p.evalReal hp 0 = 0 ∧ (quotientPoly p (d₁.add d₂)).evalReal hq12 0 = -3 ∧
          ¬ ((quotientPoly p d₁).evalReal hq1 0 + (quotientPoly p d₂).evalReal hq2 0 -
              p.evalReal hp 0 ≤ (quotientPoly p (d₁.add d₂)).evalReal hq12 0) := by
  dsimp only
  have hp : 0 < cex17_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < cex17_d.numTerms := Nat.zero_lt_succ _
  have hd12 : 0 < (cex17_d.add cex17_d).numTerms := Nat.mul_pos hd hd
  have hconst1 : ∀ v : Fin 1 → ℝ,
      (TropPoly.const 1 (-1)).eval v + cex17_d.eval v ≤ cex17_p.eval v :=
    eval_add_le_of_evalReal_1d hp hd (by simp) fun x ↦ by
      rw [TropPoly.evalReal_const]
      obtain ⟨j, hj⟩ := cex17_d.exists_term_eq_evalReal hd ![x]; rw [← hj]
      have hp0 := term_val_le_evalReal cex17_p hp ⟨0, by decide⟩ ![x] (-4 * x - 3)
        (by simp [cex17_p]; ring)
      have hp1 := term_val_le_evalReal cex17_p hp ⟨1, by decide⟩ ![x] (-x) (by simp [cex17_p])
      have hp2 := term_val_le_evalReal cex17_p hp ⟨2, by decide⟩ ![x] x (by simp [cex17_p])
      have hp3 := term_val_le_evalReal cex17_p hp ⟨3, by decide⟩ ![x] (4 * x - 3)
        (by simp [cex17_p]; ring)
      rcases le_total x (-1) with h1 | h1
      · fin_cases j <;> simp [cex17_d] <;> linarith
      rcases le_total x 0 with h0 | h0
      · fin_cases j <;> simp [cex17_d] <;> linarith
      rcases le_total x 1 with h2 | h2 <;> fin_cases j <;> simp [cex17_d] <;> linarith
  have hconst3 : ∀ v : Fin 1 → ℝ,
      (TropPoly.const 1 (-3)).eval v + (cex17_d.add cex17_d).eval v ≤ cex17_p.eval v :=
    eval_add_le_of_evalReal_1d hp hd12 (by simp) fun x ↦ by
      rw [TropPoly.evalReal_const, TropPoly.evalReal_add cex17_d cex17_d hd hd hd12]
      obtain ⟨j, hj⟩ := cex17_d.exists_term_eq_evalReal hd ![x]; rw [← hj]
      have hp0 := term_val_le_evalReal cex17_p hp ⟨0, by decide⟩ ![x] (-4 * x - 3)
        (by simp [cex17_p]; ring)
      have hp3 := term_val_le_evalReal cex17_p hp ⟨3, by decide⟩ ![x] (4 * x - 3)
        (by simp [cex17_p]; ring)
      fin_cases j <;> simp [cex17_d] <;> linarith
  have hlb1 : ((-1 : ℝ) : WithBot ℝ) ≤ (quotientPoly cex17_p cex17_d).eval 0 := by
    simpa using le_eval_quotientPoly_of_add_le hd hconst1 0
  have hlb12 : ((-3 : ℝ) : WithBot ℝ) ≤ (quotientPoly cex17_p (cex17_d.add cex17_d)).eval 0 := by
    simpa using le_eval_quotientPoly_of_add_le hd12 hconst3 0
  have hq := numTerms_pos_of_coe_le_eval hlb1
  have hq12 := numTerms_pos_of_coe_le_eval hlb12
  have hp_neg1 : cex17_p.evalReal hp ![-1] ≤ 1 :=
    (evalReal_le_iff_terms cex17_p hp ![-1] 1).mpr fun i ↦ by
      fin_cases i <;> simp [cex17_p] <;> norm_num
  have hp_pos1 : cex17_p.evalReal hp ![1] ≤ 1 :=
    (evalReal_le_iff_terms cex17_p hp ![1] 1).mpr fun i ↦ by
      fin_cases i <;> simp [cex17_p] <;> norm_num
  have hd_neg1 := term_val_le_evalReal cex17_d hd ⟨0, by decide⟩ ![-1] 2 (by simp [cex17_d])
  have hd_pos1 := term_val_le_evalReal cex17_d hd ⟨1, by decide⟩ ![1] 2 (by simp [cex17_d])
  have hd12_neg1 := TropPoly.evalReal_add cex17_d cex17_d hd hd hd12 ![-1]
  have hd12_pos1 := TropPoly.evalReal_add cex17_d cex17_d hd hd hd12 ![1]
  have hq_val : (quotientPoly cex17_p cex17_d).evalReal hq 0 = -1 :=
    quotientPoly_evalReal_zero_eq_of_pm_one hp hd hq hlb1 (by linarith) (by linarith)
  have hq12_val : (quotientPoly cex17_p (cex17_d.add cex17_d)).evalReal hq12 0 = -3 :=
    quotientPoly_evalReal_zero_eq_of_pm_one hp hd12 hq12 hlb12 (by linarith) (by linarith)
  have hp_zero : cex17_p.evalReal hp 0 = 0 :=
    le_antisymm
      ((evalReal_le_iff_terms cex17_p hp 0 0).mpr fun i ↦ by fin_cases i <;> simp [cex17_p])
      (term_val_le_evalReal cex17_p hp ⟨1, by decide⟩ 0 0 (by simp [cex17_p]))
  exact ⟨hd, hd, hp, hq, hq, hq12, isNontrivialDivision_of_coe_le_eval hd12 hlb12,
    hq_val, hq_val, hp_zero, hq12_val, by rw [hq_val, hp_zero, hq12_val]; norm_num⟩

/-- One-dimensional dividend `p(x) = max(-x, 2x, 4x - 2)`. -/
@[expose] def cex17Exact_p : TropPoly 1 := ⟨3, ![![-1], ![2], ![4]], ![0, 0, -2]⟩

theorem cex17Exact_p_def : cex17Exact_p = ⟨3, ![![-1], ![2], ![4]], ![0, 0, -2]⟩ := (rfl)

/-- One-dimensional divisor `d(x) = max(0, 2x)`. -/
@[expose] def cex17Exact_d : TropPoly 1 := ⟨2, ![![0], ![2]], ![0, 0]⟩

theorem cex17Exact_d_def : cex17Exact_d = ⟨2, ![![0], ![2]], ![0, 0]⟩ := (rfl)

/-- Exact quotient `q(x) = max(-x, 0, 2x - 2)` of `cex17Exact_p` divided by `cex17Exact_d`. -/
@[expose] def cex17Exact_q : TropPoly 1 := ⟨3, ![![-1], ![0], ![2]], ![0, 0, -2]⟩

theorem cex17Exact_q_def : cex17Exact_q = ⟨3, ![![-1], ![0], ![2]], ![0, 0, -2]⟩ := (rfl)

/-- Counterexample showing that even when `R(p, d₁) = ⊥` and `R(p, d₂) = ⊥` everywhere,
`Q(p, d₁ + d₂)` can be strictly smaller than `Q(p, d₁) + Q(p, d₂) - p`: at `x = 0`,
`Q(p, d₁ + d₂)(0) = -1 < 0 = Q(p, d₁)(0) + Q(p, d₂)(0) - p(0)`. -/
theorem counterexample_ineqProp_17_exact :
    let p := cex17Exact_p; let d₁ := cex17Exact_d; let d₂ := cex17Exact_d
    0 < d₁.numTerms ∧ 0 < d₂.numTerms ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly p d₁).eval x = ⊥) ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly p d₂).eval x = ⊥) ∧
      ∃ (hp : 0 < p.numTerms) (hq1 : 0 < (quotientPoly p d₁).numTerms)
        (hq2 : 0 < (quotientPoly p d₂).numTerms)
        (hq12 : 0 < (quotientPoly p (d₁.add d₂)).numTerms),
        IsNontrivialDivision p (d₁.add d₂) ∧
          (quotientPoly p d₁).evalReal hq1 0 = 0 ∧ (quotientPoly p d₂).evalReal hq2 0 = 0 ∧
          p.evalReal hp 0 = 0 ∧ (quotientPoly p (d₁.add d₂)).evalReal hq12 0 = -1 ∧
          ¬ ((quotientPoly p d₁).evalReal hq1 0 + (quotientPoly p d₂).evalReal hq2 0 -
              p.evalReal hp 0 ≤ (quotientPoly p (d₁.add d₂)).evalReal hq12 0) := by
  dsimp only
  have hp : 0 < cex17Exact_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < cex17Exact_d.numTerms := Nat.zero_lt_succ _
  have hq0 : 0 < cex17Exact_q.numTerms := Nat.zero_lt_succ _
  have hd12 : 0 < (cex17Exact_d.add cex17Exact_d).numTerms := Nat.mul_pos hd hd
  have hexact : ∀ v : Fin 1 → ℝ,
      cex17Exact_q.eval v + cex17Exact_d.eval v = cex17Exact_p.eval v := fun v ↦ by
    let x := v 0; rw [eq_vec1 v]
    change cex17Exact_q.eval ![x] + cex17Exact_d.eval ![x] = cex17Exact_p.eval ![x]
    rw [← cex17Exact_q.coe_evalReal hq0, ← cex17Exact_d.coe_evalReal hd,
      ← cex17Exact_p.coe_evalReal hp, ← WithBot.coe_add, WithBot.coe_inj]
    refine le_antisymm ?_ ((evalReal_le_iff_terms cex17Exact_p hp ![x] _).mpr fun i ↦ ?_)
    · obtain ⟨k, hk⟩ := cex17Exact_q.exists_term_eq_evalReal hq0 ![x]
      obtain ⟨j, hj⟩ := cex17Exact_d.exists_term_eq_evalReal hd ![x]; rw [← hk, ← hj]
      have hp0 := term_val_le_evalReal cex17Exact_p hp ⟨0, by decide⟩ ![x] (-x)
        (by simp [cex17Exact_p])
      have hp1 := term_val_le_evalReal cex17Exact_p hp ⟨1, by decide⟩ ![x] (2 * x)
        (by simp [cex17Exact_p])
      have hp2 := term_val_le_evalReal cex17Exact_p hp ⟨2, by decide⟩ ![x] (4 * x - 2)
        (by simp [cex17Exact_p]; ring)
      rcases le_total x 0 with h0 | h0
      · fin_cases k <;> fin_cases j <;> simp [cex17Exact_q, cex17Exact_d] <;> linarith
      rcases le_total x 1 with h1 | h1 <;>
        fin_cases k <;> fin_cases j <;> simp [cex17Exact_q, cex17Exact_d] <;> linarith
    · have hq_t0 := term_val_le_evalReal cex17Exact_q hq0 ⟨0, by decide⟩ ![x] (-x)
        (by simp [cex17Exact_q])
      have hq_t1 := term_val_le_evalReal cex17Exact_q hq0 ⟨1, by decide⟩ ![x] 0
        (by simp [cex17Exact_q])
      have hq_t2 := term_val_le_evalReal cex17Exact_q hq0 ⟨2, by decide⟩ ![x] (2 * x - 2)
        (by simp [cex17Exact_q]; ring)
      have hd_t0 := term_val_le_evalReal cex17Exact_d hd ⟨0, by decide⟩ ![x] 0
        (by simp [cex17Exact_d])
      have hd_t1 := term_val_le_evalReal cex17Exact_d hd ⟨1, by decide⟩ ![x] (2 * x)
        (by simp [cex17Exact_d])
      fin_cases i <;> simp [cex17Exact_p] <;> linarith
  have hpair := isDivisionPair_of_add_eq hd hexact
  have hr_bot : ∀ x : Fin 1 → ℝ, (remainderPoly cex17Exact_p cex17Exact_d).eval x = ⊥ :=
    fun x ↦ (hpair.eval_eq_remainderPoly hd x).symm.trans (TropPoly.eval_bot x)
  have hq_eval0 : (quotientPoly cex17Exact_p cex17Exact_d).eval 0 = ((0 : ℝ) : WithBot ℝ) := by
    rw [← (isDivisionPair_iff.mp hpair).1.eval_eq_quotientPoly hd 0,
      ← cex17Exact_q.coe_evalReal hq0 0, WithBot.coe_inj]
    refine le_antisymm ((evalReal_le_iff_terms cex17Exact_q hq0 0 0).mpr fun k ↦ ?_)
      (term_val_le_evalReal cex17Exact_q hq0 ⟨1, by decide⟩ 0 0 (by simp [cex17Exact_q]))
    fin_cases k <;> simp [cex17Exact_q]
  have hq := numTerms_pos_of_coe_le_eval hq_eval0.symm.le
  have hq_val0 : (quotientPoly cex17Exact_p cex17Exact_d).evalReal hq 0 = 0 :=
    WithBot.coe_inj.mp (((quotientPoly cex17Exact_p cex17Exact_d).coe_evalReal hq 0).trans
      hq_eval0)
  have hmon : ∀ v : Fin 1 → ℝ,
      (TropPoly.monomial ![-1] (-1)).eval v + (cex17Exact_d.add cex17Exact_d).eval v ≤
        cex17Exact_p.eval v :=
    eval_add_le_of_evalReal_1d hp hd12 (by simp) fun x ↦ by
      rw [TropPoly.evalReal_monomial, TropPoly.evalReal_add cex17Exact_d cex17Exact_d hd hd hd12]
      obtain ⟨j, hj⟩ := cex17Exact_d.exists_term_eq_evalReal hd ![x]; rw [← hj]
      have hp0 := term_val_le_evalReal cex17Exact_p hp ⟨0, by decide⟩ ![x] (-x)
        (by simp [cex17Exact_p])
      have hp1 := term_val_le_evalReal cex17Exact_p hp ⟨1, by decide⟩ ![x] (2 * x)
        (by simp [cex17Exact_p])
      have hp2 := term_val_le_evalReal cex17Exact_p hp ⟨2, by decide⟩ ![x] (4 * x - 2)
        (by simp [cex17Exact_p]; ring)
      simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      rcases le_total x 0 with h0 | h0
      · fin_cases j <;> simp [cex17Exact_d] <;> linarith
      rcases le_total x 1 with h1 | h1 <;> fin_cases j <;> simp [cex17Exact_d] <;> linarith
  have hlb12 : ((-1 : ℝ) : WithBot ℝ) ≤
      (quotientPoly cex17Exact_p (cex17Exact_d.add cex17Exact_d)).eval 0 := by
    simpa using le_eval_quotientPoly_of_add_le hd12 hmon 0
  have hq12 := numTerms_pos_of_coe_le_eval hlb12
  have hq12_ub : (quotientPoly cex17Exact_p (cex17Exact_d.add cex17Exact_d)).evalReal hq12 0 ≤
      -1 := by
    let q12 := quotientPoly cex17Exact_p (cex17Exact_d.add cex17Exact_d)
    refine (evalReal_le_iff_terms q12 hq12 0 (-1)).mpr fun k ↦ ?_
    let a := q12.slope k 0; let b := q12.intercept k
    have hterm_le : ∀ t : ℝ, a * t + b + 2 * cex17Exact_d.evalReal hd ![t] ≤
        cex17Exact_p.evalReal hp ![t] := fun t ↦ by
      have h := eval_quotientPoly_add_le cex17Exact_p (cex17Exact_d.add cex17Exact_d) hd12 ![t]
      rw [← q12.coe_evalReal hq12 ![t], TropPoly.eval_add, ← cex17Exact_d.coe_evalReal hd ![t],
        ← cex17Exact_p.coe_evalReal hp ![t], ← WithBot.coe_add, ← WithBot.coe_add,
        WithBot.coe_le_coe] at h
      have hk := q12.term_le_evalReal hq12 k ![t]
      simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero] at hk
      dsimp only [a, b]; linarith
    have h_at1 : a + b ≤ -2 := by
      have hd1 := term_val_le_evalReal cex17Exact_d hd ⟨1, by decide⟩ ![1] 2
        (by simp [cex17Exact_d])
      have hp1 := (evalReal_le_iff_terms cex17Exact_p hp ![1] 2).mpr fun i ↦ by
        fin_cases i <;> simp [cex17Exact_p] <;> norm_num
      linarith [hterm_le 1]
    have ha_ge : -1 ≤ a := by
      by_contra ha_lt; push Not at ha_lt
      let t := (|b| + 1) / (-1 - a)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      have hd_neg := term_val_le_evalReal cex17Exact_d hd ⟨0, by decide⟩ ![-t] 0
        (by simp [cex17Exact_d])
      have hp_neg := (evalReal_le_iff_terms cex17Exact_p hp ![-t] t).mpr fun i ↦ by
        fin_cases i <;> simp [cex17Exact_p] <;> linarith
      have h_att := hterm_le (-t)
      have hmul : (-1 - a) * t = |b| + 1 := mul_div_cancel₀ _ (by linarith)
      have habs : -b ≤ |b| := neg_le_abs b
      have hlin : a * (-t) + b - t = b + (-1 - a) * t := by ring
      linarith
    simp only [dotProduct, Fin.sum_univ_one, Pi.zero_apply, mul_zero, zero_add]
    change b ≤ -1; linarith
  have hq12_val :
      (quotientPoly cex17Exact_p (cex17Exact_d.add cex17Exact_d)).evalReal hq12 0 = -1 := by
    refine le_antisymm hq12_ub ?_
    rwa [← (quotientPoly cex17Exact_p (cex17Exact_d.add cex17Exact_d)).coe_evalReal hq12 0,
      WithBot.coe_le_coe] at hlb12
  have hp_zero : cex17Exact_p.evalReal hp 0 = 0 := by
    refine le_antisymm ((evalReal_le_iff_terms cex17Exact_p hp 0 0).mpr fun i ↦ ?_)
      (term_val_le_evalReal cex17Exact_p hp ⟨0, by decide⟩ 0 0 (by simp [cex17Exact_p]))
    fin_cases i <;> simp [cex17Exact_p]
  exact ⟨hd, hd, hr_bot, hr_bot, hp, hq, hq, hq12,
    isNontrivialDivision_of_coe_le_eval hd12 hlb12, hq_val0, hq_val0, hp_zero, hq12_val,
    by rw [hq_val0, hp_zero, hq12_val]; norm_num⟩

/-- Before convexification, `Q(p, d₁) + Q(p, d₂) - p` is bounded above by the difference
`p - (d₁ + d₂)` everywhere in `EReal`. -/
theorem add_quotientPoly_sub_le_polyDiff_add {n : ℕ} {p d₁ d₂ : TropPoly n}
    (hp : 0 < p.numTerms) (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms) (x : Fin n → ℝ) :
    (quotientPoly p d₁).evalEReal x + (quotientPoly p d₂).evalEReal x -
        ((p.evalReal hp x : ℝ) : EReal) ≤
      polyDiff p (d₁.add d₂) (Nat.mul_pos hd₁ hd₂) x := by
  rcases eq_or_ne (quotientPoly p d₁).numTerms 0 with hq₁0 | hq₁_ne
  · rw [TropPoly.evalEReal_eq_bot_iff.mpr hq₁0]; simp [sub_eq_add_neg]
  · rcases eq_or_ne (quotientPoly p d₂).numTerms 0 with hq₂0 | hq₂_ne
    · rw [TropPoly.evalEReal_eq_bot_iff.mpr hq₂0]; simp [sub_eq_add_neg]
    · have hq₁ : 0 < (quotientPoly p d₁).numTerms := Nat.pos_of_ne_zero hq₁_ne
      have hq₂ : 0 < (quotientPoly p d₂).numTerms := Nat.pos_of_ne_zero hq₂_ne
      have hd₁₂ : 0 < (d₁.add d₂).numTerms := Nat.mul_pos hd₁ hd₂
      rw [(quotientPoly p d₁).evalEReal_eq_coe_evalReal hq₁ x,
        (quotientPoly p d₂).evalEReal_eq_coe_evalReal hq₂ x,
        ← coe_polyDiffReal p (d₁.add d₂) hp hd₁₂ x, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, polyDiffReal_def, TropPoly.evalReal_add d₁ d₂ hd₁ hd₂ hd₁₂ x]
      have h₁ := eval_quotientPoly_add_le p d₁ hd₁ x
      have h₂ := eval_quotientPoly_add_le p d₂ hd₂ x
      rw [← (quotientPoly p d₁).coe_evalReal hq₁ x, ← d₁.coe_evalReal hd₁ x,
        ← p.coe_evalReal hp x, ← WithBot.coe_add, WithBot.coe_le_coe] at h₁
      rw [← (quotientPoly p d₂).coe_evalReal hq₂ x, ← d₂.coe_evalReal hd₂ x,
        ← p.coe_evalReal hp x, ← WithBot.coe_add, WithBot.coe_le_coe] at h₂
      linarith

/-- Sharp convex-envelope repair for divisor sums: `Q(p, d₁ + d₂)` dominates the
Legendre–Fenchel biconjugate `(Q(p, d₁) + Q(p, d₂) - p)^{\star\star}` everywhere. -/
theorem quotientPoly_add_divisor_ge_convexBiconj {n : ℕ} {p d₁ d₂ : TropPoly n}
    (hp : 0 < p.numTerms) (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms) (x : Fin n → ℝ) :
    convexBiconj
        (fun y ↦ (quotientPoly p d₁).evalEReal y + (quotientPoly p d₂).evalEReal y -
          ((p.evalReal hp y : ℝ) : EReal)) x ≤
      (quotientPoly p (d₁.add d₂)).evalEReal x := by
  rw [quotientPoly_evalEReal_eq_convexBiconj p (d₁.add d₂) (Nat.mul_pos hd₁ hd₂) x]
  exact convexBiconj_mono (fun y ↦ add_quotientPoly_sub_le_polyDiff_add hp hd₁ hd₂ y) x

/-- When `R(p, d₁)`, `R(p, d₂)`, and `R(p, d₁ + d₂)` are all identically `⊥`,
`Q(p, d₁ + d₂) = Q(p, d₁) + Q(p, d₂) - p` holds with equality everywhere. -/
theorem quotientPoly_add_divisor_eq_of_all_remainder_bot {n : ℕ} {p d₁ d₂ : TropPoly n}
    (hp : 0 < p.numTerms) (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms)
    (hr₁ : ∀ x : Fin n → ℝ, (remainderPoly p d₁).eval x = ⊥)
    (hr₂ : ∀ x : Fin n → ℝ, (remainderPoly p d₂).eval x = ⊥)
    (hr₁₂ : ∀ x : Fin n → ℝ, (remainderPoly p (d₁.add d₂)).eval x = ⊥)
    (x : Fin n → ℝ) :
    (quotientPoly p (d₁.add d₂)).evalEReal x =
      (quotientPoly p d₁).evalEReal x + (quotientPoly p d₂).evalEReal x -
        ((p.evalReal hp x : ℝ) : EReal) := by
  have hd₁₂ : 0 < (d₁.add d₂).numTerms := Nat.mul_pos hd₁ hd₂
  have heq_pos : ∀ {d : TropPoly n} (hd : 0 < d.numTerms),
      (∀ y : Fin n → ℝ, (remainderPoly p d).eval y = ⊥) →
        ∃ hq : 0 < (quotientPoly p d).numTerms,
          (quotientPoly p d).evalReal hq x + d.evalReal hd x = p.evalReal hp x := by
    intro d hd hr
    have heq := eval_quotientPoly_add_eq_of_remainder_bot hd hr x
    have hq : 0 < (quotientPoly p d).numTerms := by
      by_contra h0
      rw [TropPoly.eval_eq_bot_iff.mpr (Nat.eq_zero_of_not_pos h0), WithBot.bot_add,
        ← p.coe_evalReal hp x] at heq
      exact WithBot.bot_ne_coe heq
    rw [← (quotientPoly p d).coe_evalReal hq x, ← d.coe_evalReal hd x,
      ← p.coe_evalReal hp x, ← WithBot.coe_add, WithBot.coe_inj] at heq
    exact ⟨hq, heq⟩
  obtain ⟨hq₁, heq₁⟩ := heq_pos hd₁ hr₁
  obtain ⟨hq₂, heq₂⟩ := heq_pos hd₂ hr₂
  obtain ⟨hq₁₂, heq₁₂⟩ := heq_pos hd₁₂ hr₁₂
  rw [TropPoly.evalReal_add d₁ d₂ hd₁ hd₂ hd₁₂ x] at heq₁₂
  rw [(quotientPoly p (d₁.add d₂)).evalEReal_eq_coe_evalReal hq₁₂ x,
    (quotientPoly p d₁).evalEReal_eq_coe_evalReal hq₁ x,
    (quotientPoly p d₂).evalEReal_eq_coe_evalReal hq₂ x,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  linarith

/-! ### 5. Composite-Divisor Maximum Counterexample and Exact Biconjugate Identity -/

/-- One-dimensional dividend `p(x) = max(-x - 1, 0, x - 1)`. -/
@[expose] def cex18_p : TropPoly 1 := ⟨3, ![![-1], ![0], ![1]], ![-1, 0, -1]⟩

theorem cex18_p_def : cex18_p = ⟨3, ![![-1], ![0], ![1]], ![-1, 0, -1]⟩ := (rfl)

/-- One-dimensional monomial divisor `d₁(x) = -x`. -/
@[expose] def cex18_d₁ : TropPoly 1 := TropPoly.monomial ![-1] 0

theorem cex18_d₁_def : cex18_d₁ = TropPoly.monomial ![-1] 0 := (rfl)

/-- One-dimensional monomial divisor `d₂(x) = x`. -/
@[expose] def cex18_d₂ : TropPoly 1 := TropPoly.monomial ![1] 0

theorem cex18_d₂_def : cex18_d₂ = TropPoly.monomial ![1] 0 := (rfl)

/-- Counterexample showing that `Q(p, d₁) ∧ Q(p, d₂) ≤ Q(p, d₁ ∨ d₂)` fails even when
`R(p, d₁) = ⊥` and `R(p, d₂) = ⊥`: at `x = 0`, `Q(p, d₁)(0) ∧ Q(p, d₂)(0) = 0`, whereas
`Q(p, d₁ ∨ d₂)(0) = -1`. -/
theorem counterexample_ineqProp_18 :
    let p := cex18_p; let d₁ := cex18_d₁; let d₂ := cex18_d₂
    0 < p.numTerms ∧ 0 < d₁.numTerms ∧ 0 < d₂.numTerms ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly p d₁).eval x = ⊥) ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly p d₂).eval x = ⊥) ∧
      IsNontrivialDivision p (d₁.sup d₂) ∧
      (quotientPoly p (d₁.sup d₂)).eval 0 = ((-1 : ℝ) : WithBot ℝ) ∧
      (quotientPoly p d₁).eval 0 = ((0 : ℝ) : WithBot ℝ) ∧
      (quotientPoly p d₂).eval 0 = ((0 : ℝ) : WithBot ℝ) ∧
      ¬ ((quotientPoly p d₁).eval 0 ⊓ (quotientPoly p d₂).eval 0 ≤
          (quotientPoly p (d₁.sup d₂)).eval 0) := by
  dsimp only
  have hp : 0 < cex18_p.numTerms := Nat.zero_lt_succ _
  have hd₁ : 0 < cex18_d₁.numTerms := by simp [cex18_d₁]
  have hd₂ : 0 < cex18_d₂.numTerms := by simp [cex18_d₂]
  have hd12 : 0 < (cex18_d₁.sup cex18_d₂).numTerms := Nat.add_pos_left hd₁ _
  have hneg1 : (-![-1] : Fin 1 → ℝ) = ![1] := by ext k; rw [Subsingleton.elim k 0]; simp
  have hneg2 : (-![1] : Fin 1 → ℝ) = ![-1] := by ext k; rw [Subsingleton.elim k 0]; simp
  let q₁ := cex18_p.add (TropPoly.monomial ![1] 0)
  let q₂ := cex18_p.add (TropPoly.monomial ![-1] 0)
  have hpair₁ : IsDivisionPair cex18_p cex18_d₁ q₁ (TropPoly.bot 1) :=
    isDivisionPair_of_add_eq hd₁ fun x ↦ by
      simp only [q₁, cex18_d₁, TropPoly.eval_add]
      simpa [hneg1] using add_eval_monomial_neg_cancel_swap (cex18_p.eval x) ![-1] 0 x
  have hpair₂ : IsDivisionPair cex18_p cex18_d₂ q₂ (TropPoly.bot 1) :=
    isDivisionPair_of_add_eq hd₂ fun x ↦ by
      simp only [q₂, cex18_d₂, TropPoly.eval_add]
      simpa [hneg2] using add_eval_monomial_neg_cancel_swap (cex18_p.eval x) ![1] 0 x
  have hr₁ : ∀ x : Fin 1 → ℝ, (remainderPoly cex18_p cex18_d₁).eval x = ⊥ :=
    fun x ↦ (hpair₁.eval_eq_remainderPoly hd₁ x).symm.trans (TropPoly.eval_bot x)
  have hr₂ : ∀ x : Fin 1 → ℝ, (remainderPoly cex18_p cex18_d₂).eval x = ⊥ :=
    fun x ↦ (hpair₂.eval_eq_remainderPoly hd₂ x).symm.trans (TropPoly.eval_bot x)
  have hp_zero : cex18_p.eval 0 = ((0 : ℝ) : WithBot ℝ) := by
    rw [← cex18_p.coe_evalReal hp 0, WithBot.coe_inj]
    exact le_antisymm
      ((evalReal_le_iff_terms cex18_p hp 0 0).mpr fun i ↦ by fin_cases i <;> simp [cex18_p])
      (term_val_le_evalReal cex18_p hp ⟨1, by decide⟩ 0 0 (by simp [cex18_p]))
  have hq₁_0 : (quotientPoly cex18_p cex18_d₁).eval 0 = ((0 : ℝ) : WithBot ℝ) := by
    rw [← (isDivisionPair_iff.mp hpair₁).1.eval_eq_quotientPoly hd₁ 0]; simp [q₁, hp_zero]
  have hq₂_0 : (quotientPoly cex18_p cex18_d₂).eval 0 = ((0 : ℝ) : WithBot ℝ) := by
    rw [← (isDivisionPair_iff.mp hpair₂).1.eval_eq_quotientPoly hd₂ 0]; simp [q₂, hp_zero]
  have hconst : ∀ v : Fin 1 → ℝ,
      (TropPoly.const 1 (-1)).eval v + (cex18_d₁.sup cex18_d₂).eval v ≤ cex18_p.eval v :=
    fun v ↦ by
      let x := v 0; rw [eq_vec1 v]
      change (TropPoly.const 1 (-1)).eval ![x] + (cex18_d₁.sup cex18_d₂).eval ![x] ≤
        cex18_p.eval ![x]
      rw [TropPoly.eval_const, TropPoly.eval_sup, cex18_d₁, cex18_d₂,
        TropPoly.eval_monomial, TropPoly.eval_monomial, ← WithBot.coe_max, ← WithBot.coe_add,
        ← cex18_p.coe_evalReal hp ![x], WithBot.coe_le_coe]
      have hp0 := term_val_le_evalReal cex18_p hp ⟨0, by decide⟩ ![x] (-x - 1)
        (by simp [cex18_p]; ring)
      have hp2 := term_val_le_evalReal cex18_p hp ⟨2, by decide⟩ ![x] (x - 1)
        (by simp [cex18_p]; ring)
      simp only [Matrix.cons_val_zero, dotProduct, Fin.sum_univ_one]
      rcases max_choice (-1 * x + 0) (1 * x + 0) with hm | hm <;> rw [hm] <;> linarith
  have hlb12 : ((-1 : ℝ) : WithBot ℝ) ≤
      (quotientPoly cex18_p (cex18_d₁.sup cex18_d₂)).eval 0 := by
    simpa using le_eval_quotientPoly_of_add_le hd12 hconst 0
  have hq12 := numTerms_pos_of_coe_le_eval hlb12
  have hp_neg1 : cex18_p.evalReal hp ![-1] ≤ 0 :=
    (evalReal_le_iff_terms cex18_p hp ![-1] 0).mpr fun i ↦ by fin_cases i <;> simp [cex18_p]
  have hp_pos1 : cex18_p.evalReal hp ![1] ≤ 0 :=
    (evalReal_le_iff_terms cex18_p hp ![1] 0).mpr fun i ↦ by fin_cases i <;> simp [cex18_p]
  have hd_neg1 : 1 ≤ (cex18_d₁.sup cex18_d₂).evalReal hd12 ![-1] := by
    rw [← WithBot.coe_le_coe, (cex18_d₁.sup cex18_d₂).coe_evalReal hd12 ![-1], TropPoly.eval_sup]
    exact le_sup_of_le_left (by simp [cex18_d₁])
  have hd_pos1 : 1 ≤ (cex18_d₁.sup cex18_d₂).evalReal hd12 ![1] := by
    rw [← WithBot.coe_le_coe, (cex18_d₁.sup cex18_d₂).coe_evalReal hd12 ![1], TropPoly.eval_sup]
    exact le_sup_of_le_right (by simp [cex18_d₂])
  have hq12_0 : (quotientPoly cex18_p (cex18_d₁.sup cex18_d₂)).eval 0 =
      ((-1 : ℝ) : WithBot ℝ) := by
    rw [← (quotientPoly cex18_p (cex18_d₁.sup cex18_d₂)).coe_evalReal hq12 0, WithBot.coe_inj]
    exact quotientPoly_evalReal_zero_eq_of_pm_one hp hd12 hq12 hlb12 (by linarith) (by linarith)
  refine ⟨hp, hd₁, hd₂, hr₁, hr₂, isNontrivialDivision_of_coe_le_eval hd12 hlb12,
    hq12_0, hq₁_0, hq₂_0, ?_⟩
  rw [hq₁_0, hq₂_0, hq12_0, inf_idem, WithBot.coe_le_coe]; norm_num

/-- Sharp reverse inequality for a maximum of divisors: `Q(p, d₁ ∨ d₂)` never exceeds the
pointwise infimum `Q(p, d₁) ∧ Q(p, d₂)`. -/
theorem quotientPoly_sup_divisor_le_inf {n : ℕ} (p : TropPoly n) {d₁ d₂ : TropPoly n}
    (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms) (x : Fin n → ℝ) :
    (quotientPoly p (d₁.sup d₂)).eval x ≤
      (quotientPoly p d₁).eval x ⊓ (quotientPoly p d₂).eval x :=
  le_inf
    (quotientPoly_anti_right p hd₁ (Nat.add_pos_left hd₁ _) (fun y ↦ by simp) x)
    (quotientPoly_anti_right p hd₂ (Nat.add_pos_left hd₁ _) (fun y ↦ by simp) x)

/-- Exact convex-envelope identity for a maximum of divisors: `Q(p, d₁ ∨ d₂)` equals the
Legendre–Fenchel biconjugate `(Q(p, d₁) ∧ Q(p, d₂))^{\star\star}` everywhere. -/
theorem quotientPoly_sup_divisor_eq_convexBiconj_inf {n : ℕ} (p : TropPoly n)
    {d₁ d₂ : TropPoly n} (hd₁ : 0 < d₁.numTerms) (hd₂ : 0 < d₂.numTerms) (x : Fin n → ℝ) :
    (quotientPoly p (d₁.sup d₂)).evalEReal x =
      convexBiconj
        (fun y ↦ (quotientPoly p d₁).evalEReal y ⊓ (quotientPoly p d₂).evalEReal y) x := by
  let hd₁₂ : 0 < (d₁.sup d₂).numTerms := Nat.add_pos_left hd₁ _
  let g : (Fin n → ℝ) → EReal :=
    fun y ↦ (quotientPoly p d₁).evalEReal y ⊓ (quotientPoly p d₂).evalEReal y
  refine le_antisymm ?_ ?_
  · let q := quotientPoly p (d₁.sup d₂)
    rcases eq_or_ne q.numTerms 0 with hq0 | hq_ne
    · rw [TropPoly.evalEReal_eq_bot_iff.mpr hq0]; exact bot_le
    · have hq : 0 < q.numTerms := Nat.pos_of_ne_zero hq_ne
      obtain ⟨k, hk⟩ := q.exists_term_eq_evalReal hq x
      rw [q.evalEReal_eq_coe_evalReal hq x, ← hk]
      refine coe_affine_le_convexBiconj (fun y ↦ ?_) x
      have hterm : ((dotProduct (q.slope k) y + q.intercept k : ℝ) : EReal) ≤ q.evalEReal y := by
        rw [q.evalEReal_eq_coe_evalReal hq y, EReal.coe_le_coe_iff]
        exact q.term_le_evalReal hq k y
      have h := quotientPoly_sup_divisor_le_inf p hd₁ hd₂ y
      exact hterm.trans (le_inf
        (TropPoly.evalEReal_le_evalEReal_iff.mpr (h.trans inf_le_left))
        (TropPoly.evalEReal_le_evalEReal_iff.mpr (h.trans inf_le_right)))
  · rw [quotientPoly_evalEReal_eq_convexBiconj p (d₁.sup d₂) hd₁₂ x]
    refine convexBiconj_mono (fun y ↦ ?_) x
    have hsup := TropPoly.evalReal_sup d₁ d₂ hd₁ hd₂ hd₁₂ y
    rcases max_choice (d₁.evalReal hd₁ y) (d₂.evalReal hd₂ y) with hm | hm
    · have hdiff : polyDiff p (d₁.sup d₂) hd₁₂ y = polyDiff p d₁ hd₁ y := by
        rw [polyDiff_def, polyDiff_def, hsup, hm]
      exact inf_le_left.trans ((quotientPoly_evalEReal_eq_convexBiconj p d₁ hd₁ y).trans_le
        ((convexBiconj_le _ y).trans_eq hdiff.symm))
    · have hdiff : polyDiff p (d₁.sup d₂) hd₁₂ y = polyDiff p d₂ hd₂ y := by
        rw [polyDiff_def, polyDiff_def, hsup, hm]
      exact inf_le_right.trans ((quotientPoly_evalEReal_eq_convexBiconj p d₂ hd₂ y).trans_le
        ((convexBiconj_le _ y).trans_eq hdiff.symm))

/-! ### 6. Monomial Translation Identities -/

/-- Adding a tropical monomial `s(x) = aᵀ x + b` to the dividend shifts the tropical quotient by
`s`: `Q(p + s, d) = Q(p, d) + s`. -/
theorem quotientPoly_add_monomial_left {n : ℕ} (p : TropPoly n) {d : TropPoly n}
    (hd : 0 < d.numTerms) (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (quotientPoly (p.add (TropPoly.monomial a b)) d).eval x =
      (quotientPoly p d).eval x + (TropPoly.monomial a b).eval x := by
  let s := TropPoly.monomial a b; let neg_s := TropPoly.monomial (-a) (-b)
  refine le_antisymm ?_ ?_
  · have hq'' : ∀ y : Fin n → ℝ,
        ((quotientPoly (p.add s) d).add neg_s).eval y + d.eval y ≤ p.eval y := fun y ↦ by
      rw [TropPoly.eval_add, add_right_comm]
      exact (add_le_add (eval_quotientPoly_add_le (p.add s) d hd y) le_rfl).trans_eq
        (by rw [TropPoly.eval_add]; exact add_eval_monomial_neg_cancel _ a b y)
    have hle := le_eval_quotientPoly_of_add_le hd hq'' x; rw [TropPoly.eval_add] at hle
    exact (add_eval_monomial_neg_cancel_swap _ a b x).symm.trans_le (add_le_add hle le_rfl)
  · have hq' : ∀ y : Fin n → ℝ,
        ((quotientPoly p d).add s).eval y + d.eval y ≤ (p.add s).eval y := fun y ↦ by
      rw [TropPoly.eval_add, TropPoly.eval_add, add_right_comm]
      exact add_le_add (eval_quotientPoly_add_le p d hd y) le_rfl
    have h := le_eval_quotientPoly_of_add_le hd hq' x; rwa [TropPoly.eval_add] at h

/-- Subtracting a tropical monomial `s(x) = aᵀ x + b` from the divisor shifts the tropical
quotient by `+ s`: `Q(p, d - s) = Q(p, d) + s`. -/
theorem quotientPoly_sub_monomial_right {n : ℕ} (p : TropPoly n) {d : TropPoly n}
    (hd : 0 < d.numTerms) (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (quotientPoly p (d.add (TropPoly.monomial (-a) (-b)))).eval x =
      (quotientPoly p d).eval x + (TropPoly.monomial a b).eval x := by
  let s := TropPoly.monomial a b; let neg_s := TropPoly.monomial (-a) (-b)
  have hd_neg : 0 < (d.add neg_s).numTerms := Nat.mul_pos hd (by simp [neg_s])
  refine le_antisymm ?_ ?_
  · have hq'' : ∀ y : Fin n → ℝ,
        ((quotientPoly p (d.add neg_s)).add neg_s).eval y + d.eval y ≤ p.eval y := fun y ↦ by
      rw [TropPoly.eval_add, add_right_comm, add_assoc, ← TropPoly.eval_add]
      exact eval_quotientPoly_add_le p (d.add neg_s) hd_neg y
    have hle := le_eval_quotientPoly_of_add_le hd hq'' x; rw [TropPoly.eval_add] at hle
    exact (add_eval_monomial_neg_cancel_swap _ a b x).symm.trans_le (add_le_add hle le_rfl)
  · have hq' : ∀ y : Fin n → ℝ,
        ((quotientPoly p d).add s).eval y + (d.add neg_s).eval y ≤ p.eval y := fun y ↦ by
      rw [TropPoly.eval_add, TropPoly.eval_add, ← add_assoc,
        add_right_comm ((quotientPoly p d).eval y) (s.eval y) (d.eval y),
        add_eval_monomial_neg_cancel _ a b y]
      exact eval_quotientPoly_add_le p d hd y
    have h := le_eval_quotientPoly_of_add_le hd_neg hq' x; rwa [TropPoly.eval_add] at h

/-- Combined monomial-shift identity `Q(p + s, d) = Q(p, d) + s = Q(p, d - s)` for any tropical
monomial `s(x) = aᵀ x + b`. -/
theorem quotientPoly_monomial_shift_chain {n : ℕ} (p : TropPoly n) {d : TropPoly n}
    (hd : 0 < d.numTerms) (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (quotientPoly (p.add (TropPoly.monomial a b)) d).eval x =
        (quotientPoly p d).eval x + (TropPoly.monomial a b).eval x ∧
      (quotientPoly p d).eval x + (TropPoly.monomial a b).eval x =
        (quotientPoly p (d.add (TropPoly.monomial (-a) (-b)))).eval x :=
  ⟨quotientPoly_add_monomial_left p hd a b x,
    (quotientPoly_sub_monomial_right p hd a b x).symm⟩

end Papers.arxiv_2306_15157
