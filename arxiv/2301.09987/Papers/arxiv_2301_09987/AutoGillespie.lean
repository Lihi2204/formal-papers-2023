module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.ReactionNetworks

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# AutoGillespie Pseudo-Channel Compression and Pseudo-Propensity Analysis

Formalizes the symbolic cross-negative monomial test and `2 |X|` / `4 |X|` pseudo-channel
propensity compression of the AutoGillespie algorithm (Chapter 3, `chapter4.tex` §3.4, and
Appendix C) together with the discrete-size pseudo-propensity transition analysis on `{0, 1}²`
fast-species states (Appendix E) from Su Hyeong Lee, *Chemical Integration of ODEs using
Idealized Abstract Solutions* (`arXiv:2301.09987v1`).

## Main declarations

- `coordZeroIndicator`, `eval_monomial_coordZeroIndicator`,
  `isCrossNegativeMonomial_iff_neg_and_survives`.
- `totalProductionPropensity`, `totalConsumptionPropensity`,
  `totalProductionPropensity_sub_totalConsumptionPropensity`,
  `autoGillespie_pseudoChannel_card`, `autoGillespie_finset_pseudoChannel_card_le`.
- `IsNormalizedPropensity8`, `growthTendency`, `growthTendency_pos_iff`,
  `sum_growthTendency_four_states`.
- `netPropensityVec`, `y1StepProb`, `y2StepProb`, `pseudoTransitionProb`,
  `pseudoStateWeight`, `pseudoStateWeight_true_true`,
  `sum_pseudoTransitionProb_eq_one`, `sum_pseudoStateWeight_eq_four`,
  `weightedPseudoPropensityFlow`.

## Source correspondence

- `chapter4.tex` (, lines 185–215)
  and `appendix2.tex` (,
  lines 235–292):
  - Steps `(C4)–(C6)` (lines 260–266): `coordZeroIndicator`, `eval_monomial_coordZeroIndicator`,
    `isCrossNegativeMonomial_iff_neg_and_survives`.
  - Pseudo-reaction compression (lines 289–291): `totalProductionPropensity`,
    `totalConsumptionPropensity`, `totalProductionPropensity_sub_totalConsumptionPropensity`,
    `autoGillespie_pseudoChannel_card`, `autoGillespie_finset_pseudoChannel_card_le`.
- `appendix4andhalf.tex` (,
  lines 52–178):
  - Growth tendency and  (lines 92, 126–128): `growthTendency`,
    `growthTendency_pos_iff`, `sum_growthTendency_four_states`.
  - Net propensity and `{0, 1}²` pseudo-propensity weights (lines 132, 159–170):
    `netPropensityVec`, `pseudoTransitionProb`, `pseudoStateWeight`,
    `pseudoStateWeight_true_true`, `sum_pseudoTransitionProb_eq_one`,
    `sum_pseudoStateWeight_eq_four`, `weightedPseudoPropensityFlow`.

## Formalization Notes

None.
-/

public section

open Finset MvPolynomial

namespace Papers.arxiv_2301_09987

/-! ## 1. AutoGillespie Symbolic Cross-Negative Detection and Pseudo-Channel Compression -/

section AutoGillespie

variable {σ : Type*}

/-- Test point `x_s = 0` and `x_{s'} = 1` (`s' ≠ s`) used in step `(C5)` of AutoGillespie to
detect monomials independent of `X_s`. -/
def coordZeroIndicator [DecidableEq σ] (s : σ) (i : σ) : ℝ :=
  if i = s then 0 else 1

/-- Evaluating a unit monomial `x^α` at `coordZeroIndicator s` yields `1` when `α s = 0` and `0`
otherwise. -/
theorem eval_monomial_coordZeroIndicator [DecidableEq σ] (s : σ) (α : σ →₀ ℕ) :
    MvPolynomial.eval (coordZeroIndicator s) (MvPolynomial.monomial α 1) =
      if α s = 0 then 1 else 0 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  by_cases hαs : α s = 0
  · simp only [hαs, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases his : i = s
    · subst his; simp [hαs]
    · simp [coordZeroIndicator, his]
  · simp only [hαs, ↓reduceIte]
    have hmem : s ∈ α.support := Finsupp.mem_support_iff.mpr hαs
    exact Finset.prod_eq_zero hmem (by simp [coordZeroIndicator, zero_pow hαs])

/-- Step `(C4)–(C6)` characterization: a monomial `α` in `P s` is cross-negative iff its
coefficient is negative (`(C4)`) and its unit monomial survives evaluation at
`coordZeroIndicator s` (`(C5)`). -/
theorem isCrossNegativeMonomial_iff_neg_and_survives [DecidableEq σ]
    (P : PolyVectorField σ ℝ) (s : σ) (α : σ →₀ ℕ) :
    IsCrossNegativeMonomial P s α ↔
      (P s).coeff α < 0 ∧
        MvPolynomial.eval (coordZeroIndicator s) (MvPolynomial.monomial α 1) ≠ 0 := by
  rw [isCrossNegativeMonomial_iff_restrictCoordZero, coeff_restrictCoordZero,
    eval_monomial_coordZeroIndicator]
  by_cases hαs : α s = 0
  · simp [hαs]
  · simp [hαs]

section FiniteSpecies

variable [Fintype σ]

/-- Total production propensity `a_s⁺(x)` summing all positive monomial terms in `P s`. -/
noncomputable def totalProductionPropensity (P : PolyVectorField σ ℝ) (x : σ → ℝ) (s : σ) :
    ℝ := by
  classical
  exact ∑ α ∈ (P s).support with 0 < (P s).coeff α,
    (P s).coeff α * ∏ i : σ, x i ^ α i

/-- Total consumption propensity `a_s⁻(x)` summing magnitudes of negative monomial terms in
`P s`. -/
noncomputable def totalConsumptionPropensity (P : PolyVectorField σ ℝ) (x : σ → ℝ) (s : σ) :
    ℝ := by
  classical
  exact ∑ α ∈ (P s).support with (P s).coeff α < 0,
    (-(P s).coeff α) * ∏ i : σ, x i ^ α i

/-- The production pseudo-channel propensity is nonnegative on the nonnegative orthant `x ≥ 0`. -/
theorem totalProductionPropensity_nonneg (P : PolyVectorField σ ℝ) {x : σ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (s : σ) : 0 ≤ totalProductionPropensity P x s := by
  classical
  refine Finset.sum_nonneg fun α hα ↦ ?_
  rw [Finset.mem_filter] at hα
  exact mul_nonneg hα.2.le (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

/-- The consumption pseudo-channel propensity is nonnegative on `x ≥ 0`. -/
theorem totalConsumptionPropensity_nonneg (P : PolyVectorField σ ℝ) {x : σ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (s : σ) : 0 ≤ totalConsumptionPropensity P x s := by
  classical
  refine Finset.sum_nonneg fun α hα ↦ ?_
  rw [Finset.mem_filter] at hα
  exact mul_nonneg (neg_nonneg.mpr hα.2.le) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

/-- Grouping the canonically inverted reactions of `P` into production and consumption
pseudo-channels (`2 |σ|` channels total) preserves the exact net drift `eval x (P s)`. -/
theorem totalProductionPropensity_sub_totalConsumptionPropensity
    (P : PolyVectorField σ ℝ) (x : σ → ℝ) (s : σ) :
    totalProductionPropensity P x s - totalConsumptionPropensity P x s =
      MvPolynomial.eval x (P s) := by
  classical
  rw [MvPolynomial.eval_eq']
  simp only [totalProductionPropensity, totalConsumptionPropensity, neg_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hc_ne : (P s).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rcases lt_trichotomy ((P s).coeff α) 0 with hlt | heq | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte, hlt, zero_add]
  · exact absurd heq hc_ne
  · simp only [hgt, ↓reduceIte, not_lt.mpr hgt.le, add_zero]

/-- Pseudo-channel index type `σ × Bool` has cardinality `2 |σ|`. -/
theorem autoGillespie_pseudoChannel_card :
    Fintype.card (σ × Bool) = 2 * Fintype.card σ := by
  simp [mul_comm]

/-- For any subset `S₂ : Finset σ` of non-kinetic species adjoined by `Ψ_QSST` or `Ψ_Kow`, the
augmented pseudo-channel space `(σ ⊕ S₂) × Bool` has cardinality at most `4 |σ|`. -/
theorem autoGillespie_finset_pseudoChannel_card_le (S₂ : Finset σ) :
    Fintype.card ((σ ⊕ S₂) × Bool) ≤ 4 * Fintype.card σ := by
  have hle : S₂.card ≤ Fintype.card σ := S₂.card_le_univ
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
  omega

end FiniteSpecies

end AutoGillespie

/-! ## 2. Discrete-Size Pseudo-Propensity Analysis on `{0, 1}²` -/

section PseudoPropensity

/-- Predicate that `p : Fin 8 → ℝ` is a normalized 8-entry pseudo-propensity vector (`p_i ≥ 0` and
`∑ i, p_i = 1`), ordered as `(+X₁, -X₁, +X₂, -X₂, +Y₁, -Y₁, +Y₂, -Y₂)`. -/
def IsNormalizedPropensity8 (p : Fin 8 → ℝ) : Prop :=
  (∀ i : Fin 8, 0 ≤ p i) ∧ ∑ i : Fin 8, p i = 1

/-- Every entry of a normalized 8-propensity vector lies in `[0, 1]`. -/
theorem mem_Icc_of_isNormalizedPropensity8 {p : Fin 8 → ℝ} (hp : IsNormalizedPropensity8 p)
    (i : Fin 8) : 0 ≤ p i ∧ p i ≤ 1 := by
  refine ⟨hp.1 i, ?_⟩
  calc
    p i ≤ ∑ j : Fin 8, p j :=
      Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

/-- Logarithmic growth tendency `log(p₊ / p₋)` of a species from its addition and removal
pseudo-propensities. -/
noncomputable def growthTendency (pPlus pMinus : ℝ) : ℝ :=
  Real.log (pPlus / pMinus)

/-- For strictly positive addition and removal propensities, `growthTendency pPlus pMinus > 0` iff
addition propensity exceeds removal propensity (`pMinus < pPlus`). -/
theorem growthTendency_pos_iff {pPlus pMinus : ℝ} (hPlus : 0 < pPlus) (hMinus : 0 < pMinus) :
    0 < growthTendency pPlus pMinus ↔ pMinus < pPlus := by
  rw [growthTendency, Real.log_pos_iff (div_nonneg hPlus.le hMinus.le), one_lt_div hMinus]

/-- Summing unweighted logarithmic tendencies across the four binary fast-species states
`(Y₁, Y₂) ∈ Bool × Bool` collapses to the log-product ratio (`\eqref{confusing}`). -/
theorem sum_growthTendency_four_states (p : Bool × Bool → Fin 8 → ℝ)
    (hpos0 : ∀ s, 0 < p s 0) (hpos1 : ∀ s, 0 < p s 1) :
    growthTendency (p (true, true) 0) (p (true, true) 1) +
        growthTendency (p (true, false) 0) (p (true, false) 1) +
        growthTendency (p (false, true) 0) (p (false, true) 1) +
        growthTendency (p (false, false) 0) (p (false, false) 1) =
      Real.log
        ((p (true, true) 0 * p (true, false) 0 * p (false, true) 0 * p (false, false) 0) /
          (p (true, true) 1 * p (true, false) 1 * p (false, true) 1 * p (false, false) 1)) := by
  have hdiv (s : Bool × Bool) : 0 < p s 0 / p s 1 := div_pos (hpos0 s) (hpos1 s)
  simp only [growthTendency]
  rw [← Real.log_mul (hdiv (true, true)).ne' (hdiv (true, false)).ne',
    ← Real.log_mul (mul_pos (hdiv (true, true)) (hdiv (true, false))).ne'
      (hdiv (false, true)).ne',
    ← Real.log_mul
      (mul_pos (mul_pos (hdiv (true, true)) (hdiv (true, false))) (hdiv (false, true))).ne'
      (hdiv (false, false)).ne']
  congr 1
  ring

/-- Net slow-species propensity vector `(p₁ - p₂, p₃ - p₄)` at a coarse-grained grid vertex. -/
def netPropensityVec (p : Fin 8 → ℝ) : Fin 2 → ℝ :=
  ![p 0 - p 1, p 2 - p 3]

/-- One-step pseudo-propensity transition factor for `Y₁ ∈ {0, 1}` (`Bool`, with `true = 1` and
`false = 0`), using indices `4` (`p₅`, `+Y₁`) and `5` (`p₆`, `-Y₁`). -/
def y1StepProb (q : Fin 8 → ℝ) : Bool → Bool → ℝ
  | true, true => 1 - q 5
  | true, false => q 5
  | false, true => q 4
  | false, false => 1 - q 4

/-- One-step pseudo-propensity transition factor for `Y₂ ∈ {0, 1}` (`Bool`, with `true = 1` and
`false = 0`), using indices `6` (`p₇`, `+Y₂`) and `7` (`p₈`, `-Y₂`). -/
def y2StepProb (q : Fin 8 → ℝ) : Bool → Bool → ℝ
  | true, true => 1 - q 7
  | true, false => q 7
  | false, true => q 6
  | false, false => 1 - q 6

/-- Joint one-step pseudo-propensity transition weight from `src` to `dst` in `Bool × Bool`. -/
def pseudoTransitionProb (p : Bool × Bool → Fin 8 → ℝ) (src dst : Bool × Bool) : ℝ :=
  y1StepProb (p src) src.1 dst.1 * y2StepProb (p src) src.2 dst.2

/-- Total incoming pseudo-propensity state weight `∑ src, P(src → dst)` under a uniform prior over
immediately preceding `{0, 1}²` fast states. -/
def pseudoStateWeight (p : Bool × Bool → Fin 8 → ℝ) (dst : Bool × Bool) : ℝ :=
  ∑ src : Bool × Bool, pseudoTransitionProb p src dst

/-- Explicit formula for the `(Y₁, Y₂) = (1, 1)` state weight (`(true, true)`), matching equation
`(1 - p₆(1,1))(1 - p₈(1,1)) + (1 - p₆(1,0)) p₇(1,0) + p₅(0,1)(1 - p₈(0,1)) + p₅(0,0) p₇(0,0)` in
`appendix4andhalf.tex` (line 167). -/
theorem pseudoStateWeight_true_true (p : Bool × Bool → Fin 8 → ℝ) :
    pseudoStateWeight p (true, true) =
      (1 - p (true, true) 5) * (1 - p (true, true) 7) +
        (1 - p (true, false) 5) * p (true, false) 6 +
        p (false, true) 4 * (1 - p (false, true) 7) +
        p (false, false) 4 * p (false, false) 6 := by
  simp only [pseudoStateWeight, Fintype.sum_prod_type, Fintype.sum_bool, pseudoTransitionProb,
    y1StepProb, y2StepProb]
  ring

/-- Every pseudo-propensity transition weight is nonnegative when `p src` is normalized. -/
theorem pseudoTransitionProb_nonneg {p : Bool × Bool → Fin 8 → ℝ} {src : Bool × Bool}
    (hp : IsNormalizedPropensity8 (p src)) (dst : Bool × Bool) :
    0 ≤ pseudoTransitionProb p src dst := by
  have h4 := mem_Icc_of_isNormalizedPropensity8 hp 4
  have h5 := mem_Icc_of_isNormalizedPropensity8 hp 5
  have h6 := mem_Icc_of_isNormalizedPropensity8 hp 6
  have h7 := mem_Icc_of_isNormalizedPropensity8 hp 7
  rcases src with ⟨u₁, u₂⟩
  rcases dst with ⟨v₁, v₂⟩
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
    dsimp only [pseudoTransitionProb, y1StepProb, y2StepProb] <;>
    exact mul_nonneg (by linarith) (by linarith)

/-- From every preceding state `src ∈ Bool × Bool`, the four outgoing pseudo-propensity transition
weights sum to `1`. -/
theorem sum_pseudoTransitionProb_eq_one (p : Bool × Bool → Fin 8 → ℝ) (src : Bool × Bool) :
    ∑ dst : Bool × Bool, pseudoTransitionProb p src dst = 1 := by
  rcases src with ⟨u₁, u₂⟩
  cases u₁ <;> cases u₂ <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pseudoTransitionProb,
      y1StepProb, y2StepProb] <;>
    ring

/-- The four incoming state weights `pseudoStateWeight p dst` across `dst ∈ Bool × Bool` sum to
`4` (so `(1/4) • pseudoStateWeight p` is a probability distribution on `{0, 1}²` whenever each
`p src` is normalized). -/
theorem sum_pseudoStateWeight_eq_four (p : Bool × Bool → Fin 8 → ℝ) :
    ∑ dst : Bool × Bool, pseudoStateWeight p dst = 4 := by
  simp only [pseudoStateWeight]
  rw [Finset.sum_comm]
  simp only [sum_pseudoTransitionProb_eq_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]
  norm_num

/-- State-weighted net propensity vector
`∑ dst, weight(dst) • (p₁(dst) - p₂(dst), p₃(dst) - p₄(dst))` defining the pseudo-propensity plane
flow. -/
def weightedPseudoPropensityFlow (p : Bool × Bool → Fin 8 → ℝ) (i : Fin 2) : ℝ :=
  ∑ dst : Bool × Bool, pseudoStateWeight p dst * netPropensityVec (p dst) i

end PseudoPropensity

end Papers.arxiv_2301_09987
