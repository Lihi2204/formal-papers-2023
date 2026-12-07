module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Ilia Ilmer, Alexey
   Ovchinnikov, Vladimir Shpilrain, "BASS: Boolean Automorphisms Signature Scheme",
   arXiv:2306.11303 (v2), https://arxiv.org/abs/2306.11303v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_11303.SignatureScheme

/-!
# Suggested Parameters, Monte Carlo Accuracy Bound, and Linear Algebra Attack Dimension

This module formalizes Sections 5, 6, 6.1, and 8 of `arXiv:2306.11303v2` on the canonical shared
carriers `Fin n → Bool`, `boolToRing ℤ`, and `evalBool ℤ`:
- Section 5 (`\label{parameters}`, lines 314–335): suggested parameters ($n = 31$, $t = 3$,
  $b = 3$, $d = 2$, $r = 1$, $N = 3000$, $\epsilon = 3\% = 3 / 100$);
- Section 6 (`\label{performance}`, lines 348–350): the bit-size measurement formula
  $5 \cdot (\text{total variable occurrences}) + 3 \cdot (\text{number of monomials})$;
- Section 6.1 (`\label{accuracy}`, lines 388–409, Equation (1)): the Karpinski–Grigoriev sample
  bound $N \ge C \cdot \frac{4 \log(2 / \delta)}{\epsilon^2}$ under both natural-logarithm and
  base-$2$ interpretations, equivalence with failure-probability bounds, strict monotonicity in
  $N$, exact exponent evaluation $135 / 4 = 33.75$ at $C = 0.02$, $\epsilon = 0.03$, $N = 3000$,
  the natural-log bound $2 \exp(-135 / 4) < 2^{-33}$, and the base-$2$ bracket
  $2^{-33} < 2 \cdot 2^{-135 / 4} < 2^{-32}$;
- Section 8 (`\label{attack}`, lines 427–439): elementary-step and substitution degree bounds
  (`totalDegree_elementaryEnd_X_self_le`, `totalDegree_aeval_le`,
  `totalDegree_aeval_le_27_of_suggested`), exact monomial counts for degree $= d$ and
  degree $\le d$, specialization to $n = 31, d = 27$ ($\binom{57}{30} \approx 1.4 \cdot 10^{16}
  > 2^{53}$ and $\binom{58}{31} > 2^{53}$), and the complexity exponent
  $53 \cdot 2.3 = 121.9 \approx 122$;
- End-to-end non-vacuity at $n = 31$ (`exists_nontrivial_bass_signature_31`) and the unquotiented
  automorphism contrast (`exists_mvPolynomial_ringAut_not_preserving_positiveCount`).

## Main declarations

- `suggestedNumVars`, `suggestedSparsity`, `suggestedMaxMonomialDegree`,
  `suggestedMonteCarloTrials`, `totalVariableOccurrences`, `measuredBitSize`: Section 5 & 6
  parameters and bit-size formula.
- `karpinskiSampleBound`, `karpinskiFailureProbBound`,
  `karpinskiSampleBound_le_iff_failureProbBound_le`, `karpinskiFailureProbBound_strictAnti`,
  `suggested_karpinski_exponent`, `karpinskiFailureProbBound_suggested_lt_two_pow_neg_33`,
  `karpinskiSampleBoundLog2`, `karpinskiFailureProbBoundLog2`,
  `karpinskiFailureProbBoundLog2_suggested_bounds`: Section 6.1 accuracy bounds.
- `totalDegree_aeval_le`, `totalDegree_aeval_le_27_of_suggested`,
  `totalDegree_elementaryEnd_X_self_le`, `totalDegree_elementaryEnd_X_self_gSampleIter_le`:
  Section 8 degree bounds.
- `monomialsDegreeEq`, `monomialsDegreeLe`, `card_monomialsDegreeEq`, `card_monomialsDegreeLe`,
  `card_monomialsDegreeEq_31_27`, `card_monomialsDegreeLe_31_27`,
  `card_monomialsDegreeLe_31_27_ne_choose_57_30`, `choose_57_30_approx_bounds`,
  `two_pow_53_lt_choose_57_30`, `two_pow_53_lt_card_monomialsDegreeLe_31_27`,
  `suggested_linear_attack_exponent`, `two_pow_121_lt_two_pow_53_mul_23_div_10`: Section 8
  monomial counting and complexity bounds.
- `exists_nontrivial_isUpperTriangularStep_31`, `exists_nontrivial_isLowerTriangularStep_31`,
  `isVerifierCombiner_X_zero`, `exists_nontrivial_bass_signature_31`,
  `exists_mvPolynomial_ringAut_not_preserving_positiveCount`: $n = 31$ non-vacuity and contrast.

## Source correspondence

- Section 5 (`\label{parameters}`, lines 314–335): `suggestedNumVars`, `suggestedSparsity`,
  `suggestedMaxMonomialDegree`, `suggestedGSeedDegree`, `suggestedGMultiplications`,
  `suggestedMonteCarloTrials`, `suggestedAcceptanceThreshold`.
- Section 6 (`\label{performance}`, lines 348–350): `totalVariableOccurrences`, `measuredBitSize`,
  `suggestedNumVars_lt_two_pow_five`.
- Section 6.1 (`\label{accuracy}`, Equation (1) `\label{1}`, lines 392–407):
  `karpinskiSampleBound`, `karpinskiFailureProbBound`,
  `karpinskiSampleBound_le_iff_failureProbBound_le`, `karpinskiFailureProbBound_strictAnti`,
  `suggested_karpinski_exponent`, `karpinskiFailureProbBound_suggested_lt_two_pow_neg_33`,
  `karpinskiSampleBoundLog2`, `karpinskiFailureProbBoundLog2`,
  `karpinskiSampleBoundLog2_le_iff_failureProbBoundLog2_le`,
  `karpinskiFailureProbBoundLog2_suggested_bounds`.
- Section 8 (`\label{attack}`, lines 431–436): `totalDegree_aeval_le`,
  `totalDegree_aeval_le_27_of_suggested`, `totalDegree_elementaryEnd_X_self_le`,
  `totalDegree_elementaryEnd_X_self_gSampleIter_le`, `monomialsDegreeEq`, `monomialsDegreeLe`,
  `card_monomialsDegreeEq`, `card_monomialsDegreeLe`, `card_monomialsDegreeEq_31_27`,
  `card_monomialsDegreeLe_31_27`, `card_monomialsDegreeLe_31_27_ne_choose_57_30`,
  `choose_57_30_eq`, `choose_58_31_eq`, `choose_57_30_approx_bounds`,
  `two_pow_53_lt_choose_57_30`, `two_pow_53_lt_card_monomialsDegreeLe_31_27`,
  `suggested_linear_attack_exponent`, `two_pow_121_lt_two_pow_53_mul_23_div_10`.

## Formalization Notes

In `arXiv:2306.11303v2`, Section 8 (`BASS_paper_lncs.tex`, line 434), the combinations-with-
repetitions count $\binom{57}{30}$ counts monomials in $31$ variables of degree *exactly* $27$
(`card_monomialsDegreeEq_31_27`), whereas the number of monomials of degree *at most* $27$ is
$\binom{58}{31} = 26{,}252{,}279{,}997{,}448{,}736$ (`card_monomialsDegreeLe_31_27`,
`card_monomialsDegreeLe_31_27_ne_choose_57_30`). Both exceed $2^{53}$
(`two_pow_53_lt_choose_57_30`, `two_pow_53_lt_card_monomialsDegreeLe_31_27`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_11303

open MvPolynomial
open MvPolynomial.BooleanPolynomialRing
open PaperLib.MvPolynomial.BooleanPolynomialRing

/-! ### Suggested Parameters and Bit-Size Formula -/

/-- Suggested number of variables $n = 31$. -/
def suggestedNumVars : ℕ := 31
theorem suggestedNumVars_def : suggestedNumVars = 31 := by rfl

/-- Suggested number of monomials $t = 3$ in $t$-sparse polynomials. -/
def suggestedSparsity : ℕ := 3
theorem suggestedSparsity_def : suggestedSparsity = 3 := by rfl

/-- Suggested upper bound $b = 3$ on monomial degree in $t$-sparse polynomials. -/
def suggestedMaxMonomialDegree : ℕ := 3
theorem suggestedMaxMonomialDegree_def : suggestedMaxMonomialDegree = 3 := by rfl

/-- Suggested degree $d = 2$ of the initial monomial $M$ when sampling from $\mathbb{G}$. -/
def suggestedGSeedDegree : ℕ := 2
theorem suggestedGSeedDegree_def : suggestedGSeedDegree = 2 := by rfl

/-- Suggested number of multiplications $r = 1$ when sampling from $\mathbb{G}$. -/
def suggestedGMultiplications : ℕ := 1
theorem suggestedGMultiplications_def : suggestedGMultiplications = 1 := by rfl

/-- Suggested number of Monte Carlo trials $N = 3000$ for signature verification. -/
def suggestedMonteCarloTrials : ℕ := 3000
theorem suggestedMonteCarloTrials_def : suggestedMonteCarloTrials = 3000 := by rfl

/-- Suggested verification acceptance threshold $\epsilon = 3\% = 3 / 100$. -/
def suggestedAcceptanceThreshold : ℚ := 3 / 100
theorem suggestedAcceptanceThreshold_def : suggestedAcceptanceThreshold = 3 / 100 := by rfl

/-- Five bits suffice to encode any variable index among $x_1, \ldots, x_{31}$. -/
theorem suggestedNumVars_lt_two_pow_five : suggestedNumVars < 2 ^ 5 := by
  rw [suggestedNumVars_def]; decide

/-- Total number of variable occurrences across all monomials in the support of $P$. -/
def totalVariableOccurrences {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ :=
  ∑ m ∈ P.support, monomialDegree m
theorem totalVariableOccurrences_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    totalVariableOccurrences P = ∑ m ∈ P.support, monomialDegree m := by rfl

/-- Bit-size measurement formula: $5$ bits per variable occurrence plus $3$ bits per monomial. -/
def measuredBitSize {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ :=
  5 * totalVariableOccurrences P + 3 * P.support.card
theorem measuredBitSize_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    measuredBitSize P = 5 * totalVariableOccurrences P + 3 * P.support.card := by rfl

@[simp] theorem measuredBitSize_zero (n : ℕ) :
    measuredBitSize (0 : MvPolynomial (Fin n) ℤ) = 0 := by
  simp [measuredBitSize_def, totalVariableOccurrences_def]

@[simp] theorem measuredBitSize_X {n : ℕ} (i : Fin n) :
    measuredBitSize (X i : MvPolynomial (Fin n) ℤ) = 8 := by
  simp [measuredBitSize_def, totalVariableOccurrences_def, support_X]

/-! ### Accuracy of the Monte Carlo Method -/

/-- Karpinski–Grigoriev sample size bound $C \cdot \frac{4 \log(2 / \delta)}{\epsilon^2}$. -/
noncomputable def karpinskiSampleBound (C δ ε : ℝ) : ℝ :=
  C * (4 * Real.log (2 / δ) / ε ^ 2)
theorem karpinskiSampleBound_def (C δ ε : ℝ) :
    karpinskiSampleBound C δ ε = C * (4 * Real.log (2 / δ) / ε ^ 2) := by rfl

/-- Upper bound $2 \exp(- N \epsilon^2 / (4 C))$ on the Monte Carlo error probability $\delta$. -/
noncomputable def karpinskiFailureProbBound (C ε N : ℝ) : ℝ :=
  2 * Real.exp (- (N * ε ^ 2) / (4 * C))
theorem karpinskiFailureProbBound_def (C ε N : ℝ) :
    karpinskiFailureProbBound C ε N = 2 * Real.exp (- (N * ε ^ 2) / (4 * C)) := by rfl

/-- For $C, \delta, \epsilon > 0$, $N \ge C \cdot \frac{4 \log(2 / \delta)}{\epsilon^2}$ is
equivalent to $\delta \ge 2 \exp(- N \epsilon^2 / (4 C))$. -/
theorem karpinskiSampleBound_le_iff_failureProbBound_le {C δ ε N : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    karpinskiSampleBound C δ ε ≤ N ↔ karpinskiFailureProbBound C ε N ≤ δ := by
  rw [karpinskiSampleBound_def, karpinskiFailureProbBound_def]
  have hL : C * (4 * Real.log (2 / δ) / ε ^ 2) ≤ N ↔
      Real.log (2 / δ) ≤ N * ε ^ 2 / (4 * C) := by
    rw [← le_div_iff₀' hC, div_le_iff₀ (sq_pos_of_pos hε), ← le_div_iff₀' zero_lt_four]
    rw [show N / C * ε ^ 2 / 4 = N * ε ^ 2 / (4 * C) by ring]
  rw [hL, Real.log_le_iff_le_exp (div_pos zero_lt_two hδ), div_le_iff₀ hδ,
    ← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_div]

/-- Increasing the trial count $N$ strictly reduces $2 \exp(- N \epsilon^2 / (4 C))$. -/
theorem karpinskiFailureProbBound_strictAnti {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    StrictAnti (karpinskiFailureProbBound C ε) := by
  intro N₁ N₂ hlt
  rw [karpinskiFailureProbBound_def, karpinskiFailureProbBound_def]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  apply Real.exp_lt_exp.mpr
  have hdiv : N₁ * ε ^ 2 / (4 * C) < N₂ * ε ^ 2 / (4 * C) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hε)) (by linarith)
  rw [neg_div, neg_div]
  exact neg_lt_neg hdiv

/-- At $C = 0.02$, $\epsilon = 0.03$, $N = 3000$, the exponent $N \epsilon^2 / (4 C)$ equals
$135 / 4 = 33.75$. -/
theorem suggested_karpinski_exponent :
    (3000 : ℝ) * (3 / 100 : ℝ) ^ 2 / (4 * (2 / 100 : ℝ)) = 135 / 4 := by norm_num

/-- Under the natural-logarithm interpretation, the failure probability bound at $C = 0.02$,
$\epsilon = 0.03$, $N = 3000$ satisfies $2 \exp(-135 / 4) < 2^{-33}$. -/
theorem karpinskiFailureProbBound_suggested_lt_two_pow_neg_33 :
    karpinskiFailureProbBound (2 / 100) (3 / 100) 3000 < (2 : ℝ) ^ (-33 : ℤ) := by
  rw [karpinskiFailureProbBound_def,
    show -((3000 : ℝ) * (3 / 100 : ℝ) ^ 2) / (4 * (2 / 100 : ℝ)) = -(135 / 4 : ℝ) by norm_num,
    Real.exp_neg, zpow_neg]
  have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have he : (9 / 4 : ℝ) < Real.exp 1 := by
    have hsq : (3 / 2 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 :=
      pow_lt_pow_left₀ hhalf (by norm_num) (by decide)
    rw [sq, sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsq
    linarith
  have h33 : (2 : ℝ) ^ 34 < Real.exp (135 / 4) := by
    calc (2 : ℝ) ^ 34 < (9 / 4 : ℝ) ^ 33 := by norm_num
      _ < (Real.exp 1) ^ 33 := pow_lt_pow_left₀ he (by norm_num) (by decide)
      _ = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
      _ < Real.exp (135 / 4) := Real.exp_lt_exp.mpr (by norm_num)
  rw [mul_inv_lt_iff₀ (Real.exp_pos _), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith [show (2 : ℝ) * (2 : ℝ) ^ 33 = (2 : ℝ) ^ 34 by norm_num]

/-- Base-$2$ logarithm version $C \cdot \frac{4 \log_2(2 / \delta)}{\epsilon^2}$ of the
Karpinski–Grigoriev sample size bound. -/
noncomputable def karpinskiSampleBoundLog2 (C δ ε : ℝ) : ℝ :=
  C * (4 * Real.logb 2 (2 / δ) / ε ^ 2)
theorem karpinskiSampleBoundLog2_def (C δ ε : ℝ) :
    karpinskiSampleBoundLog2 C δ ε = C * (4 * Real.logb 2 (2 / δ) / ε ^ 2) := by rfl

/-- Base-$2$ failure probability bound $2 \cdot 2^{- N \epsilon^2 / (4 C)}$. -/
noncomputable def karpinskiFailureProbBoundLog2 (C ε N : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (- (N * ε ^ 2) / (4 * C))
theorem karpinskiFailureProbBoundLog2_def (C ε N : ℝ) :
    karpinskiFailureProbBoundLog2 C ε N = 2 * (2 : ℝ) ^ (- (N * ε ^ 2) / (4 * C)) := by rfl

/-- For $C, \delta, \epsilon > 0$, $N \ge C \cdot \frac{4 \log_2(2 / \delta)}{\epsilon^2}$ is
equivalent to $\delta \ge 2 \cdot 2^{- N \epsilon^2 / (4 C)}$. -/
theorem karpinskiSampleBoundLog2_le_iff_failureProbBoundLog2_le {C δ ε N : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    karpinskiSampleBoundLog2 C δ ε ≤ N ↔ karpinskiFailureProbBoundLog2 C ε N ≤ δ := by
  rw [karpinskiSampleBoundLog2_def, karpinskiFailureProbBoundLog2_def]
  have hL : C * (4 * Real.logb 2 (2 / δ) / ε ^ 2) ≤ N ↔
      Real.logb 2 (2 / δ) ≤ N * ε ^ 2 / (4 * C) := by
    rw [← le_div_iff₀' hC, div_le_iff₀ (sq_pos_of_pos hε), ← le_div_iff₀' zero_lt_four]
    rw [show N / C * ε ^ 2 / 4 = N * ε ^ 2 / (4 * C) by ring]
  rw [hL, Real.logb_le_iff_le_rpow one_lt_two (div_pos zero_lt_two hδ), div_le_iff₀ hδ,
    ← div_le_iff₀' (Real.rpow_pos_of_pos zero_lt_two _), div_eq_mul_inv,
    ← Real.rpow_neg zero_le_two, ← neg_div]

/-- At $C = 0.02$, $\epsilon = 0.03$, $N = 3000$, the base-$2$ failure probability bound equals
$2 \cdot 2^{-135 / 4}$. -/
theorem karpinskiFailureProbBoundLog2_suggested_eq :
    karpinskiFailureProbBoundLog2 (2 / 100) (3 / 100) 3000 = 2 * (2 : ℝ) ^ (-(135 / 4 : ℝ)) := by
  rw [karpinskiFailureProbBoundLog2_def]; congr 2; norm_num

/-- Under the base-$2$ logarithm interpretation, the failure probability bound
$2 \cdot 2^{-135 / 4} = 2^{-32.75}$ satisfies $2^{-33} < 2 \cdot 2^{-135 / 4} < 2^{-32}$. -/
theorem karpinskiFailureProbBoundLog2_suggested_bounds :
    (2 : ℝ) ^ (-33 : ℤ) < 2 * (2 : ℝ) ^ (-(135 / 4 : ℝ)) ∧
      2 * (2 : ℝ) ^ (-(135 / 4 : ℝ)) < (2 : ℝ) ^ (-32 : ℤ) := by
  have hcomb : 2 * (2 : ℝ) ^ (-(135 / 4 : ℝ)) = (2 : ℝ) ^ (-(131 / 4 : ℝ)) := by
    calc 2 * (2 : ℝ) ^ (-(135 / 4 : ℝ))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(135 / 4 : ℝ)) := by simp
      _ = (2 : ℝ) ^ ((1 : ℝ) + -(135 / 4 : ℝ)) := (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (-(131 / 4 : ℝ)) := by norm_num
  rw [hcomb, ← Real.rpow_intCast, ← Real.rpow_intCast]
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)⟩

/-! ### Linear Algebra Attack Degree Bounds and Monomial Counting -/

/-- General degree bound under polynomial substitution: if every $f(i)$ has total degree at most
$d$, then `aeval f P` has total degree at most `P.totalDegree * d`. -/
theorem totalDegree_aeval_le {σ τ : Type*} (P : MvPolynomial σ ℤ)
    (f : σ → MvPolynomial τ ℤ) {d : ℕ} (hf : ∀ i : σ, (f i).totalDegree ≤ d) :
    (aeval f P).totalDegree ≤ P.totalDegree * d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum P.support _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd m.support _).trans ?_
  calc (∑ i ∈ m.support, (f i ^ m i).totalDegree)
      ≤ ∑ i ∈ m.support, m i * (f i).totalDegree :=
        Finset.sum_le_sum (fun i _ ↦ totalDegree_pow (f i) (m i))
    _ ≤ ∑ i ∈ m.support, m i * d :=
        Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul_left (m i) (hf i))
    _ = (m.sum fun _ e ↦ e) * d := by rw [← Finset.sum_mul]; rfl
    _ ≤ P.totalDegree * d := Nat.mul_le_mul_right d (le_totalDegree hm)

/-- With `P.totalDegree ≤ 3` and `(y i).totalDegree ≤ 9` for all $i$, `aeval y P` has total
degree at most $27$. -/
theorem totalDegree_aeval_le_27_of_suggested {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (hP : P.totalDegree ≤ 3) (y : Fin n → MvPolynomial (Fin n) ℤ)
    (hy : ∀ i : Fin n, (y i).totalDegree ≤ 9) :
    (aeval y P).totalDegree ≤ 27 :=
  (totalDegree_aeval_le P y hy).trans (Nat.mul_le_mul_right 9 hP)

/-- An elementary step $\alpha_{k, h}$ maps $x_k$ to a polynomial of total degree at most
$\deg(h) + 1$. -/
theorem totalDegree_elementaryEnd_X_self_le {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) :
    (elementaryEnd k h (X k)).totalDegree ≤ h.totalDegree + 1 := by
  rw [elementaryEnd_X_self]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ (Nat.le_succ _))
    rw [totalDegree_X]; omega
  · refine (totalDegree_mul _ _).trans ?_
    have h2X : (2 * X k : MvPolynomial (Fin n) ℤ).totalDegree ≤ 1 := by
      refine (totalDegree_mul _ _).trans ?_
      have h2 : (2 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := by
        simpa [map_ofNat] using (totalDegree_C (2 : ℤ) (σ := Fin n))
      rw [h2, totalDegree_X]
    omega

/-- Under $\alpha_{k, h}$, every coordinate $x_i$ is mapped to a polynomial of total degree at
most $\deg(h) + 1$. -/
theorem totalDegree_elementaryEnd_X_le {n : ℕ} (k i : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    (elementaryEnd k h (X i)).totalDegree ≤ h.totalDegree + 1 := by
  by_cases hik : i = k
  · subst hik; exact totalDegree_elementaryEnd_X_self_le i h
  · rw [elementaryEnd_X_of_ne k h hik, totalDegree_X]; omega

/-- Composing $P$ with an elementary step $\alpha_{k, h}$ multiplies total degree by at most
$\deg(h) + 1$. -/
theorem totalDegree_elementaryEnd_le {n : ℕ} (k : Fin n) (h P : MvPolynomial (Fin n) ℤ) :
    (elementaryEnd k h P).totalDegree ≤ P.totalDegree * (h.totalDegree + 1) := by
  rw [elementaryEnd_def]
  exact totalDegree_aeval_le P (elementarySubst k h) (fun i ↦ by
    simpa [elementaryEnd_def] using totalDegree_elementaryEnd_X_le k i h)

/-- When $h$ is sampled by `gSampleIter` with seed degree $d \le 2$ and $r \le 1$ multiplication,
each elementary step maps $x_k$ to a polynomial of total degree at most $4$. -/
theorem totalDegree_elementaryEnd_X_self_gSampleIter_le {n : ℕ} (k : Fin n)
    (steps : List (Bool × Fin n × Bool)) (M : MvPolynomial (Fin n) ℤ)
    (hM : M.totalDegree ≤ 2) (hsteps : steps.length ≤ 1) :
    (elementaryEnd k (gSampleIter steps M) (X k)).totalDegree ≤ 4 := by
  have h1 := totalDegree_elementaryEnd_X_self_le k (gSampleIter steps M)
  have h2 := totalDegree_gSampleIter_le steps M
  omega

/-- Finite set of all monomial exponent vectors in $n$ variables of total degree *exactly* $d$. -/
def monomialsDegreeEq (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n)).finsuppAntidiag d
theorem monomialsDegreeEq_def (n d : ℕ) :
    monomialsDegreeEq n d = (Finset.univ : Finset (Fin n)).finsuppAntidiag d := by rfl

@[simp] theorem mem_monomialsDegreeEq {n d : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ monomialsDegreeEq n d ↔ monomialDegree m = d := by
  rw [monomialsDegreeEq_def, Finset.mem_finsuppAntidiag', monomialDegree_def]; simp

/-- The number of monomials in $n$ variables of total degree *exactly* $d$ is
$\binom{n + d - 1}{d}$. -/
theorem card_monomialsDegreeEq_choose_right (n d : ℕ) :
    (monomialsDegreeEq n d).card = Nat.choose (n + d - 1) d := by
  simpa [monomialsDegreeEq_def] using
    Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin n))) d

/-- For $n \ge 1$, the number of monomials in $n$ variables of total degree *exactly* $d$ is
$\binom{n + d - 1}{n - 1}$. -/
theorem card_monomialsDegreeEq (n d : ℕ) (hn : 0 < n) :
    (monomialsDegreeEq n d).card = Nat.choose (n + d - 1) (n - 1) := by
  rw [card_monomialsDegreeEq_choose_right, show n + d - 1 = (n - 1) + d by omega,
    Nat.choose_symm_add]

/-- Finite set of all monomial exponent vectors in $n$ variables of total degree *at most* $d$. -/
def monomialsDegreeLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion (fun k ↦ monomialsDegreeEq n k)
theorem monomialsDegreeLe_def (n d : ℕ) :
    monomialsDegreeLe n d = (Finset.range (d + 1)).biUnion (fun k ↦ monomialsDegreeEq n k) := by
  rfl

@[simp] theorem mem_monomialsDegreeLe {n d : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ monomialsDegreeLe n d ↔ monomialDegree m ≤ d := by
  rw [monomialsDegreeLe_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, mem_monomialsDegreeEq, Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, hmk⟩ ↦ hmk ▸ hk, fun h ↦ ⟨monomialDegree m, h, rfl⟩⟩

/-- Hockey-stick summation identity: for $n \ge 1$,
$\sum_{k=0}^d \binom{n + k - 1}{k} = \binom{n + d}{d}$. -/
theorem sum_choose_monomialsDegreeEq (n d : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range (d + 1), Nat.choose (n + k - 1) k) = Nat.choose (n + d) d := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + (d + 1) - 1 = m + d + 1 by omega,
      show m + 1 + (d + 1) = (m + d + 1) + 1 by omega, show m + 1 + d = m + d + 1 by omega,
      Nat.choose_succ_succ (m + d + 1) d, add_comm]

/-- The number of monomials in $n$ variables of total degree *at most* $d$ is
$\binom{n + d}{n} = \binom{n + d}{d}$. -/
theorem card_monomialsDegreeLe (n d : ℕ) :
    (monomialsDegreeLe n d).card = Nat.choose (n + d) n := by
  rw [monomialsDegreeLe_def, Finset.card_biUnion]
  · by_cases hn : n = 0
    · subst hn; rw [Finset.sum_range_succ']; simp [monomialsDegreeEq_def]
    · simp_rw [card_monomialsDegreeEq_choose_right]
      rw [sum_choose_monomialsDegreeEq n d (Nat.pos_of_ne_zero hn), Nat.choose_symm_add]
  · intro i _ j _ hij
    change Disjoint (monomialsDegreeEq n i) (monomialsDegreeEq n j)
    rw [Finset.disjoint_left]; intro m hmi hmj
    rw [mem_monomialsDegreeEq] at hmi hmj; exact hij (hmi.symm.trans hmj)

/-- In $31$ variables, the number of monomials of degree *exactly* $27$ is $\binom{57}{30}$. -/
theorem card_monomialsDegreeEq_31_27 :
    (monomialsDegreeEq 31 27).card = Nat.choose 57 30 := by
  simpa using card_monomialsDegreeEq 31 27 (by decide)

/-- In $31$ variables, the number of monomials of degree *at most* $27$ is $\binom{58}{31}$. -/
theorem card_monomialsDegreeLe_31_27 :
    (monomialsDegreeLe 31 27).card = Nat.choose 58 31 := by
  simpa using card_monomialsDegreeLe 31 27

/-- Exact value of $\binom{57}{30} = 14{,}031{,}391{,}033{,}119{,}152$. -/
theorem choose_57_30_eq : Nat.choose 57 30 = 14031391033119152 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]

/-- Exact value of $\binom{58}{31} = 26{,}252{,}279{,}997{,}448{,}736$. -/
theorem choose_58_31_eq : Nat.choose 58 31 = 26252279997448736 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]

/-- The number of monomials of degree at most $27$ in $31$ variables is $\binom{58}{31} \ne
\binom{57}{30}$. -/
theorem card_monomialsDegreeLe_31_27_ne_choose_57_30 :
    (monomialsDegreeLe 31 27).card ≠ Nat.choose 57 30 := by
  rw [card_monomialsDegreeLe_31_27, choose_58_31_eq, choose_57_30_eq]; decide

/-- Bracket matching $\binom{57}{30} \approx 1.4 \cdot 10^{16}$:
$14 \cdot 10^{15} < \binom{57}{30} < 15 \cdot 10^{15}$. -/
theorem choose_57_30_approx_bounds :
    14 * 10 ^ 15 < Nat.choose 57 30 ∧ Nat.choose 57 30 < 15 * 10 ^ 15 := by
  rw [choose_57_30_eq]; decide

/-- The binomial coefficient $\binom{57}{30}$ exceeds $2^{53}$. -/
theorem two_pow_53_lt_choose_57_30 : 2 ^ 53 < Nat.choose 57 30 := by
  rw [choose_57_30_eq]; decide

/-- The number of monomials of degree at most $27$ in $31$ variables exceeds $2^{53}$. -/
theorem two_pow_53_lt_card_monomialsDegreeLe_31_27 :
    2 ^ 53 < (monomialsDegreeLe 31 27).card := by
  rw [card_monomialsDegreeLe_31_27, choose_58_31_eq]; decide

/-- Exact linear-attack complexity exponent $53 \cdot 2.3 = 121.9$. -/
theorem suggested_linear_attack_exponent : (53 : ℚ) * (23 / 10) = 1219 / 10 := by norm_num

/-- Real power bracket matching $2^{53 \cdot 2.3} \approx 2^{122}$:
$2^{121} < 2^{53 \cdot 2.3} < 2^{122}$. -/
theorem two_pow_121_lt_two_pow_53_mul_23_div_10 :
    (2 : ℝ) ^ (121 : ℝ) < (2 : ℝ) ^ ((53 : ℝ) * (23 / 10)) ∧
      (2 : ℝ) ^ ((53 : ℝ) * (23 / 10)) < (2 : ℝ) ^ (122 : ℝ) :=
  ⟨Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)⟩

/-! ### Concrete Intended-Domain Non-Vacuity and Contrast Witnesses -/

private theorem notMem_vars_X_of_ne {n : ℕ} {k i : Fin n} (hik : k ≠ i) :
    k ∉ (X i : MvPolynomial (Fin n) ℤ).vars := by
  rw [vars_X, Finset.mem_singleton]; exact hik

private theorem composeSteps_eq_one_of_forall {n : ℕ} (L : List (RingAut (Booleanization n)))
    (hL : ∀ s ∈ L, s = 1) : composeSteps L = 1 := by
  induction L with
  | nil => exact composeSteps_nil
  | cons s rest ih =>
    rw [composeSteps_cons, hL s List.mem_cons_self, mul_one]
    exact ih (fun t ht ↦ hL t (List.mem_cons_of_mem s ht))

private theorem composeSteps_map_ite_eq {n : ℕ} (L : List (Fin n)) (k₀ : Fin n)
    (hk₀ : k₀ ∈ L) (hnd : L.Nodup) (γ : RingAut (Booleanization n)) :
    composeSteps (L.map fun k ↦ if k = k₀ then γ else 1) = γ := by
  induction L with
  | nil => cases hk₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, composeSteps_cons]
    by_cases ha : a = k₀
    · subst ha
      have hrest : composeSteps (rest.map fun k ↦ if k = a then γ else 1) = 1 := by
        refine composeSteps_eq_one_of_forall _ (fun s hs ↦ ?_)
        rcases List.mem_map.mp hs with ⟨k, hk, rfl⟩
        simp [show k ≠ a from fun heq ↦ hnd.1 (heq ▸ hk)]
      rw [hrest, one_mul]; simp
    · have hk_rest : k₀ ∈ rest := by
        rcases List.mem_cons.mp hk₀ with rfl | h
        · exact absurd rfl ha
        · exact h
      rw [ih hk_rest hnd.2]; simp [ha]

/-- For $n = 31$, there exists a non-identity upper triangular elementary step at $k = 0$. -/
theorem exists_nontrivial_isUpperTriangularStep_31 :
    ∃ α : RingAut (Booleanization 31),
      IsUpperTriangularStep (⟨0, by decide⟩ : Fin 31) α ∧ α ≠ 1 := by
  let k : Fin 31 := ⟨0, by decide⟩
  let i : Fin 31 := ⟨1, by decide⟩
  have hvars : ∀ j : Fin 31, j ≤ k → j ∉ (X i : MvPolynomial (Fin 31) ℤ).vars := fun j hj ↦
    notMem_vars_X_of_ne (fun hji ↦ by
      have : j.1 ≤ 0 := hj; have : j.1 = 1 := congrArg Fin.val hji; omega)
  let α := elementaryAut k (X i) (X_mem_GSet i) (hvars k le_rfl)
  refine ⟨α, (isUpperTriangularStep_def k α).mpr (Or.inr ⟨X i, X_mem_GSet i, hvars, rfl⟩), ?_⟩
  intro h1
  have hact : α (toBooleanization (X k)) = toBooleanization (X k) := by rw [h1]; rfl
  rw [elementaryAut_toBooleanization, elementaryEnd_X_self] at hact
  have hev := congrArg (fun p ↦ evalBool ℤ (fun j : Fin 31 ↦ decide (j = i)) p) hact
  simp [evalBool_mk, k, i] at hev

/-- For $n = 31$, there exists a non-identity lower triangular elementary step at $k = 30$. -/
theorem exists_nontrivial_isLowerTriangularStep_31 :
    ∃ β : RingAut (Booleanization 31),
      IsLowerTriangularStep (⟨30, by decide⟩ : Fin 31) β ∧ β ≠ 1 := by
  let k : Fin 31 := ⟨30, by decide⟩
  let i : Fin 31 := ⟨0, by decide⟩
  have hvars : ∀ j : Fin 31, k ≤ j → j ∉ (X i : MvPolynomial (Fin 31) ℤ).vars := fun j hj ↦
    notMem_vars_X_of_ne (fun hji ↦ by
      have : 30 ≤ j.1 := hj; have : j.1 = 0 := congrArg Fin.val hji; omega)
  let β := elementaryAut k (X i) (X_mem_GSet i) (hvars k le_rfl)
  refine ⟨β, (isLowerTriangularStep_def k β).mpr (Or.inr ⟨X i, X_mem_GSet i, hvars, rfl⟩), ?_⟩
  intro h1
  have hact : β (toBooleanization (X k)) = toBooleanization (X k) := by rw [h1]; rfl
  rw [elementaryAut_toBooleanization, elementaryEnd_X_self] at hact
  have hev := congrArg (fun p ↦ evalBool ℤ (fun j : Fin 31 ↦ decide (j = i)) p) hact
  simp [evalBool_mk, k, i] at hev

/-- The coordinate polynomial $X_0 \in \mathbb{Z}[x, y, z, t]$ is a valid verifier combiner. -/
theorem isVerifierCombiner_X_zero :
    IsVerifierCombiner (X 0 : MvPolynomial (Fin 4) ℤ) := by
  rw [isVerifierCombiner_def]
  constructor
  · intro m hm; rw [support_X, Finset.mem_singleton] at hm; subst hm
    rw [isSquareFreeMonomial_def]; intro i; rw [Finsupp.single_apply]; split_ifs <;> decide
  · intro m; rw [X, coeff_monomial]; split_ifs <;> simp

/-- End-to-end non-vacuity witness for BASS at $n = 31$: there exist nontrivial upper and lower
triangular automorphisms $\alpha, \beta$, a variable permutation $\pi$ forming a nontrivial
private key $\varphi = \mathrm{composedPrivateAut}\ \alpha\ \beta\ \pi \ne 1$, a polynomial
$r \in \mathbb{G}_{31}$, public polynomials $P_1, P_2, P_3$, message polynomial $Q$, and valid
verifier combiner $u$ satisfying $S = \tilde{\varphi}_r(R)$ and `deterministicVerify`. -/
theorem exists_nontrivial_bass_signature_31 :
    ∃ (α β : RingAut (Booleanization 31)) (π : Equiv.Perm (Fin 31))
      (r : MvPolynomial (Fin 31) ℤ) (hr : r ∈ GSet 31)
      (P₁ P₂ P₃ : Booleanization 31) (Q : Booleanization 32)
      (u : MvPolynomial (Fin 4) ℤ),
      IsUpperTriangularAut α ∧ α ≠ 1 ∧
        IsLowerTriangularAut β ∧ β ≠ 1 ∧
        composedPrivateAut α β π ≠ 1 ∧
        IsVerifierCombiner u ∧
        verifierS u (composedPrivateAut α β π P₁) (composedPrivateAut α β π P₂)
            (composedPrivateAut α β π P₃) (signPolynomial (composedPrivateAut α β π) r hr Q) =
          extendAut (composedPrivateAut α β π) r hr (verifierR u P₁ P₂ P₃ Q) ∧
        deterministicVerify (verifierR u P₁ P₂ P₃ Q)
          (verifierS u (composedPrivateAut α β π P₁) (composedPrivateAut α β π P₂)
            (composedPrivateAut α β π P₃)
            (signPolynomial (composedPrivateAut α β π) r hr Q)) := by
  let k₀ : Fin 31 := ⟨0, by decide⟩; let k₁ : Fin 31 := ⟨1, by decide⟩
  let k₂ : Fin 31 := ⟨2, by decide⟩; let k₃ : Fin 31 := ⟨3, by decide⟩
  let k₂₉ : Fin 31 := ⟨29, by decide⟩; let k₃₀ : Fin 31 := ⟨30, by decide⟩
  have hvarsU : ∀ j : Fin 31, j ≤ k₀ → j ∉ (X k₁ : MvPolynomial (Fin 31) ℤ).vars := fun j hj ↦
    notMem_vars_X_of_ne (fun hji ↦ by
      have : j.1 ≤ 0 := hj; have : j.1 = 1 := congrArg Fin.val hji; omega)
  have hvarsL : ∀ j : Fin 31, k₃₀ ≤ j → j ∉ (X k₂₉ : MvPolynomial (Fin 31) ℤ).vars := fun j hj ↦
    notMem_vars_X_of_ne (fun hji ↦ by
      have : 30 ≤ j.1 := hj; have : j.1 = 29 := congrArg Fin.val hji; omega)
  let α := elementaryAut k₀ (X k₁) (X_mem_GSet k₁) (hvarsU k₀ le_rfl)
  let β := elementaryAut k₃₀ (X k₂₉) (X_mem_GSet k₂₉) (hvarsL k₃₀ le_rfl)
  let π : Equiv.Perm (Fin 31) := Equiv.swap k₂ k₃
  have hαU : IsUpperTriangularAut α := by
    rw [isUpperTriangularAut_def]
    refine ⟨fun k ↦ if k = k₀ then α else 1, fun k ↦ ?_,
      (composeSteps_map_ite_eq _ k₀ (List.mem_finRange k₀) (List.nodup_finRange 31) α).symm⟩
    rw [isUpperTriangularStep_def]
    by_cases hk : k = k₀
    · subst hk; simp only [↓reduceIte]; exact Or.inr ⟨X k₁, X_mem_GSet k₁, hvarsU, rfl⟩
    · simp [hk]
  have hβL : IsLowerTriangularAut β := by
    rw [isLowerTriangularAut_def]
    refine ⟨fun k ↦ if k = k₃₀ then β else 1, fun k ↦ ?_,
      (composeSteps_map_ite_eq _ k₃₀ (List.mem_reverse.mpr (List.mem_finRange k₃₀))
        (List.nodup_reverse.mpr (List.nodup_finRange 31)) β).symm⟩
    rw [isLowerTriangularStep_def]
    by_cases hk : k = k₃₀
    · subst hk; simp only [↓reduceIte]; exact Or.inr ⟨X k₂₉, X_mem_GSet k₂₉, hvarsL, rfl⟩
    · simp [hk]
  have hαne : α ≠ 1 := by
    intro h1
    have hact : α (toBooleanization (X k₀)) = toBooleanization (X k₀) := by rw [h1]; rfl
    rw [elementaryAut_toBooleanization, elementaryEnd_X_self] at hact
    have hev := congrArg (fun p ↦ evalBool ℤ (fun j : Fin 31 ↦ decide (j = k₁)) p) hact
    simp [evalBool_mk, k₀, k₁] at hev
  have hβne : β ≠ 1 := by
    intro h1
    have hact : β (toBooleanization (X k₃₀)) = toBooleanization (X k₃₀) := by rw [h1]; rfl
    rw [elementaryAut_toBooleanization, elementaryEnd_X_self] at hact
    have hev := congrArg (fun p ↦ evalBool ℤ (fun j : Fin 31 ↦ decide (j = k₂₉)) p) hact
    simp [evalBool_mk, k₂₉, k₃₀] at hev
  have hφne : composedPrivateAut α β π ≠ 1 := by
    intro h1
    have hact : composedPrivateAut α β π (toBooleanization (X k₂)) =
        toBooleanization (X k₂) := by rw [h1]; rfl
    rw [composedPrivateAut_apply, elementaryAut_toBooleanization,
      elementaryEnd_X_of_ne k₀ _ (by decide : k₂ ≠ k₀), elementaryAut_toBooleanization,
      elementaryEnd_X_of_ne k₃₀ _ (by decide : k₂ ≠ k₃₀), varPermAut_toBooleanization_X,
      Equiv.swap_apply_left] at hact
    have hev := congrArg (fun p ↦ evalBool ℤ (fun j : Fin 31 ↦ decide (j = k₃)) p) hact
    simp [evalBool_mk, k₂, k₃] at hev
  let P₁ : Booleanization 31 := toBooleanization (X k₀)
  let P₂ : Booleanization 31 := toBooleanization (X k₁)
  let P₃ : Booleanization 31 := toBooleanization (X k₂)
  let Q : Booleanization 32 := hashToBooleanization (fun _ ↦ true)
  exact ⟨α, β, π, X k₀, X_mem_GSet k₀, P₁, P₂, P₃, Q, X 0,
    hαU, hαne, hβL, hβne, hφne, isVerifierCombiner_X_zero,
    verifierS_eq_extendAut_verifierR (X 0) (composedPrivateAut α β π) (X k₀) (X_mem_GSet k₀)
      P₁ P₂ P₃ Q,
    deterministicVerify_valid_signature (X 0) (composedPrivateAut α β π) (X k₀) (X_mem_GSet k₀)
      P₁ P₂ P₃ Q⟩

/-- Contrast for unquotiented polynomial rings: the automorphism $x_0 \mapsto -x_0$ of
$\mathbb{Z}[x_0]$ does not preserve the number of positive values on Boolean tuples. -/
theorem exists_mvPolynomial_ringAut_not_preserving_positiveCount :
    ∃ (φ : RingAut (MvPolynomial (Fin 1) ℤ)) (P : MvPolynomial (Fin 1) ℤ),
      positiveCount (φ P) ≠ positiveCount P := by
  let f : MvPolynomial (Fin 1) ℤ →+* MvPolynomial (Fin 1) ℤ :=
    (aeval (fun i : Fin 1 ↦ (-X i : MvPolynomial (Fin 1) ℤ))).toRingHom
  have hcomp : f.comp f = RingHom.id (MvPolynomial (Fin 1) ℤ) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f])
  have hinv : ∀ P : MvPolynomial (Fin 1) ℤ, f (f P) = P := fun P ↦ RingHom.congr_fun hcomp P
  let φ : RingAut (MvPolynomial (Fin 1) ℤ) :=
    { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv,
      map_mul' := map_mul f, map_add' := map_add f }
  refine ⟨φ, X 0, ?_⟩
  rw [show φ (X 0) = -X 0 by simp [φ, f]]
  have hneg : positiveBooleanTuples (-X 0 : MvPolynomial (Fin 1) ℤ) = ∅ := by
    rw [positiveBooleanTuples_def, Finset.filter_eq_empty_iff]
    intro b _; simp only [map_neg, eval_X, boolToRing_apply, not_lt]; cases b 0 <;> decide
  have hpos : (positiveBooleanTuples (X 0 : MvPolynomial (Fin 1) ℤ)).Nonempty :=
    ⟨fun _ ↦ true, by simp [positiveBooleanTuples_def, boolToRing_apply]⟩
  rw [positiveCount_def, positiveCount_def, hneg, Finset.card_empty]
  exact (Finset.card_pos.mpr hpos).ne

end Papers.arxiv_2306_11303
