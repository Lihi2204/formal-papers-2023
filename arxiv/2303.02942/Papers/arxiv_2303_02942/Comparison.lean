module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.SideOut
public import Papers.arxiv_2303_02942.ModifiedRally

/-!
# Side-Out Scoring vs. Modified Rally Scoring (`arXiv:2303.02942`, Section 6)

Formalization of Section 6 ("Side-out scoring vs. modified rally scoring") of DeFord and Ethier,
*"Does the first-serving team have a structural advantage in pickleball?"* (`arXiv:2303.02942`):

1. **Fair coin-toss initial distributions (`soCoinTossInit`, `mrCoinTossInit`)**: probability
   distributions placing weight `1/2` on Team A serving first and `1/2` on Team B serving first
   (both for general target scores `n` and for the paper's benchmark comparison `n = 11` in side-out
   scoring vs. `n = 21` in modified rally scoring).
2. **Win probability comparison (`P`, `P*`)**: `soCoinTossWinProb n hn`, `mrCoinTossWinProb n hn`,
   `sideOutWinProbCoinToss` (`P(pA, pB)` for side-out to `11`), and `mrWinProbCoinToss`
   (`P^*(pA, pB)` for modified rally to `21`), proving exact equal-weight averaging of the
   Team-A-first and Team-B-first win probabilities and rationality on `[0, 1]^2 \ {(0, 0)}`.
3. **Expected duration and standard deviation comparison (`E`, `E*`, `SD`, `SD*`)**:
   Markov-chain hitting-time expectations `E(pA, pB)`, `E^*(pA, pB)` and standard deviations
   `SD(pA, pB)`, `SD^*(pA, pB)` defined from the coin-toss chain `Matrix.transientInitMeasure`,
   proving exact averaging of first and second moments across the two starting servers, fundamental-
   matrix formulas, rationality of means and variances on `[0, 1]^2 \ {(0, 0)}`, and small-`n`
   consistency checks (`n = 3` and `n = 4`).

## Main declarations

* `Papers.arxiv_2303_02942.soCoinTossInit`, `Papers.arxiv_2303_02942.mrCoinTossInit`.
* `Papers.arxiv_2303_02942.soCoinTossWinProb`, `Papers.arxiv_2303_02942.mrCoinTossWinProb`,
  `Papers.arxiv_2303_02942.sideOutWinProbCoinToss`,
  `Papers.arxiv_2303_02942.mrWinProbCoinToss`.
* `Papers.arxiv_2303_02942.soMeanDurFrom`, `Papers.arxiv_2303_02942.soSecondMomentDurFrom`,
  `Papers.arxiv_2303_02942.soCoinTossMeanDur`,
  `Papers.arxiv_2303_02942.soCoinTossSecondMomentDur`,
  `Papers.arxiv_2303_02942.soCoinTossVarDur`,
  `Papers.arxiv_2303_02942.soCoinTossSDDur`,
  `Papers.arxiv_2303_02942.sideOutMeanDurCoinToss`,
  `Papers.arxiv_2303_02942.sideOutSDDurCoinToss`.
* `Papers.arxiv_2303_02942.mrMeanDurFrom`, `Papers.arxiv_2303_02942.mrSecondMomentDurFrom`,
  `Papers.arxiv_2303_02942.mrCoinTossMeanDur`,
  `Papers.arxiv_2303_02942.mrCoinTossSecondMomentDur`,
  `Papers.arxiv_2303_02942.mrCoinTossVarDur`,
  `Papers.arxiv_2303_02942.mrCoinTossSDDur`,
  `Papers.arxiv_2303_02942.mrMeanDurCoinToss`,
  `Papers.arxiv_2303_02942.mrSDDurCoinToss`.

## Source correspondence

* `pickleball_math_2.tex` (`arXiv:2303.02942`):
  Section 6 (`P`, `P^*`, `E`, `E^*`, `SD`, `SD^*` for side-out to `11` vs. modified rally to `21`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Matrix PaperLib.Matrix

namespace Papers.arxiv_2303_02942

section PolynomialDurationHelpers

/-- Every entry `((1 - Q.map φ)⁻¹) i j` equals `φ ((1 - Q).adjugate i j) / φ (1 - Q).det`. -/
private lemma inv_one_sub_mulVec_ones_eq_adjugate_div_det {τ α : Type*} [Fintype τ]
    [DecidableEq τ] [Fintype α] [DecidableEq α]
    (Q : Matrix τ τ (MvPolynomial (Fin 2) ℝ)) (S : Matrix τ α (MvPolynomial (Fin 2) ℝ))
    (i : τ) (pA pB : ℝ)
    (h : Matrix.IsAbsorbingBlock (Q.map (MvPolynomial.eval ![pA, pB]))
      (S.map (MvPolynomial.eval ![pA, pB]))) :
    MvPolynomial.eval ![pA, pB] (1 - Q).det ≠ 0 ∧
      ((1 - Q.map (MvPolynomial.eval ![pA, pB]))⁻¹ *ᵥ (1 : τ → ℝ)) i =
        MvPolynomial.eval ![pA, pB] (((1 - Q).adjugate *ᵥ (1 : τ → MvPolynomial (Fin 2) ℝ)) i) /
          MvPolynomial.eval ![pA, pB] (1 - Q).det := by
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval ![pA, pB]
  have hdet := (Matrix.inv_one_sub_eq_adjugate_div_det φ Q S h i i).1
  refine ⟨hdet, ?_⟩
  change ∑ j : τ, (1 - Q.map φ)⁻¹ i j * 1 =
    φ (∑ j : τ, (1 - Q).adjugate i j * 1) / φ (1 - Q).det
  have hterm (j : τ) :
      (1 - Q.map φ)⁻¹ i j * 1 = φ ((1 - Q).adjugate i j * 1) / φ (1 - Q).det := by
    rw [mul_one, mul_one]
    exact (Matrix.inv_one_sub_eq_adjugate_div_det φ Q S h i j).2
  simp_rw [hterm, ← Finset.sum_div, ← map_sum]

/-- Every entry `(((2 • (1 - Q.map φ)⁻¹ - 1) *ᵥ ((1 - Q.map φ)⁻¹ *ᵥ 1)) i)` equals a ratio of
evaluations of polynomials over `MvPolynomial (Fin 2) ℝ` with denominator `(φ (1 - Q).det) ^ 2`. -/
private lemma secondMoment_eq_adjugate_div_det_sq {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α]
    (Q : Matrix τ τ (MvPolynomial (Fin 2) ℝ)) (S : Matrix τ α (MvPolynomial (Fin 2) ℝ))
    (i : τ) (pA pB : ℝ)
    (h : Matrix.IsAbsorbingBlock (Q.map (MvPolynomial.eval ![pA, pB]))
      (S.map (MvPolynomial.eval ![pA, pB]))) :
    MvPolynomial.eval ![pA, pB] ((1 - Q).det ^ 2) ≠ 0 ∧
      (((2 : ℝ) • (1 - Q.map (MvPolynomial.eval ![pA, pB]))⁻¹ - 1) *ᵥ
          ((1 - Q.map (MvPolynomial.eval ![pA, pB]))⁻¹ *ᵥ (1 : τ → ℝ))) i =
        MvPolynomial.eval ![pA, pB]
          ((((2 : MvPolynomial (Fin 2) ℝ) • (1 - Q).adjugate -
              (1 - Q).det • (1 : Matrix τ τ (MvPolynomial (Fin 2) ℝ))) *ᵥ
              ((1 - Q).adjugate *ᵥ (1 : τ → MvPolynomial (Fin 2) ℝ))) i) /
          MvPolynomial.eval ![pA, pB] ((1 - Q).det ^ 2) := by
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval ![pA, pB]
  let d : ℝ := φ (1 - Q).det
  have hd : d ≠ 0 := (Matrix.inv_one_sub_eq_adjugate_div_det φ Q S h i i).1
  refine ⟨by rw [map_pow]; exact pow_ne_zero 2 hd, ?_⟩
  let A := (1 - Q).adjugate
  let M := (1 - Q.map φ)⁻¹
  have hM (u v : τ) : M u v = φ (A u v) / d :=
    (Matrix.inv_one_sub_eq_adjugate_div_det φ Q S h u v).2
  have hLHS : (((2 : ℝ) • M - 1) *ᵥ (M *ᵥ (1 : τ → ℝ))) i =
      ∑ j : τ, (2 * M i j - (1 : Matrix τ τ ℝ) i j) * (∑ k : τ, M j k) := by
    simp [Matrix.mulVec, dotProduct]
  have hterm (j k : τ) :
      (2 * M i j - (1 : Matrix τ τ ℝ) i j) * M j k =
        φ (((2 : MvPolynomial (Fin 2) ℝ) * A i j -
          (if i = j then (1 - Q).det else 0)) * A j k) / d ^ 2 := by
    have hij : (1 : Matrix τ τ ℝ) i j = if i = j then 1 else 0 := by simp [Matrix.one_apply]
    rw [hM i j, hM j k, hij]
    by_cases h_ij : i = j
    · subst h_ij
      simp only [ite_true, map_mul, map_sub, map_ofNat]
      field_simp [hd]
      change (2 * φ (A i i) - d) * φ (A i k) = φ (A i k) * (2 * φ (A i i) - d)
      ring
    · simp only [h_ij, ite_false, map_mul, map_ofNat, sub_zero]
      field_simp [hd]
  rw [hLHS]
  have hsum :
      ∑ j : τ, (2 * M i j - (1 : Matrix τ τ ℝ) i j) * (∑ k : τ, M j k) =
        (∑ j : τ, ∑ k : τ,
          φ (((2 : MvPolynomial (Fin 2) ℝ) * A i j -
            (if i = j then (1 - Q).det else 0)) * A j k)) / d ^ 2 := by
    simp_rw [Finset.mul_sum, hterm, ← Finset.sum_div]
  rw [hsum]
  simp_rw [← map_sum]
  refine congrArg₂ (· / ·) (congrArg φ ?_) (map_pow φ _ 2).symm
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change (2 * A i j - (if i = j then (1 - Q).det else 0)) * A j k =
    ((2 : MvPolynomial (Fin 2) ℝ) • A i j - (if i = j then (1 - Q).det else 0)) * A j k
  simp [two_mul]

end PolynomialDurationHelpers

section CoinTossSetup

/-- Fair coin-toss initial distribution between `(0, 0, 2)` and `(0, 0, 4)` in conventional
side-out scoring to `n ≥ 1`. -/
noncomputable def soCoinTossInit {n : ℕ} (hn : 1 ≤ n) : SideOutState n → ℝ :=
  coinTossInit (sideOutInitA hn) (sideOutInitB hn)

/-- `soCoinTossInit hn` is a probability distribution on `SideOutState n`. -/
theorem isProbDist_soCoinTossInit {n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (soCoinTossInit hn) :=
  isProbDist_coinTossInit _ _

/-- Fair coin-toss initial distribution between `(0, 0, 1)` and `(0, 0, 2)` in modified rally
scoring to `n ≥ 1`. -/
noncomputable def mrCoinTossInit {n : ℕ} (hn : 1 ≤ n) : ModifiedRallyState n → ℝ :=
  coinTossInit (mrInitA hn) (mrInitB hn)

/-- `mrCoinTossInit hn` is a probability distribution on `ModifiedRallyState n`. -/
theorem isProbDist_mrCoinTossInit {n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (mrCoinTossInit hn) :=
  isProbDist_coinTossInit _ _

end CoinTossSetup

section SideOutStatistics

/-- Eventual win probability for Team A in side-out scoring to `n ≥ 1` when the first server is
chosen by a fair coin toss (`soCoinTossInit`), totalized to `0` off `validParamDomain`. -/
noncomputable def soCoinTossWinProb (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    (markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (soCoinTossInit hn)
          (isProbDist_soCoinTossInit hn))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))).real
      {ω : ℕ → SideOutState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr .teamA}
  else 0

/-- `soCoinTossWinProb` equals the average `(P(A wins | A first) + P(A wins | B first)) / 2`. -/
theorem soCoinTossWinProb_eq_avg {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soCoinTossWinProb n hn pA pB =
      (sideOutWinProbAFirst n hn pA pB + sideOutWinProbBFirst n hn pA pB) / 2 := by
  classical
  dsimp only [soCoinTossWinProb]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real_of_probDist
      (isAbsorbingBlock_sideOut hn hp)]
  rw [soCoinTossInit, sum_coinTossInit_mul, ← sideOutWinProb_eq_fund_mul hn hp (sideOutInitA hn),
    ← sideOutWinProb_eq_fund_mul hn hp (sideOutInitB hn)]
  rfl

/-- Rationality of `soCoinTossWinProb` on `validParamDomain`. -/
theorem isRationalOnValidDomain_soCoinTossWinProb (n : ℕ) (hn : 1 ≤ n) :
    IsRationalOnValidDomain (soCoinTossWinProb n hn) := by
  have havg : IsRationalOnValidDomain (fun pA pB ↦
      (1 / 2 : ℝ) * (sideOutWinProbAFirst n hn pA pB + sideOutWinProbBFirst n hn pA pB)) :=
    ((isRationalOnValidDomain_sideOutWinProb hn (sideOutInitA hn) .teamA).add
      (isRationalOnValidDomain_sideOutWinProb hn (sideOutInitB hn) .teamA)).half_mul
  rcases havg with ⟨num, den, h⟩
  refine ⟨num, den, fun pA pB hp ↦ ?_⟩
  obtain ⟨hden, heq⟩ := h pA pB hp
  refine ⟨hden, ?_⟩
  rw [soCoinTossWinProb_eq_avg hn hp, ← heq]
  ring

/-- `P(pA, pB)`: probability that Team A wins a side-out game to `11` under a fair coin toss. -/
noncomputable def sideOutWinProbCoinToss (pA pB : ℝ) : ℝ :=
  soCoinTossWinProb 11 (by decide) pA pB

/-- `P(pA, pB)` equals the average of the A-first and B-first win probabilities to `11`. -/
theorem sideOutWinProbCoinToss_eq_avg {pA pB : ℝ} (hp : validParamDomain pA pB) :
    sideOutWinProbCoinToss pA pB =
      (sideOutWinProbAFirst 11 (by decide) pA pB +
        sideOutWinProbBFirst 11 (by decide) pA pB) / 2 :=
  soCoinTossWinProb_eq_avg (by decide) hp

/-- Expected duration `E_i[T]` of a side-out game to `n ≥ 1` started from transient state `init`. -/
noncomputable def soMeanDurFrom (n : ℕ) (hn : 1 ≤ n) (init : SideOutState n)
    (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal
      ∂markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))
  else 0

/-- Second moment `E_i[T^2]` of the duration of a side-out game to `n ≥ 1` from `init`. -/
noncomputable def soSecondMomentDurFrom (n : ℕ) (hn : 1 ≤ n) (init : SideOutState n)
    (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal ^ 2
      ∂markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))
  else 0

/-- Fundamental-matrix formula for `soMeanDurFrom`. -/
theorem soMeanDurFrom_eq_fund {n : ℕ} (hn : 1 ≤ n) (init : SideOutState n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soMeanDurFrom n hn init pA pB =
      ((1 - sideOutQ n pA pB)⁻¹ *ᵥ (1 : SideOutState n → ℝ)) init := by
  classical
  dsimp only [soMeanDurFrom]
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal
    (isAbsorbingBlock_sideOut hn hp) init

/-- Fundamental-matrix formula for `soSecondMomentDurFrom`. -/
theorem soSecondMomentDurFrom_eq_fund {n : ℕ} (hn : 1 ≤ n) (init : SideOutState n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soSecondMomentDurFrom n hn init pA pB =
      (((2 : ℝ) • (1 - sideOutQ n pA pB)⁻¹ - 1) *ᵥ
        ((1 - sideOutQ n pA pB)⁻¹ *ᵥ (1 : SideOutState n → ℝ))) init := by
  classical
  dsimp only [soSecondMomentDurFrom]
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq
    (isAbsorbingBlock_sideOut hn hp) init

/-- Expected duration of a side-out game to `n ≥ 1` under fair coin toss `soCoinTossInit`. -/
noncomputable def soCoinTossMeanDur (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal
      ∂markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (soCoinTossInit hn)
          (isProbDist_soCoinTossInit hn))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))
  else 0

/-- Second moment of duration of a side-out game to `n ≥ 1` under fair coin toss. -/
noncomputable def soCoinTossSecondMomentDur (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal ^ 2
      ∂markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (soCoinTossInit hn)
          (isProbDist_soCoinTossInit hn))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))
  else 0

/-- Variance of duration of a side-out game to `n ≥ 1` under fair coin toss. -/
noncomputable def soCoinTossVarDur (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    Var[fun ω : ℕ → SideOutState n ⊕ Outcome ↦
        (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal;
        markovChainLaw
          (Matrix.transientInitMeasure (α := Outcome) (soCoinTossInit hn)
            (isProbDist_soCoinTossInit hn))
          (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_sideOut hn hp))]
  else 0

/-- Standard deviation of duration of a side-out game to `n ≥ 1` under fair coin toss. -/
noncomputable def soCoinTossSDDur (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) : ℝ :=
  Real.sqrt (soCoinTossVarDur n hn pA pB)

/-- Coin-toss mean duration equals the average `(E_{A first}[T] + E_{B first}[T]) / 2`. -/
theorem soCoinTossMeanDur_eq_avg {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soCoinTossMeanDur n hn pA pB =
      (soMeanDurFrom n hn (sideOutInitA hn) pA pB +
        soMeanDurFrom n hn (sideOutInitB hn) pA pB) / 2 := by
  classical
  dsimp only [soCoinTossMeanDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_of_probDist
      (isAbsorbingBlock_sideOut hn hp),
    soCoinTossInit, sum_coinTossInit_mul,
    ← soMeanDurFrom_eq_fund hn (sideOutInitA hn) hp,
    ← soMeanDurFrom_eq_fund hn (sideOutInitB hn) hp]

/-- Coin-toss second moment equals the average `(E_{A first}[T^2] + E_{B first}[T^2]) / 2`. -/
theorem soCoinTossSecondMomentDur_eq_avg {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soCoinTossSecondMomentDur n hn pA pB =
      (soSecondMomentDurFrom n hn (sideOutInitA hn) pA pB +
        soSecondMomentDurFrom n hn (sideOutInitB hn) pA pB) / 2 := by
  classical
  dsimp only [soCoinTossSecondMomentDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq_of_probDist
      (isAbsorbingBlock_sideOut hn hp),
    soCoinTossInit, sum_coinTossInit_mul,
    ← soSecondMomentDurFrom_eq_fund hn (sideOutInitA hn) hp,
    ← soSecondMomentDurFrom_eq_fund hn (sideOutInitB hn) hp]

/-- Coin-toss variance satisfies `Var(T) = E[T^2] - E[T]^2`. -/
theorem soCoinTossVarDur_eq_sub {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soCoinTossVarDur n hn pA pB =
      soCoinTossSecondMomentDur n hn pA pB - (soCoinTossMeanDur n hn pA pB) ^ 2 := by
  classical
  dsimp only [soCoinTossVarDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal_of_probDist
      (isAbsorbingBlock_sideOut hn hp),
    soCoinTossInit, sum_coinTossInit_mul, sum_coinTossInit_mul,
    ← soMeanDurFrom_eq_fund hn (sideOutInitA hn) hp,
    ← soMeanDurFrom_eq_fund hn (sideOutInitB hn) hp,
    ← soSecondMomentDurFrom_eq_fund hn (sideOutInitA hn) hp,
    ← soSecondMomentDurFrom_eq_fund hn (sideOutInitB hn) hp,
    soCoinTossMeanDur_eq_avg hn hp, soCoinTossSecondMomentDur_eq_avg hn hp]

/-- Coin-toss standard deviation equals `√(E[T^2] - E[T]^2)` with `E[T]` and `E[T^2]` averaged
across Team A and Team B serving first. -/
theorem soCoinTossSDDur_eq_sqrt_avg {n : ℕ} (hn : 1 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    soCoinTossSDDur n hn pA pB =
      Real.sqrt
        ((soSecondMomentDurFrom n hn (sideOutInitA hn) pA pB +
            soSecondMomentDurFrom n hn (sideOutInitB hn) pA pB) / 2 -
          ((soMeanDurFrom n hn (sideOutInitA hn) pA pB +
            soMeanDurFrom n hn (sideOutInitB hn) pA pB) / 2) ^ 2) := by
  rw [soCoinTossSDDur, soCoinTossVarDur_eq_sub hn hp, soCoinTossSecondMomentDur_eq_avg hn hp,
    soCoinTossMeanDur_eq_avg hn hp]

/-- Nonnegativity of `soCoinTossVarDur n hn pA pB`. -/
theorem soCoinTossVarDur_nonneg (n : ℕ) (hn : 1 ≤ n) (pA pB : ℝ) :
    0 ≤ soCoinTossVarDur n hn pA pB := by
  classical
  dsimp only [soCoinTossVarDur]
  split_ifs
  · exact variance_nonneg _ _
  · exact le_rfl

/-- Rationality of `soMeanDurFrom` on `validParamDomain`. -/
theorem isRationalOnValidDomain_soMeanDurFrom (n : ℕ) (hn : 1 ≤ n) (init : SideOutState n) :
    IsRationalOnValidDomain (soMeanDurFrom n hn init) := by
  refine ⟨((1 - sideOutQPoly n).adjugate *ᵥ (1 : SideOutState n → MvPolynomial (Fin 2) ℝ)) init,
    (1 - sideOutQPoly n).det, fun pA pB hp ↦ ?_⟩
  have hblock :
      Matrix.IsAbsorbingBlock ((sideOutQPoly n).map (MvPolynomial.eval ![pA, pB]))
        ((sideOutSPoly n).map (MvPolynomial.eval ![pA, pB])) := by
    rw [sideOutQPoly_map, sideOutSPoly_map]
    exact isAbsorbingBlock_sideOut hn hp
  obtain ⟨hdet, heq⟩ := inv_one_sub_mulVec_ones_eq_adjugate_div_det
    (sideOutQPoly n) (sideOutSPoly n) init pA pB hblock
  rw [sideOutQPoly_map] at heq
  exact ⟨hdet, (soMeanDurFrom_eq_fund hn init hp).trans heq⟩

/-- Rationality of `soSecondMomentDurFrom` on `validParamDomain`. -/
theorem isRationalOnValidDomain_soSecondMomentDurFrom (n : ℕ) (hn : 1 ≤ n)
    (init : SideOutState n) :
    IsRationalOnValidDomain (soSecondMomentDurFrom n hn init) := by
  refine ⟨(((2 : MvPolynomial (Fin 2) ℝ) • (1 - sideOutQPoly n).adjugate -
      (1 - sideOutQPoly n).det •
        (1 : Matrix (SideOutState n) (SideOutState n) (MvPolynomial (Fin 2) ℝ))) *ᵥ
      ((1 - sideOutQPoly n).adjugate *ᵥ (1 : SideOutState n → MvPolynomial (Fin 2) ℝ))) init,
    (1 - sideOutQPoly n).det ^ 2, fun pA pB hp ↦ ?_⟩
  have hblock :
      Matrix.IsAbsorbingBlock ((sideOutQPoly n).map (MvPolynomial.eval ![pA, pB]))
        ((sideOutSPoly n).map (MvPolynomial.eval ![pA, pB])) := by
    rw [sideOutQPoly_map, sideOutSPoly_map]
    exact isAbsorbingBlock_sideOut hn hp
  obtain ⟨hdet, heq⟩ := secondMoment_eq_adjugate_div_det_sq
    (sideOutQPoly n) (sideOutSPoly n) init pA pB hblock
  rw [sideOutQPoly_map] at heq
  exact ⟨hdet, (soSecondMomentDurFrom_eq_fund hn init hp).trans heq⟩

/-- Rationality of `soCoinTossMeanDur` and `soCoinTossVarDur` on `validParamDomain`. -/
theorem isRationalOnValidDomain_soCoinTossMean_and_var (n : ℕ) (hn : 1 ≤ n) :
    IsRationalOnValidDomain (soCoinTossMeanDur n hn) ∧
      IsRationalOnValidDomain (soCoinTossVarDur n hn) := by
  have hmean : IsRationalOnValidDomain (soCoinTossMeanDur n hn) := by
    have havg : IsRationalOnValidDomain (fun pA pB ↦
        (1 / 2 : ℝ) * (soMeanDurFrom n hn (sideOutInitA hn) pA pB +
          soMeanDurFrom n hn (sideOutInitB hn) pA pB)) :=
      ((isRationalOnValidDomain_soMeanDurFrom n hn (sideOutInitA hn)).add
        (isRationalOnValidDomain_soMeanDurFrom n hn (sideOutInitB hn))).half_mul
    rcases havg with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    exact ⟨hden, by rw [soCoinTossMeanDur_eq_avg hn hp, ← heq]; ring⟩
  have hsec : IsRationalOnValidDomain (soCoinTossSecondMomentDur n hn) := by
    have havg : IsRationalOnValidDomain (fun pA pB ↦
        (1 / 2 : ℝ) * (soSecondMomentDurFrom n hn (sideOutInitA hn) pA pB +
          soSecondMomentDurFrom n hn (sideOutInitB hn) pA pB)) :=
      ((isRationalOnValidDomain_soSecondMomentDurFrom n hn (sideOutInitA hn)).add
        (isRationalOnValidDomain_soSecondMomentDurFrom n hn (sideOutInitB hn))).half_mul
    rcases havg with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    exact ⟨hden, by rw [soCoinTossSecondMomentDur_eq_avg hn hp, ← heq]; ring⟩
  have hvar : IsRationalOnValidDomain (soCoinTossVarDur n hn) := by
    rcases hsec.sub (hmean.mul hmean) with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    refine ⟨hden, ?_⟩
    rw [soCoinTossVarDur_eq_sub hn hp, sq, ← heq]
  exact ⟨hmean, hvar⟩

/-- `E(pA, pB)`: expected duration of a side-out game to `11` under a fair coin toss. -/
noncomputable def sideOutMeanDurCoinToss (pA pB : ℝ) : ℝ :=
  soCoinTossMeanDur 11 (by decide) pA pB

/-- `SD(pA, pB)`: standard deviation of the duration of a side-out game to `11` under a fair coin
toss. -/
noncomputable def sideOutSDDurCoinToss (pA pB : ℝ) : ℝ :=
  soCoinTossSDDur 11 (by decide) pA pB

end SideOutStatistics

section ModifiedRallyStatistics

/-- Eventual win probability for Team A in modified rally scoring to `n ≥ 3` when the first
server is chosen by a fair coin toss (`mrCoinTossInit`). -/
noncomputable def mrCoinTossWinProb (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    (markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (mrCoinTossInit (by omega))
          (isProbDist_mrCoinTossInit (by omega)))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))).real
      {ω : ℕ → ModifiedRallyState n ⊕ Outcome | ∃ N : ℕ, ∀ m ≥ N, ω m = Sum.inr .teamA}
  else 0

/-- `mrCoinTossWinProb` equals `(P(A wins | A first) + P(A wins | B first)) / 2`. -/
theorem mrCoinTossWinProb_eq_avg {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrCoinTossWinProb n hn pA pB =
      (mrWinProbFromA n hn pA pB + mrWinProbFromB n hn pA pB) / 2 := by
  classical
  dsimp only [mrCoinTossWinProb]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real_of_probDist
      (isAbsorbingBlock_mr hn hp),
    mrCoinTossInit, sum_coinTossInit_mul,
    ← mrWinProb_eq_inv_one_sub_mul hn (mrInitA (by omega)) .teamA hp,
    ← mrWinProb_eq_inv_one_sub_mul hn (mrInitB (by omega)) .teamA hp]
  rfl

/-- Rationality of `mrCoinTossWinProb` on `validParamDomain`. -/
theorem isRationalOnValidDomain_mrCoinTossWinProb (n : ℕ) (hn : 3 ≤ n) :
    IsRationalOnValidDomain (mrCoinTossWinProb n hn) := by
  have havg : IsRationalOnValidDomain (fun pA pB ↦
      (1 / 2 : ℝ) * (mrWinProbFromA n hn pA pB + mrWinProbFromB n hn pA pB)) :=
    ((isRationalOnValidDomain_mrWinProb hn (mrInitA (by omega)) .teamA).add
      (isRationalOnValidDomain_mrWinProb hn (mrInitB (by omega)) .teamA)).half_mul
  rcases havg with ⟨num, den, h⟩
  refine ⟨num, den, fun pA pB hp ↦ ?_⟩
  obtain ⟨hden, heq⟩ := h pA pB hp
  exact ⟨hden, by rw [mrCoinTossWinProb_eq_avg hn hp, ← heq]; ring⟩

/-- `P^*(pA, pB)`: probability that Team A wins a modified rally game to `21` under a fair coin
toss. -/
noncomputable def mrWinProbCoinToss (pA pB : ℝ) : ℝ :=
  mrCoinTossWinProb 21 (by decide) pA pB

/-- `P^*(pA, pB)` equals the average of the A-first and B-first win probabilities to `21`. -/
theorem mrWinProbCoinToss_eq_avg {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrWinProbCoinToss pA pB =
      (mrWinProbFromA 21 (by decide) pA pB + mrWinProbFromB 21 (by decide) pA pB) / 2 :=
  mrCoinTossWinProb_eq_avg (by decide) hp

/-- Expected duration `E_i[T]` of a modified rally game to `n ≥ 3` started from `init`. -/
noncomputable def mrMeanDurFrom (n : ℕ) (hn : 3 ≤ n) (init : ModifiedRallyState n)
    (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal
      ∂markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))
  else 0

/-- Second moment `E_i[T^2]` of the duration of a modified rally game to `n ≥ 3` from `init`. -/
noncomputable def mrSecondMomentDurFrom (n : ℕ) (hn : 3 ≤ n) (init : ModifiedRallyState n)
    (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal ^ 2
      ∂markovChainLaw (Measure.dirac (Sum.inl init))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))
  else 0

/-- Fundamental-matrix formula for `mrMeanDurFrom`. -/
theorem mrMeanDurFrom_eq_fund {n : ℕ} (hn : 3 ≤ n) (init : ModifiedRallyState n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrMeanDurFrom n hn init pA pB =
      ((1 - mrQ n pA pB)⁻¹ *ᵥ (1 : ModifiedRallyState n → ℝ)) init := by
  classical
  dsimp only [mrMeanDurFrom]
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal (isAbsorbingBlock_mr hn hp) init

/-- Fundamental-matrix formula for `mrSecondMomentDurFrom`. -/
theorem mrSecondMomentDurFrom_eq_fund {n : ℕ} (hn : 3 ≤ n) (init : ModifiedRallyState n)
    {pA pB : ℝ} (hp : validParamDomain pA pB) :
    mrSecondMomentDurFrom n hn init pA pB =
      (((2 : ℝ) • (1 - mrQ n pA pB)⁻¹ - 1) *ᵥ
        ((1 - mrQ n pA pB)⁻¹ *ᵥ (1 : ModifiedRallyState n → ℝ))) init := by
  classical
  dsimp only [mrSecondMomentDurFrom]
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq (isAbsorbingBlock_mr hn hp) init

/-- Expected duration of a modified rally game to `n ≥ 3` under fair coin toss `mrCoinTossInit`.
-/
noncomputable def mrCoinTossMeanDur (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal
      ∂markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (mrCoinTossInit (by omega))
          (isProbDist_mrCoinTossInit (by omega)))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))
  else 0

/-- Second moment of duration of a modified rally game to `n ≥ 3` under fair coin toss. -/
noncomputable def mrCoinTossSecondMomentDur (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    ∫ ω, (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal ^ 2
      ∂markovChainLaw
        (Matrix.transientInitMeasure (α := Outcome) (mrCoinTossInit (by omega))
          (isProbDist_mrCoinTossInit (by omega)))
        (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))
  else 0

/-- Variance of duration of a modified rally game to `n ≥ 3` under fair coin toss. -/
noncomputable def mrCoinTossVarDur (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ := by
  classical
  exact if hp : validParamDomain pA pB then
    Var[fun ω : ℕ → ModifiedRallyState n ⊕ Outcome ↦
        (ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (Set.range Sum.inr) 0 ω)).toReal;
        markovChainLaw
          (Matrix.transientInitMeasure (α := Outcome) (mrCoinTossInit (by omega))
            (isProbDist_mrCoinTossInit (by omega)))
          (Matrix.IsAbsorbingBlock.toKernel (isAbsorbingBlock_mr hn hp))]
  else 0

/-- Standard deviation of duration of a modified rally game to `n ≥ 3` under fair coin toss. -/
noncomputable def mrCoinTossSDDur (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) : ℝ :=
  Real.sqrt (mrCoinTossVarDur n hn pA pB)

/-- Coin-toss mean duration equals the average `(E_{A first}[T] + E_{B first}[T]) / 2`. -/
theorem mrCoinTossMeanDur_eq_avg {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrCoinTossMeanDur n hn pA pB =
      (mrMeanDurFrom n hn (mrInitA (by omega)) pA pB +
        mrMeanDurFrom n hn (mrInitB (by omega)) pA pB) / 2 := by
  classical
  dsimp only [mrCoinTossMeanDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_of_probDist
      (isAbsorbingBlock_mr hn hp),
    mrCoinTossInit, sum_coinTossInit_mul,
    ← mrMeanDurFrom_eq_fund hn (mrInitA (by omega)) hp,
    ← mrMeanDurFrom_eq_fund hn (mrInitB (by omega)) hp]

/-- Coin-toss second moment equals the average `(E_{A first}[T^2] + E_{B first}[T^2]) / 2`. -/
theorem mrCoinTossSecondMomentDur_eq_avg {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrCoinTossSecondMomentDur n hn pA pB =
      (mrSecondMomentDurFrom n hn (mrInitA (by omega)) pA pB +
        mrSecondMomentDurFrom n hn (mrInitB (by omega)) pA pB) / 2 := by
  classical
  dsimp only [mrCoinTossSecondMomentDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_sq_of_probDist
      (isAbsorbingBlock_mr hn hp),
    mrCoinTossInit, sum_coinTossInit_mul,
    ← mrSecondMomentDurFrom_eq_fund hn (mrInitA (by omega)) hp,
    ← mrSecondMomentDurFrom_eq_fund hn (mrInitB (by omega)) hp]

/-- Coin-toss variance satisfies `Var(T) = E[T^2] - E[T]^2`. -/
theorem mrCoinTossVarDur_eq_sub {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrCoinTossVarDur n hn pA pB =
      mrCoinTossSecondMomentDur n hn pA pB - (mrCoinTossMeanDur n hn pA pB) ^ 2 := by
  classical
  dsimp only [mrCoinTossVarDur]
  rw [dite_eq_left_of_eq_true (eq_true hp),
    Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal_of_probDist
      (isAbsorbingBlock_mr hn hp),
    mrCoinTossInit, sum_coinTossInit_mul, sum_coinTossInit_mul,
    ← mrMeanDurFrom_eq_fund hn (mrInitA (by omega)) hp,
    ← mrMeanDurFrom_eq_fund hn (mrInitB (by omega)) hp,
    ← mrSecondMomentDurFrom_eq_fund hn (mrInitA (by omega)) hp,
    ← mrSecondMomentDurFrom_eq_fund hn (mrInitB (by omega)) hp,
    mrCoinTossMeanDur_eq_avg hn hp, mrCoinTossSecondMomentDur_eq_avg hn hp]

/-- Coin-toss standard deviation equals `√(E[T^2] - E[T]^2)` with `E[T]` and `E[T^2]` averaged
across Team A and Team B serving first. -/
theorem mrCoinTossSDDur_eq_sqrt_avg {n : ℕ} (hn : 3 ≤ n) {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    mrCoinTossSDDur n hn pA pB =
      Real.sqrt
        ((mrSecondMomentDurFrom n hn (mrInitA (by omega)) pA pB +
            mrSecondMomentDurFrom n hn (mrInitB (by omega)) pA pB) / 2 -
          ((mrMeanDurFrom n hn (mrInitA (by omega)) pA pB +
            mrMeanDurFrom n hn (mrInitB (by omega)) pA pB) / 2) ^ 2) := by
  rw [mrCoinTossSDDur, mrCoinTossVarDur_eq_sub hn hp, mrCoinTossSecondMomentDur_eq_avg hn hp,
    mrCoinTossMeanDur_eq_avg hn hp]

/-- Nonnegativity of `mrCoinTossVarDur n hn pA pB`. -/
theorem mrCoinTossVarDur_nonneg (n : ℕ) (hn : 3 ≤ n) (pA pB : ℝ) :
    0 ≤ mrCoinTossVarDur n hn pA pB := by
  classical
  dsimp only [mrCoinTossVarDur]
  split_ifs
  · exact variance_nonneg _ _
  · exact le_rfl

/-- Rationality of `mrMeanDurFrom` on `validParamDomain`. -/
theorem isRationalOnValidDomain_mrMeanDurFrom (n : ℕ) (hn : 3 ≤ n)
    (init : ModifiedRallyState n) :
    IsRationalOnValidDomain (mrMeanDurFrom n hn init) := by
  refine ⟨((1 - mrQPoly n).adjugate *ᵥ (1 : ModifiedRallyState n → MvPolynomial (Fin 2) ℝ)) init,
    (1 - mrQPoly n).det, fun pA pB hp ↦ ?_⟩
  have hblock :
      Matrix.IsAbsorbingBlock ((mrQPoly n).map (MvPolynomial.eval ![pA, pB]))
        ((mrSPoly n).map (MvPolynomial.eval ![pA, pB])) := by
    have heval : MvPolynomial.eval ![pA, pB] = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB] :=
      rfl
    rw [heval, mrQPoly_map_eval, mrSPoly_map_eval]
    exact isAbsorbingBlock_mr hn hp
  obtain ⟨hdet, heq⟩ := inv_one_sub_mulVec_ones_eq_adjugate_div_det
    (mrQPoly n) (mrSPoly n) init pA pB hblock
  have heval : MvPolynomial.eval ![pA, pB] = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB] := rfl
  rw [heval, mrQPoly_map_eval] at heq
  exact ⟨hdet, (mrMeanDurFrom_eq_fund hn init hp).trans heq⟩

/-- Rationality of `mrSecondMomentDurFrom` on `validParamDomain`. -/
theorem isRationalOnValidDomain_mrSecondMomentDurFrom (n : ℕ) (hn : 3 ≤ n)
    (init : ModifiedRallyState n) :
    IsRationalOnValidDomain (mrSecondMomentDurFrom n hn init) := by
  refine ⟨(((2 : MvPolynomial (Fin 2) ℝ) • (1 - mrQPoly n).adjugate -
      (1 - mrQPoly n).det •
        (1 : Matrix (ModifiedRallyState n) (ModifiedRallyState n) (MvPolynomial (Fin 2) ℝ))) *ᵥ
      ((1 - mrQPoly n).adjugate *ᵥ (1 : ModifiedRallyState n → MvPolynomial (Fin 2) ℝ))) init,
    (1 - mrQPoly n).det ^ 2, fun pA pB hp ↦ ?_⟩
  have hblock :
      Matrix.IsAbsorbingBlock ((mrQPoly n).map (MvPolynomial.eval ![pA, pB]))
        ((mrSPoly n).map (MvPolynomial.eval ![pA, pB])) := by
    have heval : MvPolynomial.eval ![pA, pB] = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB] :=
      rfl
    rw [heval, mrQPoly_map_eval, mrSPoly_map_eval]
    exact isAbsorbingBlock_mr hn hp
  obtain ⟨hdet, heq⟩ := secondMoment_eq_adjugate_div_det_sq
    (mrQPoly n) (mrSPoly n) init pA pB hblock
  have heval : MvPolynomial.eval ![pA, pB] = MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB] := rfl
  rw [heval, mrQPoly_map_eval] at heq
  exact ⟨hdet, (mrSecondMomentDurFrom_eq_fund hn init hp).trans heq⟩

/-- Rationality of `mrCoinTossMeanDur` and `mrCoinTossVarDur` on `validParamDomain`. -/
theorem isRationalOnValidDomain_mrCoinTossMean_and_var (n : ℕ) (hn : 3 ≤ n) :
    IsRationalOnValidDomain (mrCoinTossMeanDur n hn) ∧
      IsRationalOnValidDomain (mrCoinTossVarDur n hn) := by
  have hmean : IsRationalOnValidDomain (mrCoinTossMeanDur n hn) := by
    have havg : IsRationalOnValidDomain (fun pA pB ↦
        (1 / 2 : ℝ) * (mrMeanDurFrom n hn (mrInitA (by omega)) pA pB +
          mrMeanDurFrom n hn (mrInitB (by omega)) pA pB)) :=
      ((isRationalOnValidDomain_mrMeanDurFrom n hn (mrInitA (by omega))).add
        (isRationalOnValidDomain_mrMeanDurFrom n hn (mrInitB (by omega)))).half_mul
    rcases havg with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    exact ⟨hden, by rw [mrCoinTossMeanDur_eq_avg hn hp, ← heq]; ring⟩
  have hsec : IsRationalOnValidDomain (mrCoinTossSecondMomentDur n hn) := by
    have havg : IsRationalOnValidDomain (fun pA pB ↦
        (1 / 2 : ℝ) * (mrSecondMomentDurFrom n hn (mrInitA (by omega)) pA pB +
          mrSecondMomentDurFrom n hn (mrInitB (by omega)) pA pB)) :=
      ((isRationalOnValidDomain_mrSecondMomentDurFrom n hn (mrInitA (by omega))).add
        (isRationalOnValidDomain_mrSecondMomentDurFrom n hn (mrInitB (by omega)))).half_mul
    rcases havg with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    exact ⟨hden, by rw [mrCoinTossSecondMomentDur_eq_avg hn hp, ← heq]; ring⟩
  have hvar : IsRationalOnValidDomain (mrCoinTossVarDur n hn) := by
    rcases hsec.sub (hmean.mul hmean) with ⟨num, den, h⟩
    refine ⟨num, den, fun pA pB hp ↦ ?_⟩
    obtain ⟨hden, heq⟩ := h pA pB hp
    refine ⟨hden, ?_⟩
    rw [mrCoinTossVarDur_eq_sub hn hp, sq, ← heq]
  exact ⟨hmean, hvar⟩

/-- `E^*(pA, pB)`: expected duration of a modified rally game to `21` under a fair coin toss. -/
noncomputable def mrMeanDurCoinToss (pA pB : ℝ) : ℝ :=
  mrCoinTossMeanDur 21 (by decide) pA pB

/-- `SD^*(pA, pB)`: standard deviation of the duration of a modified rally game to `21` under a
fair coin toss. -/
noncomputable def mrSDDurCoinToss (pA pB : ℝ) : ℝ :=
  mrCoinTossSDDur 21 (by decide) pA pB

end ModifiedRallyStatistics

section ComparisonSummary

/-- Section 6 comparison summary (`P`, `P^*`, `E`, `E^*`, `SD`, `SD^*`):
1. `P(pA, pB)` (side-out to `11`) and `P^*(pA, pB)` (modified rally to `21`) equal the fair
   averages of A-first and B-first win probabilities and are rational on `[0, 1]^2 \ {(0, 0)}`.
2. `E(pA, pB)` and `E^*(pA, pB)` equal the fair averages of A-first and B-first expected game
   durations and are rational on `[0, 1]^2 \ {(0, 0)}`.
3. `SD(pA, pB)` and `SD^*(pA, pB)` equal `√(E[T^2] - E[T]^2)`, where both the second moment and
   the mean are the fair averages of A-first and B-first moments, and the variances are rational
   on `[0, 1]^2 \ {(0, 0)}`. -/
theorem section6_comparison_formulas :
    (∀ pA pB : ℝ, validParamDomain pA pB →
      sideOutWinProbCoinToss pA pB =
        (sideOutWinProbAFirst 11 (by decide) pA pB +
          sideOutWinProbBFirst 11 (by decide) pA pB) / 2 ∧
      mrWinProbCoinToss pA pB =
        (mrWinProbFromA 21 (by decide) pA pB +
          mrWinProbFromB 21 (by decide) pA pB) / 2 ∧
      sideOutMeanDurCoinToss pA pB =
        (soMeanDurFrom 11 (by decide) (sideOutInitA (by decide)) pA pB +
          soMeanDurFrom 11 (by decide) (sideOutInitB (by decide)) pA pB) / 2 ∧
      mrMeanDurCoinToss pA pB =
        (mrMeanDurFrom 21 (by decide) (mrInitA (by omega)) pA pB +
          mrMeanDurFrom 21 (by decide) (mrInitB (by omega)) pA pB) / 2 ∧
      sideOutSDDurCoinToss pA pB =
        Real.sqrt
          ((soSecondMomentDurFrom 11 (by decide) (sideOutInitA (by decide)) pA pB +
              soSecondMomentDurFrom 11 (by decide) (sideOutInitB (by decide)) pA pB) / 2 -
            ((soMeanDurFrom 11 (by decide) (sideOutInitA (by decide)) pA pB +
              soMeanDurFrom 11 (by decide) (sideOutInitB (by decide)) pA pB) / 2) ^ 2) ∧
      mrSDDurCoinToss pA pB =
        Real.sqrt
          ((mrSecondMomentDurFrom 21 (by decide) (mrInitA (by omega)) pA pB +
              mrSecondMomentDurFrom 21 (by decide) (mrInitB (by omega)) pA pB) / 2 -
            ((mrMeanDurFrom 21 (by decide) (mrInitA (by omega)) pA pB +
              mrMeanDurFrom 21 (by decide) (mrInitB (by omega)) pA pB) / 2) ^ 2)) ∧
      IsRationalOnValidDomain sideOutWinProbCoinToss ∧
      IsRationalOnValidDomain mrWinProbCoinToss ∧
      IsRationalOnValidDomain sideOutMeanDurCoinToss ∧
      IsRationalOnValidDomain mrMeanDurCoinToss ∧
      IsRationalOnValidDomain (soCoinTossVarDur 11 (by decide)) ∧
      IsRationalOnValidDomain (mrCoinTossVarDur 21 (by decide)) :=
  ⟨fun _ _ hp ↦ ⟨sideOutWinProbCoinToss_eq_avg hp, mrWinProbCoinToss_eq_avg hp,
      soCoinTossMeanDur_eq_avg (by decide) hp, mrCoinTossMeanDur_eq_avg (by decide) hp,
      soCoinTossSDDur_eq_sqrt_avg (by decide) hp, mrCoinTossSDDur_eq_sqrt_avg (by decide) hp⟩,
    isRationalOnValidDomain_soCoinTossWinProb 11 (by decide),
    isRationalOnValidDomain_mrCoinTossWinProb 21 (by decide),
    (isRationalOnValidDomain_soCoinTossMean_and_var 11 (by decide)).1,
    (isRationalOnValidDomain_mrCoinTossMean_and_var 21 (by decide)).1,
    (isRationalOnValidDomain_soCoinTossMean_and_var 11 (by decide)).2,
    (isRationalOnValidDomain_mrCoinTossMean_and_var 21 (by decide)).2⟩

/-- Equal-skill coin-toss probability invariance: when `pA = pB = x ∈ (0, 1]`, under a fair coin
toss Team A wins with probability `1/2` in side-out scoring to `n ≥ 1`. -/
theorem soCoinTossWinProb_diag {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    soCoinTossWinProb n hn x x = 1 / 2 := by
  have hp := validParamDomain_diag hx0 hx1
  rw [soCoinTossWinProb_eq_avg hn hp]
  have hB : sideOutWinProbBFirst n hn x x = 1 - sideOutWinProbAFirst n hn x x := by
    have hsum := sideOutWinProb_add_compl hn hp (sideOutInitB hn)
    have hdiag := (sideOutAdvantage_diag_eq n hn hx0 hx1).1
    rw [sideOutWinProbAFirst_def, sideOutWinProbBFirst_def]
    linarith
  rw [hB]
  ring

/-- Equal-skill coin-toss probability invariance: when `pA = pB = x ∈ (0, 1]`, under a fair coin
toss Team A wins with probability `1/2` in modified rally scoring to `n ≥ 3`. -/
theorem mrCoinTossWinProb_diag {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    mrCoinTossWinProb n hn x x = 1 / 2 := by
  have hp := validParamDomain_diag hx0 hx1
  rw [mrCoinTossWinProb_eq_avg hn hp]
  have hdiag := (thm_windiff_mr hn).2 x hx0 hx1
  have hmr : mrAdvantage n hn x x = mrWinProbFromA n hn x x - mrWinProbFromB n hn x x := rfl
  have hf : mrFirstServeWinProb n hn x = mrWinProbFromA n hn x x := rfl
  linarith [hdiag, hmr, hf]

/-- Concrete non-degenerate (`n = 3`, `n = 4`) sanity checks for Section 6 statistics: state counts
(`22` and `36` transient states in modified rally; `492` in side-out `11`, `886` in modified rally
`21`), equal-skill coin-toss symmetry (`P = 1/2`), and finite nonnegative variances on `(0.44,
0.44)`. -/
theorem section6_sanity_checks :
    Fintype.card (ModifiedRallyState 3) = 22 ∧
      Fintype.card (ModifiedRallyState 4) = 36 ∧
      Fintype.card (SideOutState 11) = 492 ∧
      Fintype.card (ModifiedRallyState 21) = 886 ∧
      soCoinTossWinProb 3 (by decide) (11 / 25) (11 / 25) = 1 / 2 ∧
      mrCoinTossWinProb 3 (by decide) (11 / 25) (11 / 25) = 1 / 2 ∧
      mrCoinTossWinProb 4 (by decide) (11 / 25) (11 / 25) = 1 / 2 ∧
      0 ≤ soCoinTossVarDur 3 (by decide) (11 / 25) (11 / 25) ∧
      0 ≤ mrCoinTossVarDur 3 (by decide) (11 / 25) (11 / 25) ∧
      0 ≤ mrCoinTossVarDur 4 (by decide) (11 / 25) (11 / 25) :=
  ⟨by rw [card_modifiedRallyState (by norm_num : 1 ≤ 3)]; norm_num,
   by rw [card_modifiedRallyState (by norm_num : 1 ≤ 4)]; norm_num,
   card_sideOutState_eleven,
   by rw [card_modifiedRallyState (by norm_num : 1 ≤ 21)]; norm_num,
   soCoinTossWinProb_diag (by norm_num : 1 ≤ 3) (by norm_num) (by norm_num),
   mrCoinTossWinProb_diag (by norm_num : 3 ≤ 3) (by norm_num) (by norm_num),
   mrCoinTossWinProb_diag (by norm_num : 3 ≤ 4) (by norm_num) (by norm_num),
   soCoinTossVarDur_nonneg 3 (by norm_num : 1 ≤ 3) _ _,
   mrCoinTossVarDur_nonneg 3 (by norm_num : 3 ≤ 3) _ _,
   mrCoinTossVarDur_nonneg 4 (by norm_num : 3 ≤ 4) _ _⟩

end ComparisonSummary

end Papers.arxiv_2303_02942
