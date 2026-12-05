module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzo Maruyama, Takeru Matsuda, "Minimaxity
   under half-Cauchy type priors", arXiv:2308.09339, https://arxiv.org/abs/2308.09339. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2308_09339.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Explicit Minimax Prior Families, Errata Counterexamples, and Posterior Sampling

Explicit parameter families satisfying the minimaxity criteria (Section 4) and the
Metropolis-within-Gibbs / Rao--Blackwellized posterior sampling identities (Section 5.1) of
Maruyama and Matsuda (`arXiv:2308.09339v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.halfCauchyVariantParam`: optimal symmetric exponent
  `a_* = (-3p + 4 + \sqrt{9p^2 - 8p + 48})/4 \in (0, 1)` (`\eqref{a_star}`) for `p \ge 7`.
- `Papers.arxiv_2308_09339.logDerivRatio_logAdjustedH`,
  `Papers.arxiv_2308_09339.antitoneOn_logDerivRatio_logAdjustedH`,
  `Papers.arxiv_2308_09339.monotoneOn_logDerivRatio_logAdjustedH`: logarithmic-derivative ratio
  `H(\kappa) = -c_2 c_1 / (1 + c_1 \log(1/\kappa))` and monotonicity on `[0, 1]` for the
  log-adjusted modifier `h(\kappa) = (1 + c_1 \log(1/\kappa))^{c_2}`.
- `Papers.arxiv_2308_09339.integrableOn_inv_mul_logAdjustedH_neg_two`,
  `Papers.arxiv_2308_09339.integral_inv_mul_logAdjustedH_neg_two`,
  `Papers.arxiv_2308_09339.not_integrableOn_inv_mul_logAdjustedH_neg_one`: propriety at `c_2 = -2`
  and impropriety at `c_2 = -1` on the boundary `a = 0`.
- `Papers.arxiv_2308_09339.logDerivRatio_hypergeometricH`,
  `Papers.arxiv_2308_09339.hasDerivAt_logDerivRatio_hypergeometricH`,
  `Papers.arxiv_2308_09339.antitoneOn_logDerivRatio_hypergeometricH`,
  `Papers.arxiv_2308_09339.monotoneOn_logDerivRatio_hypergeometricH`: Lemma 4.1
  (`\ref{lem:c3c4d}`) characterizing monotonicity of `H(\kappa)` for the hypergeometric
  inverted-beta modifier `h(\kappa) = (1 + c_3\kappa)^{c_4}\exp(d\kappa)`.
- `Papers.arxiv_2308_09339.erratum_cor_minimax_hypergeometric_counterexample`: genuine-carrier
  counterexample to the sign error in Corollary 4.2 Part 1 (`\ref{2.cor.minimax.example.1}`).
- `Papers.arxiv_2308_09339.posteriorBetaCond_prop_gaussian`,
  `Papers.arxiv_2308_09339.posteriorKappaUnnorm`,
  `Papers.arxiv_2308_09339.betaProposalUnnorm`,
  `Papers.arxiv_2308_09339.mhAccept`,
  `Papers.arxiv_2308_09339.independentMHAcceptance_detailedBalance`,
  `Papers.arxiv_2308_09339.raoBlackwell_conditional_mean`,
  `Papers.arxiv_2308_09339.raoBlackwell_bayesEstimator`: posterior full conditionals, detailed
  balance of the independent Metropolis--Hastings kernel, and Rao--Blackwellization identities.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 4,
  `\eqref{a_star}`, Corollary 4.1,
  `\eqref{minimax.proper.boundary.1}`--`\eqref{choice.ex1}`, Lemma 4.1,
  Corollary 4.2, and Section 5.1.

## Formalization Notes

- In `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`), Corollary 4.2 Part 1
  (`\ref{2.cor.minimax.example.1}`, line 987) prints `d + c_3 c_4 / (1 + c_3) \ge -(p/2 - a - 2)`
  instead of `-(p/2 + a + 2)` from Corollary 3.1 Part 1 (`\ref{cor.minimax.1}`). At
  `p = 6, a = -5/2, c_3 = 1, c_4 = 0, d = -3`, all standing hypotheses and the printed inequality
  `-3 \ge -7/2` hold, while `H(1) = -3 < -5/2 = -(p/2 + a + 2)`.
- In `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`), Section 4.2 (lines 849--850) writes
  `\int_0^1 \kappa^{-1} (1 + c_1 \log(1/\kappa))^{-2}\,d\kappa = \int_1^\infty (1 + c_1 t)^{-2}\,dt`
  `= 1/(c_1(1 + c_1))`; under `t = \log(1/\kappa)` the lower limit at `\kappa = 1` is `t = 0`,
  giving exact value `1/c_1`.
-/

public section

namespace Papers.arxiv_2308_09339

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Section 4.1: Symmetric variant of the half-Cauchy prior -/

/-- Optimal common shrinkage exponent `a_* = (-3p + 4 + \sqrt{9p^2 - 8p + 48})/4` (`\eqref{a_star}`)
for the half-Cauchy variant `\pi(\kappa) = \kappa^{a_*-1}(1-\kappa)^{a_*-1}` (`h(\kappa) \equiv 1`).
-/
@[expose] noncomputable def halfCauchyVariantParam (p : ℕ) : ℝ :=
  (-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4

theorem halfCauchyVariantParam_def (p : ℕ) :
    halfCauchyVariantParam p =
      (-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4 :=
  rfl

@[simp]
theorem halfCauchyVariantParam_apply (p : ℕ) :
    halfCauchyVariantParam p =
      (-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4 :=
  rfl

/-- For every `p \ge 7`, the optimal half-Cauchy variant parameter `a_*` lies in `(0, 1)`. -/
theorem halfCauchyVariantParam_mem_Ioo {p : ℕ} (hp : 7 ≤ p) :
    0 < halfCauchyVariantParam p ∧ halfCauchyVariantParam p < 1 := by
  have hp' : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hdisc_nonneg : 0 ≤ 9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 := by nlinarith
  have hlow_sq : (3 * (p : ℝ) - 4) ^ 2 < 9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 := by nlinarith
  have hlow : 3 * (p : ℝ) - 4 < Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * (p : ℝ) - 4)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlow_sq
  have hhigh_sq : 9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 < (3 * (p : ℝ)) ^ 2 := by nlinarith
  have hhigh : Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48) < 3 * (p : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * (p : ℝ))]
    exact Real.sqrt_lt_sqrt hdisc_nonneg hhigh_sq
  rw [halfCauchyVariantParam_apply]
  constructor <;> linarith

/-- Fixed-point identity `(p + 2a_* + 2) / (3p/2 + a_*) = a_*` characterizing `a_*` for `p \ge 7`.
-/
theorem halfCauchyVariantParam_fixedPoint {p : ℕ} (hp : 7 ≤ p) :
    ((p : ℝ) + 2 * halfCauchyVariantParam p + 2) /
        (3 * (p : ℝ) / 2 + halfCauchyVariantParam p) =
      halfCauchyVariantParam p := by
  have hp' : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have ha0 : 0 < halfCauchyVariantParam p := (halfCauchyVariantParam_mem_Ioo hp).1
  have hden : 3 * (p : ℝ) / 2 + halfCauchyVariantParam p ≠ 0 := by linarith
  have hdisc_nonneg : 0 ≤ 9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 := by nlinarith
  have hsq : Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48) ^ 2 =
      9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 :=
    Real.sq_sqrt hdisc_nonneg
  rw [div_eq_iff hden, halfCauchyVariantParam_apply]
  calc
    (p : ℝ) + 2 * ((-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4) + 2
      = ((-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4) *
          (3 * (p : ℝ) / 2 +
            (-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4) -
          (Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48) ^ 2 -
            (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 16 := by ring
    _ = ((-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4) *
          (3 * (p : ℝ) / 2 +
            (-3 * (p : ℝ) + 4 + Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48)) / 4) := by
        rw [hsq]
        ring

/-- Minimality of `a_*`: for `p \ge 7`, `a_*` is the smallest parameter `a \in (0, 1)` satisfying
`(p + 2a + 2)/(3p/2 + a) \le a`. -/
theorem halfCauchyVariantParam_minimal {p : ℕ} (hp : 7 ≤ p) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ a) :
    halfCauchyVariantParam p ≤ a := by
  have hp' : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hden : 0 < 3 * (p : ℝ) / 2 + a := by linarith [ha.1]
  have hmul : (p : ℝ) + 2 * a + 2 ≤ a * (3 * (p : ℝ) / 2 + a) := (div_le_iff₀ hden).mp hle
  have hsq_le : 9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48 ≤ (4 * a + 3 * (p : ℝ) - 4) ^ 2 := by
    nlinarith
  have hsqrt_le : Real.sqrt (9 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 48) ≤ 4 * a + 3 * (p : ℝ) - 4 := by
    rw [← Real.sqrt_sq (by linarith [ha.1] : 0 ≤ 4 * a + 3 * (p : ℝ) - 4)]
    exact Real.sqrt_le_sqrt hsq_le
  rw [halfCauchyVariantParam_apply]
  linarith

/-! ### Section 4.2: Log-adjusted prior `h(\kappa) = (1 + c_1 \log(1/\kappa))^{c_2}` -/

/-- Exact formula `H(\kappa) = -c_2 c_1 / (1 + c_1 \log(1/\kappa))` for `\kappa \in (0, 1]` under
the log-adjusted modifier `h(\kappa) = (1 + c_1 \log(1/\kappa))^{c_2}` (`c_1 > 0`). -/
theorem logDerivRatio_logAdjustedH {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    logDerivRatio (logAdjustedH c₁ c₂) κ =
      -c₂ * c₁ / (1 + c₁ * Real.log (1 / κ)) := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  have hbase_pos : 0 < 1 + c₁ * Real.log (1 / κ) := by
    have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg ((one_le_div hκ.1).mpr hκ.2)
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₁.le hlog)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(κ ^ 2)⁻¹) κ := by
    simpa [one_div] using hasDerivAt_inv hκ0
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(κ ^ 2)⁻¹ / (1 / κ)) κ :=
    hdiv.log (div_ne_zero one_ne_zero hκ0)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x))
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ))) κ :=
    (hlog.const_mul c₁).const_add 1
  have hpow : HasDerivAt (logAdjustedH c₁ c₂)
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ)) * c₂ *
        (1 + c₁ * Real.log (1 / κ)) ^ (c₂ - 1)) κ := by
    rw [logAdjustedH_def]
    exact hinner.rpow_const (Or.inl hbase_pos.ne')
  rw [logDerivRatio_of_ne_zero _ hκ0, hpow.deriv, logAdjustedH_apply]
  have hpow_ne : (1 + c₁ * Real.log (1 / κ)) ^ c₂ ≠ 0 :=
    (Real.rpow_pos_of_pos hbase_pos _).ne'
  have hsplit : (1 + c₁ * Real.log (1 / κ)) ^ (c₂ - 1) =
      (1 + c₁ * Real.log (1 / κ)) ^ c₂ * (1 + c₁ * Real.log (1 / κ))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
  rw [hsplit]
  field_simp [hκ0, hbase_pos.ne', hpow_ne]

/-- Boundary value `H(1) = -c_1 c_2` for the log-adjusted modifier. -/
theorem logDerivRatio_logAdjustedH_one {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) :
    logDerivRatio (logAdjustedH c₁ c₂) 1 = -c₁ * c₂ := by
  rw [logDerivRatio_logAdjustedH hc₁ c₂ ⟨zero_lt_one, le_rfl⟩]
  simp [mul_comm]

/-- For `c_1 > 0` and `c_2 \ge 0`, `H(\kappa)` is monotone non-increasing on `[0, 1]`. -/
theorem antitoneOn_logDerivRatio_logAdjustedH {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    AntitoneOn (logDerivRatio (logAdjustedH c₁ c₂)) (Set.Icc (0 : ℝ) 1) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hle
  rcases eq_or_lt_of_le hκ₁.1 with rfl | hκ₁_pos
  · rw [logDerivRatio_zero]
    rcases eq_or_lt_of_le hκ₂.1 with rfl | hκ₂_pos
    · rw [logDerivRatio_zero]
    · rw [logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₂_pos, hκ₂.2⟩]
      have hden2 : 0 < 1 + c₁ * Real.log (1 / κ₂) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₂_pos).mpr hκ₂.2)))
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden2.le
  · have hκ₂_pos : 0 < κ₂ := lt_of_lt_of_le hκ₁_pos hle
    rw [logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₁_pos, hκ₁.2⟩,
      logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₂_pos, hκ₂.2⟩]
    have hden1 : 0 < 1 + c₁ * Real.log (1 / κ₁) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₁_pos).mpr hκ₁.2)))
    have hden2 : 0 < 1 + c₁ * Real.log (1 / κ₂) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₂_pos).mpr hκ₂.2)))
    have hlog_le : Real.log (1 / κ₂) ≤ Real.log (1 / κ₁) :=
      Real.log_le_log (one_div_pos.mpr hκ₂_pos) (one_div_le_one_div_of_le hκ₁_pos hle)
    have hden_le : 1 + c₁ * Real.log (1 / κ₂) ≤ 1 + c₁ * Real.log (1 / κ₁) := by nlinarith
    rw [div_le_div_iff₀ hden2 hden1]
    have hmul := mul_le_mul_of_nonneg_left hden_le (mul_nonneg hc₂ hc₁.le)
    linarith

/-- For `c_1 > 0` and `c_2 \le 0`, `H(\kappa)` is monotone non-decreasing on `[0, 1]`. -/
theorem monotoneOn_logDerivRatio_logAdjustedH {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ ≤ 0) :
    MonotoneOn (logDerivRatio (logAdjustedH c₁ c₂)) (Set.Icc (0 : ℝ) 1) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hle
  rcases eq_or_lt_of_le hκ₁.1 with rfl | hκ₁_pos
  · rw [logDerivRatio_zero]
    rcases eq_or_lt_of_le hκ₂.1 with rfl | hκ₂_pos
    · rw [logDerivRatio_zero]
    · rw [logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₂_pos, hκ₂.2⟩]
      have hden2 : 0 < 1 + c₁ * Real.log (1 / κ₂) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₂_pos).mpr hκ₂.2)))
      exact div_nonneg (by nlinarith) hden2.le
  · have hκ₂_pos : 0 < κ₂ := lt_of_lt_of_le hκ₁_pos hle
    rw [logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₁_pos, hκ₁.2⟩,
      logDerivRatio_logAdjustedH hc₁ c₂ ⟨hκ₂_pos, hκ₂.2⟩]
    have hden1 : 0 < 1 + c₁ * Real.log (1 / κ₁) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₁_pos).mpr hκ₁.2)))
    have hden2 : 0 < 1 + c₁ * Real.log (1 / κ₂) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ₂_pos).mpr hκ₂.2)))
    have hlog_le : Real.log (1 / κ₂) ≤ Real.log (1 / κ₁) :=
      Real.log_le_log (one_div_pos.mpr hκ₂_pos) (one_div_le_one_div_of_le hκ₁_pos hle)
    have hden_le : 1 + c₁ * Real.log (1 / κ₂) ≤ 1 + c₁ * Real.log (1 / κ₁) := by nlinarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul := mul_le_mul_of_nonneg_left hden_le (mul_nonneg (neg_nonneg.mpr hc₂) hc₁.le)
    linarith

/-! ### Propriety and impropriety at the boundary `a = 0` (`\eqref{minimax.proper.boundary.1}`) -/

private theorem hasDerivAt_inv_logAdjusted {c₁ : ℝ} (hc₁ : 0 < c₁) {κ : ℝ} (hκ : κ ≠ 0)
    (hbase : 1 + c₁ * Real.log (1 / κ) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / (c₁ * (1 + c₁ * Real.log (1 / x))))
      (κ⁻¹ * logAdjustedH c₁ (-2) κ) κ := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(κ ^ 2)⁻¹) κ := by
    simpa [one_div] using hasDerivAt_inv hκ
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(κ ^ 2)⁻¹ / (1 / κ)) κ :=
    hdiv.log (div_ne_zero one_ne_zero hκ)
  have hden : HasDerivAt (fun x : ℝ ↦ c₁ * (1 + c₁ * Real.log (1 / x)))
      (c₁ * (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ)))) κ :=
    ((hlog.const_mul c₁).const_add 1).const_mul c₁
  have hinv := hden.inv (mul_ne_zero hc₁.ne' hbase)
  convert hinv using 1
  · ext x; simp [one_div]
  · rw [logAdjustedH_apply, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    have h1k : 1 / κ = κ⁻¹ := one_div κ
    rw [h1k]
    have hbase' : 1 + c₁ * Real.log κ⁻¹ ≠ 0 := by rwa [h1k] at hbase
    rw [pow_two (1 + c₁ * Real.log κ⁻¹)]
    field_simp [hκ, hc₁.ne', hbase']

/-- On the boundary `a = 0`, `\kappa^{-1} (1 + c_1 \log(1/\kappa))^{-2}` is integrable on `(0, 1)`
for every `c_1 > 0`. -/
theorem integrableOn_inv_mul_logAdjustedH_neg_two {c₁ : ℝ} (hc₁ : 0 < c₁) :
    MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-2) κ) (Set.Ioo (0 : ℝ) 1) := by
  let F : ℝ → ℝ := fun x ↦ 1 / (c₁ * (1 + c₁ * Real.log (1 / x)))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x⁻¹ * logAdjustedH c₁ (-2) x) x := by
    intro x hx
    have hbase : 0 < 1 + c₁ * Real.log (1 / x) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)))
    exact hasDerivAt_inv_logAdjusted hc₁ hx.1.ne' hbase.ne'
  have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x⁻¹ * logAdjustedH c₁ (-2) x := by
    intro x hx
    exact mul_nonneg (inv_nonneg.mpr hx.1.le) (logAdjustedH_pos hc₁ (-2) hx.1 hx.2.le).le
  have htend0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hden_top : Filter.Tendsto (fun x : ℝ ↦ c₁ * (1 + c₁ * Real.log (1 / x)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc₁ |>
        Filter.tendsto_atTop_add_const_left _ (1 : ℝ)).const_mul_atTop hc₁
    simpa [F, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top
  have htend1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / c₁)) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : ContinuousAt (fun x : ℝ ↦ 1 / x) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      have h2 : ContinuousAt (fun x : ℝ ↦ c₁ * (1 + c₁ * Real.log (1 / x))) 1 :=
        continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.mul (h1.log (by norm_num))))
      exact continuousAt_const.div h2 (by simp [hc₁.ne'])
    have hval : F 1 = 1 / c₁ := by simp [F]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  set F' : ℝ → ℝ := Function.update (Function.update F 0 0) 1 (1 / c₁)
  have hderiv' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F' (x⁻¹ * logAdjustedH c₁ (-2) x) x := by
    intro x hx
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [F', Function.update_of_ne hy.2.ne, Function.update_of_ne hy.1.ne']
  have hcont' : ContinuousOn F' (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
    refine ⟨⟨fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt, ?_⟩, ?_⟩
    · exact fun _ ↦ htend0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · rintro -
      refine (htend1.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      simp [Function.update_of_ne hz.1.ne']
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont' hderiv' hnonneg

/-- Exact value `\int_0^1 \kappa^{-1} (1 + c_1 \log(1/\kappa))^{-2}\,d\kappa = 1/c_1` for
`c_1 > 0` (correcting the lower integration limit `t = 0` in `arxiv_half_cauchy.tex` line 850).
-/
theorem integral_inv_mul_logAdjustedH_neg_two {c₁ : ℝ} (hc₁ : 0 < c₁) :
    (∫ κ in (0 : ℝ)..1, κ⁻¹ * logAdjustedH c₁ (-2) κ) = 1 / c₁ := by
  let F : ℝ → ℝ := fun x ↦ 1 / (c₁ * (1 + c₁ * Real.log (1 / x)))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x⁻¹ * logAdjustedH c₁ (-2) x) x := by
    intro x hx
    have hbase : 0 < 1 + c₁ * Real.log (1 / x) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)))
    exact hasDerivAt_inv_logAdjusted hc₁ hx.1.ne' hbase.ne'
  have htend0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hden_top : Filter.Tendsto (fun x : ℝ ↦ c₁ * (1 + c₁ * Real.log (1 / x)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc₁ |>
        Filter.tendsto_atTop_add_const_left _ (1 : ℝ)).const_mul_atTop hc₁
    simpa [F, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top
  have htend1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / c₁)) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : ContinuousAt (fun x : ℝ ↦ 1 / x) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      have h2 : ContinuousAt (fun x : ℝ ↦ c₁ * (1 + c₁ * Real.log (1 / x))) 1 :=
        continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.mul (h1.log (by norm_num))))
      exact continuousAt_const.div h2 (by simp [hc₁.ne'])
    have hval : F 1 = 1 / c₁ := by simp [F]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹ * logAdjustedH c₁ (-2) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_inv_mul_logAdjustedH_neg_two hc₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv hint htend0 htend1]
  ring

/-- Erratum witness for `arxiv_half_cauchy.tex` line 850: for every `c_1 > 0`, the boundary
integral `\int_0^1 \kappa^{-1} (1 + c_1 \log(1/\kappa))^{-2}\,d\kappa = 1/c_1` differs from the
printed value `1/(c_1(1 + c_1))`. -/
theorem erratum_integral_inv_mul_logAdjustedH_neg_two_ne {c₁ : ℝ} (hc₁ : 0 < c₁) :
    (∫ κ in (0 : ℝ)..1, κ⁻¹ * logAdjustedH c₁ (-2) κ) ≠ 1 / (c₁ * (1 + c₁)) := by
  rw [integral_inv_mul_logAdjustedH_neg_two hc₁]
  intro heq
  have h1 : c₁ ≠ 0 := hc₁.ne'
  have h2 : c₁ * (1 + c₁) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2] at heq
  nlinarith

/-- On the boundary `a = 0`, `\kappa^{-1} (1 + c_1 \log(1/\kappa))^{-1}` (`c_2 = -1`) is NOT
integrable on `(0, 1)` for any `c_1 > 0`. -/
theorem not_integrableOn_inv_mul_logAdjustedH_neg_one {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ¬ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-1) κ) (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  let f : ℝ → ℝ := fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-1) κ
  let G : ℝ → ℝ := fun κ ↦ -(Real.log (1 + c₁ * Real.log (1 / κ)) / c₁)
  have hderiv : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc ε 1, HasDerivAt G (f x) x := by
    intro ε hε x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hε.1 hx.1
    have hbase : 0 < 1 + c₁ * Real.log (1 / x) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hx_pos).mpr hx.2)))
    have hdiv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx_pos.ne'
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 / t)) (-(x ^ 2)⁻¹ / (1 / x)) x :=
      hdiv.log (div_ne_zero one_ne_zero hx_pos.ne')
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + c₁ * Real.log (1 / t))
        (c₁ * (-(x ^ 2)⁻¹ / (1 / x))) x :=
      (hlog1.const_mul c₁).const_add 1
    have hlog2 := (hinner.log hbase.ne').div_const c₁ |>.neg
    convert hlog2 using 1
    dsimp [f]
    rw [Real.rpow_neg_one]
    field_simp [hx_pos.ne', hc₁.ne', hbase.ne']
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (1 + c₁ * Real.log (1 / ε)) / c₁ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
    intro ε hε
    have hint_icc : IntervalIntegrable f volume ε 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le]
      exact (hint.mono_set (Set.Ioo_subset_Ioo hε.1.le le_rfl)).congr_set_ae
        (Ioo_ae_eq_Ioc (a := ε) (b := 1)).symm
    have hftc : (∫ x in ε..1, f x) = G 1 - G ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hderiv ε hε x (Set.uIcc_of_le hε.2.le ▸ hx)) hint_icc
    have hG_diff : G 1 - G ε = Real.log (1 + c₁ * Real.log (1 / ε)) / c₁ := by
      simp [G]
    have hmono : (∫ x in ε..1, f x) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
      rw [intervalIntegral.integral_of_le hε.2.le,
        MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc (a := ε) (b := 1)).symm]
      have hint' : MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) := hint
      refine MeasureTheory.setIntegral_mono_set hint' ?_
        (Eventually.of_forall fun x hx ↦ ⟨lt_trans hε.1 hx.1, hx.2⟩)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (inv_nonneg.mpr hx.1.le) (logAdjustedH_pos hc₁ (-1) hx.1 hx.2.le).le
    linarith
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ 1 / ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have htop : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 + c₁ * Real.log (1 / ε)) / c₁)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_left _ (1 : ℝ)
        ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc₁))).atTop_div_const hc₁
  obtain ⟨ε, hgt, hε_ioo⟩ :=
    ((Filter.tendsto_atTop.mp htop ((∫ x in Set.Ioo (0 : ℝ) 1, f x) + 1)).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  linarith [hbound ε hε_ioo]

/-! ### Section 4.3: Hypergeometric inverted-beta prior
`h(\kappa) = (1 + c_3\kappa)^{c_4}\exp(d\kappa)` -/

/-- Exact formula `H(\kappa) = d\kappa + c_4 \frac{c_3\kappa}{1 + c_3\kappa}` for `\kappa \ge 0`
under the hypergeometric inverted-beta modifier `h(\kappa) = (1 + c_3\kappa)^{c_4}\exp(d\kappa)`
(`c_3 > 0`). -/
theorem logDerivRatio_hypergeometricH {c₃ : ℝ} (hc₃ : 0 < c₃) (c₄ d : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    logDerivRatio (hypergeometricH c₃ c₄ d) κ =
      d * κ + c₄ * (c₃ * κ / (1 + c₃ * κ)) := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · simp
  · have hbase_pos : 0 < 1 + c₃ * κ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃.le hκ)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + c₃ * x) c₃ κ := by
      simpa using ((hasDerivAt_id κ).const_mul c₃).const_add 1
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 + c₃ * x) ^ c₄)
        (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1)) κ :=
      hlin.rpow_const (Or.inl hbase_pos.ne')
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (d * x)) (Real.exp (d * κ) * d) κ := by
      simpa using ((hasDerivAt_id κ).const_mul d).exp
    have hprod : HasDerivAt (hypergeometricH c₃ c₄ d)
        (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1) * Real.exp (d * κ) +
          (1 + c₃ * κ) ^ c₄ * (Real.exp (d * κ) * d)) κ := by
      rw [hypergeometricH_def]
      exact hpow.mul hexp
    rw [logDerivRatio_of_ne_zero _ hκ_pos.ne', hprod.deriv, hypergeometricH_apply]
    have hpow_ne : (1 + c₃ * κ) ^ c₄ ≠ 0 := (Real.rpow_pos_of_pos hbase_pos _).ne'
    have hexp_ne : Real.exp (d * κ) ≠ 0 := (Real.exp_pos _).ne'
    have hsplit : (1 + c₃ * κ) ^ (c₄ - 1) =
        (1 + c₃ * κ) ^ c₄ * (1 + c₃ * κ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
    rw [hsplit]
    have hpow_ne' : (1 + κ * c₃) ^ c₄ ≠ 0 := by simpa [mul_comm] using hpow_ne
    field_simp [hbase_pos.ne', hpow_ne, hpow_ne', hexp_ne]
    ring

/-- Derivative `H'(\kappa) = d + c_4 c_3 / (1 + c_3\kappa)^2` for `\kappa \ge 0` under the
hypergeometric inverted-beta modifier (`c_3 > 0`). -/
theorem hasDerivAt_logDerivRatio_hypergeometricH {c₃ : ℝ} (hc₃ : 0 < c₃) (c₄ d : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    HasDerivAt (logDerivRatio (hypergeometricH c₃ c₄ d))
      (d + c₄ * c₃ / (1 + c₃ * κ) ^ 2) κ := by
  let g : ℝ → ℝ := fun x ↦ d * x + c₄ * (c₃ * x / (1 + c₃ * x))
  have hbase_pos : 0 < 1 + c₃ * κ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃.le hκ)
  have hlin1 : HasDerivAt (fun x : ℝ ↦ c₃ * x) c₃ κ := by
    simpa using (hasDerivAt_id κ).const_mul c₃
  have hlin2 : HasDerivAt (fun x : ℝ ↦ 1 + c₃ * x) c₃ κ := hlin1.const_add 1
  have hquot : HasDerivAt (fun x : ℝ ↦ c₃ * x / (1 + c₃ * x))
      ((c₃ * (1 + c₃ * κ) - c₃ * κ * c₃) / (1 + c₃ * κ) ^ 2) κ :=
    hlin1.div hlin2 hbase_pos.ne'
  have hg : HasDerivAt g (d + c₄ * ((c₃ * (1 + c₃ * κ) - c₃ * κ * c₃) / (1 + c₃ * κ) ^ 2)) κ := by
    convert ((hasDerivAt_id κ).const_mul d).add (hquot.const_mul c₄) using 1
    · ext y
      simp [g]
    · ring
  have hneg_lt : -(1 / (2 * c₃)) < κ := by
    have : 0 < 1 / (2 * c₃) := by positivity
    linarith
  have heq : logDerivRatio (hypergeometricH c₃ c₄ d) =ᶠ[𝓝 κ] g := by
    filter_upwards [Ioi_mem_nhds hneg_lt] with x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · exact logDerivRatio_hypergeometricH hc₃ c₄ d hx0
    · have hx_ne : x ≠ 0 := hx0.ne
      have hxb_pos : 0 < 1 + c₃ * x := by
        have : -(1 / 2 : ℝ) < c₃ * x := by
          have hmul := mul_lt_mul_of_pos_left hx hc₃
          have hsimp : c₃ * -(1 / (2 * c₃)) = -(1 / 2 : ℝ) := by field_simp [hc₃.ne']
          linarith
        linarith
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + c₃ * t) c₃ x := by
        simpa using ((hasDerivAt_id x).const_mul c₃).const_add 1
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + c₃ * t) ^ c₄)
          (c₃ * c₄ * (1 + c₃ * x) ^ (c₄ - 1)) x :=
        hlin.rpow_const (Or.inl hxb_pos.ne')
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (d * t)) (Real.exp (d * x) * d) x := by
        simpa using ((hasDerivAt_id x).const_mul d).exp
      have hprod : HasDerivAt (hypergeometricH c₃ c₄ d)
          (c₃ * c₄ * (1 + c₃ * x) ^ (c₄ - 1) * Real.exp (d * x) +
            (1 + c₃ * x) ^ c₄ * (Real.exp (d * x) * d)) x := by
        rw [hypergeometricH_def]
        exact hpow.mul hexp
      rw [logDerivRatio_of_ne_zero _ hx_ne, hprod.deriv, hypergeometricH_apply]
      have hpow_ne : (1 + c₃ * x) ^ c₄ ≠ 0 := (Real.rpow_pos_of_pos hxb_pos _).ne'
      have hexp_ne : Real.exp (d * x) ≠ 0 := (Real.exp_pos _).ne'
      have hsplit : (1 + c₃ * x) ^ (c₄ - 1) =
          (1 + c₃ * x) ^ c₄ * (1 + c₃ * x)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hxb_pos, Real.rpow_neg_one]
      rw [hsplit]
      have hpow_ne' : (1 + x * c₃) ^ c₄ ≠ 0 := by simpa [mul_comm] using hpow_ne
      field_simp [hxb_pos.ne', hpow_ne, hpow_ne', hexp_ne]
      dsimp [g]
      ring
  refine (hg.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hbase_pos.ne']
  ring

/-- Boundary value `H(1) = d + c_3 c_4 / (1 + c_3)` for the hypergeometric inverted-beta modifier.
-/
theorem logDerivRatio_hypergeometricH_one {c₃ : ℝ} (hc₃ : 0 < c₃) (c₄ d : ℝ) :
    logDerivRatio (hypergeometricH c₃ c₄ d) 1 = d + c₃ * c₄ / (1 + c₃) := by
  rw [logDerivRatio_hypergeometricH hc₃ c₄ d zero_le_one]
  ring

/-- Lemma 4.1, Part 1: sufficient conditions on `(c_3, c_4, d)` for
`H(\kappa)` to be monotone non-increasing on `[0, 1]`. -/
theorem antitoneOn_logDerivRatio_hypergeometricH {c₃ c₄ d : ℝ} (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ c₄ ≤ -(c₃ + 1) ^ 2 * d / c₃) ∨ (d < 0 ∧ c₄ ≤ -d / c₃)) :
    AntitoneOn (logDerivRatio (hypergeometricH c₃ c₄ d)) (Set.Icc (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun κ hκ ↦
      (hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d hκ.1).continuousAt.continuousWithinAt)
    (fun κ hκ ↦ by
      rw [interior_Icc] at hκ
      exact (hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d
        hκ.1.le).differentiableAt.differentiableWithinAt)
    fun κ hκ ↦ ?_
  rw [interior_Icc] at hκ
  rw [(hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d hκ.1.le).deriv]
  have h1 : 0 ≤ c₃ * κ := mul_nonneg hc₃.le hκ.1.le
  have h2 : c₃ * κ ≤ c₃ := mul_le_of_le_one_right hc₃.le hκ.2.le
  have hden_pos : 0 < (1 + c₃ * κ) ^ 2 := by nlinarith
  have hsq_ge : 1 ≤ (1 + c₃ * κ) ^ 2 := by nlinarith
  have hsq_le : (1 + c₃ * κ) ^ 2 ≤ (c₃ + 1) ^ 2 := by nlinarith
  rw [add_div' _ _ _ hden_pos.ne']
  refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
  rcases hcond with ⟨hd, hc₄⟩ | ⟨hd, hc₄⟩
  · have hc₄' : c₄ * c₃ ≤ -(c₃ + 1) ^ 2 * d := (le_div_iff₀ hc₃).mp hc₄
    have hd_le : d * (1 + c₃ * κ) ^ 2 ≤ d * (c₃ + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hd
    linarith
  · have hc₄' : c₄ * c₃ ≤ -d := (le_div_iff₀ hc₃).mp hc₄
    have hd_le : d * (1 + c₃ * κ) ^ 2 ≤ d * 1 := mul_le_mul_of_nonpos_left hsq_ge hd.le
    linarith

/-- Lemma 4.1, Part 2: sufficient conditions on `(c_3, c_4, d)` for
`H(\kappa)` to be monotone non-decreasing on `[0, 1]`. -/
theorem monotoneOn_logDerivRatio_hypergeometricH {c₃ c₄ d : ℝ} (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ -d / c₃ ≤ c₄) ∨ (d < 0 ∧ -(c₃ + 1) ^ 2 * d / c₃ < c₄)) :
    MonotoneOn (logDerivRatio (hypergeometricH c₃ c₄ d)) (Set.Icc (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun κ hκ ↦
      (hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d hκ.1).continuousAt.continuousWithinAt)
    (fun κ hκ ↦ by
      rw [interior_Icc] at hκ
      exact (hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d
        hκ.1.le).differentiableAt.differentiableWithinAt)
    fun κ hκ ↦ ?_
  rw [interior_Icc] at hκ
  rw [(hasDerivAt_logDerivRatio_hypergeometricH hc₃ c₄ d hκ.1.le).deriv]
  have h1 : 0 ≤ c₃ * κ := mul_nonneg hc₃.le hκ.1.le
  have h2 : c₃ * κ ≤ c₃ := mul_le_of_le_one_right hc₃.le hκ.2.le
  have hden_pos : 0 < (1 + c₃ * κ) ^ 2 := by nlinarith
  have hsq_ge : 1 ≤ (1 + c₃ * κ) ^ 2 := by nlinarith
  have hsq_le : (1 + c₃ * κ) ^ 2 ≤ (c₃ + 1) ^ 2 := by nlinarith
  rw [add_div' _ _ _ hden_pos.ne']
  refine div_nonneg ?_ hden_pos.le
  rcases hcond with ⟨hd, hc₄⟩ | ⟨hd, hc₄⟩
  · have hc₄' : -d ≤ c₄ * c₃ := (div_le_iff₀ hc₃).mp hc₄
    have hd_ge : d * 1 ≤ d * (1 + c₃ * κ) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge hd
    linarith
  · have hc₄' : -(c₃ + 1) ^ 2 * d < c₄ * c₃ := (div_lt_iff₀ hc₃).mp hc₄
    have hd_ge : d * (c₃ + 1) ^ 2 ≤ d * (1 + c₃ * κ) ^ 2 := mul_le_mul_of_nonpos_left hsq_le hd.le
    linarith

/-- Genuine-carrier counterexample to the printed sign error in Corollary 4.2 Part 1
(`\ref{2.cor.minimax.example.1}`, `arxiv_half_cauchy.tex` line 987): at
`p = 6, a = -5/2, c_3 = 1, c_4 = 0, d = -3`, all standing hypotheses (`-p/2 \le a < p/2 - 2`,
`a < 1`, `c_3 > 0`, `d < 0`, `c_4 \le -d/c_3`) and the printed inequality
`d + c_3 c_4 / (1 + c_3) \ge -(p/2 - a - 2)` hold, yet `H(1) = -3 < -5/2 = -(p/2 + a + 2)` and
the Corollary 3.1 Part 1 lower bound fails at `b = (p + 2a + 2)/(3p/2 + a) = 6/13`. -/
theorem erratum_cor_minimax_hypergeometric_counterexample :
    let p : ℕ := 6
    let a : ℝ := -(5 / 2 : ℝ)
    let c₃ : ℝ := 1
    let c₄ : ℝ := 0
    let d : ℝ := -3
    let b : ℝ := ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a)
    (-(p : ℝ) / 2 ≤ a ∧ a < (p : ℝ) / 2 - 2 ∧ a < 1) ∧
    (0 < c₃ ∧ d < 0 ∧ c₄ ≤ -d / c₃) ∧
    (d + c₃ * c₄ / (1 + c₃) ≥ -((p : ℝ) / 2 - a - 2)) ∧
    logDerivRatio (hypergeometricH c₃ c₄ d) 1 < -((p : ℝ) / 2 + a + 2) ∧
    (b = 6 / 13 ∧ 0 < b ∧ b < 1) ∧
    (3 * (p : ℝ) / 2 + a - ((p : ℝ) + 2 * a + 2) / b +
        ((p : ℝ) / 2 + a + 2 + logDerivRatio (hypergeometricH c₃ c₄ d) 1) < 0) := by
  dsimp only
  rw [logDerivRatio_hypergeometricH_one (by norm_num : (0 : ℝ) < 1) 0 (-3)]
  norm_num

/-! ### Section 5.1: Posterior conditionals, independent MH detailed balance,
and Rao--Blackwellization -/

/-- Exact conditional factorization: for `\kappa \in (0, 1)` and
`y, \beta \in \mathbb{R}^p`, the joint unnormalized posterior density of `(\beta, \kappa)` given
`y` factors as the `N_p((1 - \kappa) y, (1 - \kappa) I_p)` Gaussian density in `\beta` times a
`\beta`-independent weight in `(\kappa, y)`. -/
theorem posteriorBetaCond_prop_gaussian {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (y β : EuclideanSpace ℝ (Fin p)) :
    Real.exp (-‖y - β‖ ^ 2 / 2) *
        ((κ / (1 - κ)) ^ ((p : ℝ) / 2) *
          Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) *
          priorKappa a b h κ) =
      TauCeti.Probability.multivariateGaussianPDFReal
          ((1 - κ) • y) ((1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)) β *
        ((2 * Real.pi) ^ ((p : ℝ) / 2) *
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2) *
          priorKappa a b h κ) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have h1κ_ne : 1 - κ ≠ 0 := h1κ.ne'
  have hquad : ‖y - β‖ ^ 2 + (κ / (1 - κ)) * ‖β‖ ^ 2 =
      (1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2 + κ * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_comm β y,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [h1κ_ne]
    ring
  have hexp : Real.exp (-‖y - β‖ ^ 2 / 2) * Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) =
      Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2) *
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  let S : Matrix (Fin p) (Fin p) ℝ := (1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hS_det : S.det = (1 - κ) ^ p := by simp [S]
  have hS_inv : S⁻¹ = (1 - κ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← smul_assoc, smul_eq_mul,
      mul_inv_cancel₀ h1κ_ne, one_smul]
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal ((1 - κ) • y) S β =
      (2 * Real.pi) ^ (-(p : ℝ) / 2) *
        ((1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (1 - κ) ^ (-(p : ℝ) / 2) := by
      rw [hS_det, ← Real.rpow_natCast (1 - κ) p, ← Real.rpow_mul h1κ.le]
      congr 1
      ring
    have hinner : inner ℝ (β - (1 - κ) • y) (S⁻¹.toEuclideanLin (β - (1 - κ) • y)) =
        (1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2 := by
      rw [hS_inv, map_smul, LinearMap.smul_apply, real_inner_smul_right, one_div]
      congr 1
      have hone : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (β - (1 - κ) • y) =
          β - (1 - κ) • y := by
        ext i
        simp [Matrix.toEuclideanLin]
      rw [hone, real_inner_self_eq_norm_sq]
    change (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-inner ℝ (β - (1 - κ) • y) (S⁻¹.toEuclideanLin (β - (1 - κ) • y)) / 2) =
      (2 * Real.pi) ^ (-(p : ℝ) / 2) *
        ((1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2))
    rw [hdet_rpow, hinner]
    ring
  have hrpow_eq : (1 - κ) ^ (-((p : ℝ) / 2)) = (1 - κ) ^ (-(p : ℝ) / 2) := by rw [neg_div]
  rw [hpdf, Real.div_rpow hκ0.le h1κ.le, div_eq_mul_inv (κ ^ _), ← Real.rpow_neg h1κ.le, hrpow_eq]
  have hpi_cancel : (2 * Real.pi) ^ (-(p : ℝ) / 2) * (2 * Real.pi) ^ ((p : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  calc
    Real.exp (-‖y - β‖ ^ 2 / 2) *
        (κ ^ ((p : ℝ) / 2) * (1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) * priorKappa a b h κ)
      = (Real.exp (-‖y - β‖ ^ 2 / 2) * Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2))) *
          κ ^ ((p : ℝ) / 2) * (1 - κ) ^ (-(p : ℝ) / 2) * priorKappa a b h κ := by
          ring
    _ = (Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2) *
          Real.exp (-κ * (‖y‖ ^ 2 / 2))) *
          κ ^ ((p : ℝ) / 2) * (1 - κ) ^ (-(p : ℝ) / 2) * priorKappa a b h κ := by
          rw [hexp]
    _ = ((2 * Real.pi) ^ (-(p : ℝ) / 2) * (2 * Real.pi) ^ ((p : ℝ) / 2)) *
          ((1 - κ) ^ (-(p : ℝ) / 2) *
            Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2) *
            (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2) * priorKappa a b h κ)) := by
          rw [hpi_cancel, one_mul]
          ring
    _ = (2 * Real.pi) ^ (-(p : ℝ) / 2) *
          ((1 - κ) ^ (-(p : ℝ) / 2) *
            Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) *
          ((2 * Real.pi) ^ ((p : ℝ) / 2) *
            Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2) * priorKappa a b h κ) := by
          ring

/-- Unnormalized marginal posterior density
`\tilde{\pi}(\kappa) = \kappa^{a + p/2 - 1}(1 - \kappa)^{b - 1}\exp(-\|y\|^2 \kappa / 2)h(\kappa)`
on `\kappa \in (0, 1)`. -/
@[expose] noncomputable def posteriorKappaUnnorm (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (κ : ℝ) : ℝ :=
  κ ^ (a + (p : ℝ) / 2 - 1) * (1 - κ) ^ (b - 1) *
    Real.exp (-(‖y‖ ^ 2 / 2) * κ) * h κ

theorem posteriorKappaUnnorm_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    posteriorKappaUnnorm p a b h y = fun κ ↦
      κ ^ (a + (p : ℝ) / 2 - 1) * (1 - κ) ^ (b - 1) *
        Real.exp (-(‖y‖ ^ 2 / 2) * κ) * h κ :=
  rfl

@[simp]
theorem posteriorKappaUnnorm_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (κ : ℝ) :
    posteriorKappaUnnorm p a b h y κ =
      κ ^ (a + (p : ℝ) / 2 - 1) * (1 - κ) ^ (b - 1) *
        Real.exp (-(‖y‖ ^ 2 / 2) * κ) * h κ :=
  rfl

/-- Unnormalized `\mathrm{Beta}(\tilde{a}, \tilde{b})` proposal density
`\tilde{q}(\kappa) = \kappa^{\tilde{a}-1} (1 - \kappa)^{\tilde{b}-1}` on `(0, 1)`. -/
@[expose] noncomputable def betaProposalUnnorm (aTilde bTilde κ : ℝ) : ℝ :=
  κ ^ (aTilde - 1) * (1 - κ) ^ (bTilde - 1)

theorem betaProposalUnnorm_def (aTilde bTilde : ℝ) :
    betaProposalUnnorm aTilde bTilde = fun κ ↦ κ ^ (aTilde - 1) * (1 - κ) ^ (bTilde - 1) :=
  rfl

@[simp]
theorem betaProposalUnnorm_apply (aTilde bTilde κ : ℝ) :
    betaProposalUnnorm aTilde bTilde κ = κ ^ (aTilde - 1) * (1 - κ) ^ (bTilde - 1) :=
  rfl

/-- Independent Metropolis--Hastings acceptance probability for moving
from `\kappa` to `\kappa'` under target `\tilde{\pi}` and `\mathrm{Beta}(\tilde{a}, \tilde{b})`
proposal `\tilde{q}`. -/
@[expose] noncomputable def mhAccept (p : ℕ) (a b aTilde bTilde : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (κ κ' : ℝ) : ℝ :=
  min ((κ' / κ) ^ (a - aTilde + (p : ℝ) / 2) *
    ((1 - κ') / (1 - κ)) ^ (b - bTilde) *
    Real.exp (-(‖y‖ ^ 2 / 2) * (κ' - κ)) * (h κ' / h κ)) 1

theorem mhAccept_def (p : ℕ) (a b aTilde bTilde : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    mhAccept p a b aTilde bTilde h y = fun κ κ' ↦
      min ((κ' / κ) ^ (a - aTilde + (p : ℝ) / 2) *
        ((1 - κ') / (1 - κ)) ^ (b - bTilde) *
        Real.exp (-(‖y‖ ^ 2 / 2) * (κ' - κ)) * (h κ' / h κ)) 1 :=
  rfl

@[simp]
theorem mhAccept_apply (p : ℕ) (a b aTilde bTilde : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (κ κ' : ℝ) :
    mhAccept p a b aTilde bTilde h y κ κ' =
      min ((κ' / κ) ^ (a - aTilde + (p : ℝ) / 2) *
        ((1 - κ') / (1 - κ)) ^ (b - bTilde) *
        Real.exp (-(‖y‖ ^ 2 / 2) * (κ' - κ)) * (h κ' / h κ)) 1 :=
  rfl

/-- Exact detailed balance of the independent Metropolis--Hastings step:
for all `\kappa, \kappa' \in (0, 1)` with `h(\kappa) > 0` and `h(\kappa') > 0`,
`\tilde{\pi}(\kappa) \tilde{q}(\kappa') \alpha(\kappa, \kappa') =`
`\tilde{\pi}(\kappa') \tilde{q}(\kappa) \alpha(\kappa', \kappa)`. -/
theorem independentMHAcceptance_detailedBalance (p : ℕ) (a b aTilde bTilde : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) {κ κ' : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hκ' : κ' ∈ Set.Ioo (0 : ℝ) 1)
    (hhκ : 0 < h κ) (hhκ' : 0 < h κ') :
    posteriorKappaUnnorm p a b h y κ * betaProposalUnnorm aTilde bTilde κ' *
        mhAccept p a b aTilde bTilde h y κ κ' =
      posteriorKappaUnnorm p a b h y κ' * betaProposalUnnorm aTilde bTilde κ *
        mhAccept p a b aTilde bTilde h y κ' κ := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
  have h1κ' : 0 < 1 - κ' := sub_pos.mpr hκ'.2
  let A : ℝ := posteriorKappaUnnorm p a b h y κ * betaProposalUnnorm aTilde bTilde κ'
  let B : ℝ := posteriorKappaUnnorm p a b h y κ' * betaProposalUnnorm aTilde bTilde κ
  have hA_pos : 0 < A := by
    dsimp [A, posteriorKappaUnnorm, betaProposalUnnorm]
    exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hκ.1 _)
      (Real.rpow_pos_of_pos h1κ _)) (Real.exp_pos _)) hhκ)
      (mul_pos (Real.rpow_pos_of_pos hκ'.1 _) (Real.rpow_pos_of_pos h1κ' _))
  have hB_pos : 0 < B := by
    dsimp [B, posteriorKappaUnnorm, betaProposalUnnorm]
    exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hκ'.1 _)
      (Real.rpow_pos_of_pos h1κ' _)) (Real.exp_pos _)) hhκ')
      (mul_pos (Real.rpow_pos_of_pos hκ.1 _) (Real.rpow_pos_of_pos h1κ _))
  have hratio : ∀ (u v : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
      (hhu : 0 < h u) (hhv : 0 < h v),
      (posteriorKappaUnnorm p a b h y u * betaProposalUnnorm aTilde bTilde v) *
        ((v / u) ^ (a - aTilde + (p : ℝ) / 2) *
          ((1 - v) / (1 - u)) ^ (b - bTilde) *
          Real.exp (-(‖y‖ ^ 2 / 2) * (v - u)) * (h v / h u)) =
      posteriorKappaUnnorm p a b h y v * betaProposalUnnorm aTilde bTilde u := by
    intro u v hu0 hu1 hv0 hv1 hhu hhv
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1v : 0 < 1 - v := sub_pos.mpr hv1
    dsimp [posteriorKappaUnnorm, betaProposalUnnorm]
    rw [Real.div_rpow hv0.le hu0.le, Real.div_rpow h1v.le h1u.le,
      div_eq_mul_inv (v ^ _), div_eq_mul_inv ((1 - v) ^ _),
      ← Real.rpow_neg hu0.le, ← Real.rpow_neg h1u.le]
    have hu_pow : u ^ (a + (p : ℝ) / 2 - 1) * u ^ (-(a - aTilde + (p : ℝ) / 2)) =
        u ^ (aTilde - 1) := by
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    have hv_pow : v ^ (aTilde - 1) * v ^ (a - aTilde + (p : ℝ) / 2) =
        v ^ (a + (p : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hv0]
      congr 1
      ring
    have h1u_pow : (1 - u) ^ (b - 1) * (1 - u) ^ (-(b - bTilde)) = (1 - u) ^ (bTilde - 1) := by
      rw [← Real.rpow_add h1u]
      congr 1
      ring
    have h1v_pow : (1 - v) ^ (bTilde - 1) * (1 - v) ^ (b - bTilde) = (1 - v) ^ (b - 1) := by
      rw [← Real.rpow_add h1v]
      congr 1
      ring
    have hexp_uv : Real.exp (-(‖y‖ ^ 2 / 2) * u) * Real.exp (-(‖y‖ ^ 2 / 2) * (v - u)) =
        Real.exp (-(‖y‖ ^ 2 / 2) * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hh_uv : h u * (h v / h u) = h v := mul_div_cancel₀ _ hhu.ne'
    calc
      (u ^ (a + (p : ℝ) / 2 - 1) * (1 - u) ^ (b - 1) *
          Real.exp (-(‖y‖ ^ 2 / 2) * u) * h u * (v ^ (aTilde - 1) * (1 - v) ^ (bTilde - 1))) *
        (v ^ (a - aTilde + (p : ℝ) / 2) * u ^ (-(a - aTilde + (p : ℝ) / 2)) *
          ((1 - v) ^ (b - bTilde) * (1 - u) ^ (-(b - bTilde))) *
          Real.exp (-(‖y‖ ^ 2 / 2) * (v - u)) * (h v / h u))
        = (u ^ (a + (p : ℝ) / 2 - 1) * u ^ (-(a - aTilde + (p : ℝ) / 2))) *
          (v ^ (aTilde - 1) * v ^ (a - aTilde + (p : ℝ) / 2)) *
          ((1 - u) ^ (b - 1) * (1 - u) ^ (-(b - bTilde))) *
          ((1 - v) ^ (bTilde - 1) * (1 - v) ^ (b - bTilde)) *
          (Real.exp (-(‖y‖ ^ 2 / 2) * u) * Real.exp (-(‖y‖ ^ 2 / 2) * (v - u))) *
          (h u * (h v / h u)) := by ring
      _ = u ^ (aTilde - 1) * v ^ (a + (p : ℝ) / 2 - 1) *
          (1 - u) ^ (bTilde - 1) * (1 - v) ^ (b - 1) *
          Real.exp (-(‖y‖ ^ 2 / 2) * v) * h v := by
          rw [hu_pow, hv_pow, h1u_pow, h1v_pow, hexp_uv, hh_uv]
      _ = v ^ (a + (p : ℝ) / 2 - 1) * (1 - v) ^ (b - 1) *
          Real.exp (-(‖y‖ ^ 2 / 2) * v) * h v * (u ^ (aTilde - 1) * (1 - u) ^ (bTilde - 1)) := by
          ring
  have hAB : A * ((κ' / κ) ^ (a - aTilde + (p : ℝ) / 2) *
      ((1 - κ') / (1 - κ)) ^ (b - bTilde) *
      Real.exp (-(‖y‖ ^ 2 / 2) * (κ' - κ)) * (h κ' / h κ)) = B :=
    hratio κ κ' hκ.1 hκ.2 hκ'.1 hκ'.2 hhκ hhκ'
  have hBA : B * ((κ / κ') ^ (a - aTilde + (p : ℝ) / 2) *
      ((1 - κ) / (1 - κ')) ^ (b - bTilde) *
      Real.exp (-(‖y‖ ^ 2 / 2) * (κ - κ')) * (h κ / h κ')) = A :=
    hratio κ' κ hκ'.1 hκ'.2 hκ.1 hκ.2 hhκ' hhκ
  change A * mhAccept p a b aTilde bTilde h y κ κ' = B * mhAccept p a b aTilde bTilde h y κ' κ
  rw [mhAccept_apply, mhAccept_apply, mul_min_of_nonneg _ _ hA_pos.le,
    mul_min_of_nonneg _ _ hB_pos.le, hAB, hBA, mul_one, mul_one, min_comm]

/-- Rao--Blackwell conditional expectation: the posterior expectation of
`\beta` given `(\kappa, y)` under `N_p((1 - \kappa) y, (1 - \kappa) I_p)` is `(1 - \kappa) y`.
-/
theorem raoBlackwell_conditional_mean (p : ℕ) (κ : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    (∫ β : EuclideanSpace ℝ (Fin p), β
      ∂(ProbabilityTheory.multivariateGaussian
        ((1 - κ) • y) ((1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)))) =
      (1 - κ) • y :=
  integral_id_multivariateGaussian

private theorem integrableOn_posterior_weight {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    (s : ℝ) (hs : 0 ≤ s) :
    MeasureTheory.IntegrableOn
      (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioo (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
  have hsub_upper : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hcont_h : ContinuousOn h (Set.Icc (1 / 2 : ℝ) 1) := H.contDiffOn.continuousOn.mono hsub_upper
  obtain ⟨κ₁, _, hmax_h⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont_h
  have hcont_rpow : ContinuousOn (fun κ : ℝ ↦ κ ^ (α - 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (show x ≠ 0 by linarith [hx.1])
  obtain ⟨κ₂, hκ₂_mem, hmax_rpow⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont_rpow
  have h1sub_cont : ContinuousOn (fun κ : ℝ ↦ 1 - κ) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have haesm : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)) := by
    refine ((((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.mul
      (continuousOn_id.rpow_const
        fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (show x ≠ 0 by linarith [hx.1]))).mul
      (h1sub_cont.rpow_const
        fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hx.2).ne')).mul
      (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)).aestronglyMeasurable
      measurableSet_Ioo
  have hint_upper : MeasureTheory.IntegrableOn f (Set.Ioo (1 / 2) 1) := by
    have hbase := ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := b)).mpr
      ⟨zero_lt_one, H.b_pos⟩).mono_set
        (Set.Ioo_subset_Ioo (show (0 : ℝ) ≤ 1 / 2 by norm_num) le_rfl)
    refine (hbase.const_mul (κ₂ ^ (α - 1) * h κ₁)).mono'
      (haesm.mono_set (Set.Ioo_subset_Ioo (show (0 : ℝ) ≤ 1 / 2 by norm_num) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hκ_icc : κ ∈ Set.Icc (1 / 2 : ℝ) 1 := Set.Ioo_subset_Icc_self hκ
    have hexp_le : Real.exp (-κ * (s / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hκ.1])
    have hh_pos : 0 < h κ := H.h_pos (hsub_upper hκ_icc)
    have hnonneg_kh : 0 ≤ κ ^ (α - 1) * h κ :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hκ.1]) _) hh_pos.le
    have h1κ_nonneg : 0 ≤ (1 - κ) ^ (b - 1) := Real.rpow_nonneg (sub_pos.mpr hκ.2).le _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hnonneg_kh) h1κ_nonneg |>
      fun h0 ↦ by convert h0 using 1; ring)]
    have hκ₂_nonneg : 0 ≤ κ₂ ^ (α - 1) := Real.rpow_nonneg (by linarith [hκ₂_mem.1]) _
    have hle1 : κ ^ (α - 1) ≤ κ₂ ^ (α - 1) := hmax_rpow hκ_icc
    have hle2 : h κ ≤ h κ₁ := hmax_h hκ_icc
    calc
      Real.exp (-κ * (s / 2)) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
        = Real.exp (-κ * (s / 2)) * (κ ^ (α - 1) * h κ) * (1 - κ) ^ (b - 1) := by ring
      _ ≤ 1 * (κ₂ ^ (α - 1) * h κ₁) * (1 - κ) ^ (b - 1) := by gcongr
      _ = (κ₂ ^ (α - 1) * h κ₁) * (κ ^ ((1 : ℝ) - 1) * (1 - κ) ^ (b - 1)) := by
          simp only [sub_self, Real.rpow_zero, one_mul]
  have hint_lower : MeasureTheory.IntegrableOn f (Set.Ioo 0 (1 / 2)) := by
    rcases hα with hα_pos | ⟨rfl, hint_inv⟩
    · obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp H.tendsto_logDerivRatio
        (α / 2) (half_pos hα_pos)
      set u₀ : ℝ := min (1 / 2) (r / 2)
      have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (half_pos hr_pos)
      have hu₀_half : u₀ ≤ 1 / 2 := min_le_left _ _
      have hu₀_ioc : u₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu₀_pos, by linarith⟩
      have hbound_u₀ : ∀ κ ∈ Set.Ioc (0 : ℝ) u₀, h κ ≤ (h u₀ * u₀ ^ (α / 2)) * κ ^ (-(α / 2)) := by
        intro κ hκ
        let g : ℝ → ℝ := fun x ↦ Real.log (h x) + (α / 2) * Real.log x
        have hsub : Set.Icc κ u₀ ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
          ⟨lt_of_lt_of_le hκ.1 hx.1, le_trans hx.2 (by linarith)⟩
        have hcont_g : ContinuousOn g (Set.Icc κ u₀) :=
          ((H.contDiffOn.continuousOn.mono hsub).log fun x hx ↦ (H.h_pos (hsub hx)).ne').add
            (continuousOn_const.mul (continuousOn_id.log fun x hx ↦ (hsub hx).1.ne'))
        have hmono : MonotoneOn g (Set.Icc κ u₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc κ u₀) hcont_g
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨lt_trans hκ.1 hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩
              have hdiff := ((H.contDiffOn.mono Set.Ioo_subset_Ioc_self).differentiableOn
                one_ne_zero x hx_ioo).differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
              exact ((hdiff.hasDerivAt.log (H.h_pos (Set.Ioo_subset_Ioc_self hx_ioo)).ne').add
                ((Real.hasDerivAt_log hx_ioo.1.ne').const_mul
                  (α / 2))).differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          rw [interior_Icc] at hx
          have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_trans hκ.1 hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩
          have hdiff := ((H.contDiffOn.mono Set.Ioo_subset_Ioc_self).differentiableOn
            one_ne_zero x hx_ioo).differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
          have hg_deriv : HasDerivAt g (deriv h x / h x + (α / 2) * x⁻¹) x :=
            (hdiff.hasDerivAt.log (H.h_pos (Set.Ioo_subset_Ioc_self hx_ioo)).ne').add
              ((Real.hasDerivAt_log hx_ioo.1.ne').const_mul (α / 2))
          rw [hg_deriv.deriv]
          have hx_dist : dist x 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hx_ioo.1]
            linarith [hx.2, min_le_right (1 / 2 : ℝ) (r / 2)]
          have hlt := hr hx_ioo.1 hx_dist
          rw [Real.dist_eq, sub_zero, abs_lt] at hlt
          have hrew : deriv h x / h x + (α / 2) * x⁻¹ =
              x⁻¹ * (x * deriv h x / h x + α / 2) := by field_simp [hx_ioo.1.ne']
          rw [hrew]
          exact mul_nonneg (inv_nonneg.mpr hx_ioo.1.le) (by linarith [hlt.1])
        have hg_le : Real.exp (g κ) ≤ Real.exp (g u₀) :=
          Real.exp_le_exp.mpr (hmono ⟨le_rfl, hκ.2⟩ ⟨hκ.2, le_rfl⟩ hκ.2)
        have hexp_κ : Real.exp (g κ) = h κ * κ ^ (α / 2) := by
          simp only [g]
          rw [Real.exp_add, Real.exp_log (H.h_pos (hsub ⟨le_rfl, hκ.2⟩)),
            mul_comm (α / 2), Real.rpow_def_of_pos hκ.1]
        have hexp_u₀ : Real.exp (g u₀) = h u₀ * u₀ ^ (α / 2) := by
          simp only [g]
          rw [Real.exp_add, Real.exp_log (H.h_pos hu₀_ioc),
            mul_comm (α / 2), Real.rpow_def_of_pos hu₀_pos]
        rw [hexp_κ, hexp_u₀] at hg_le
        have hrpow_nn : 0 ≤ κ ^ (-(α / 2)) := Real.rpow_nonneg hκ.1.le _
        calc
          h κ = (h κ * κ ^ (α / 2)) * κ ^ (-(α / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hκ.1, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ (h u₀ * u₀ ^ (α / 2)) * κ ^ (-(α / 2)) := by gcongr
      have hint_u₀ : MeasureTheory.IntegrableOn f (Set.Ioo 0 u₀) := by
        have hbase := ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α / 2) (b := b)).mpr
          ⟨half_pos hα_pos, H.b_pos⟩).mono_set
            (Set.Ioo_subset_Ioo le_rfl (show u₀ ≤ 1 by linarith))
        refine (hbase.const_mul (h u₀ * u₀ ^ (α / 2))).mono'
          (haesm.mono_set (Set.Ioo_subset_Ioo le_rfl (show u₀ ≤ 1 by linarith))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
        have hexp_le : Real.exp (-κ * (s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ.1])
        have hh_le := hbound_u₀ κ ⟨hκ.1, hκ.2.le⟩
        have h1κ_pos : 0 < 1 - κ := by linarith [hκ.2]
        have hnonneg_k : 0 ≤ κ ^ (α - 1) := Real.rpow_nonneg hκ.1.le _
        have hnonneg_kh : 0 ≤ κ ^ (α - 1) * h κ :=
          mul_nonneg hnonneg_k (H.h_pos ⟨hκ.1, by linarith [hκ.2]⟩).le
        have hnonneg_1k : 0 ≤ (1 - κ) ^ (b - 1) := Real.rpow_nonneg h1κ_pos.le _
        rw [Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hnonneg_kh) hnonneg_1k |>
            fun h0 ↦ by convert h0 using 1; ring)]
        have hrpow_id : κ ^ (α - 1) * κ ^ (-(α / 2)) = κ ^ (α / 2 - 1) := by
          rw [← Real.rpow_add hκ.1]
          congr 1
          ring
        calc
          Real.exp (-κ * (s / 2)) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
            = Real.exp (-κ * (s / 2)) * (κ ^ (α - 1) * h κ) * (1 - κ) ^ (b - 1) := by ring
          _ ≤ 1 * (κ ^ (α - 1) * ((h u₀ * u₀ ^ (α / 2)) * κ ^ (-(α / 2)))) *
              (1 - κ) ^ (b - 1) := by gcongr
          _ = (h u₀ * u₀ ^ (α / 2)) * (κ ^ (α / 2 - 1) * (1 - κ) ^ (b - 1)) := by
              rw [← hrpow_id]
              ring
      have hsub_mid : Set.Icc u₀ (1 / 2) ⊆ Set.Ioc 0 1 := fun x hx ↦
        ⟨lt_of_lt_of_le hu₀_pos hx.1, by linarith [hx.2]⟩
      have h1sub_mid : ContinuousOn (fun κ : ℝ ↦ 1 - κ) (Set.Icc u₀ (1 / 2)) :=
        continuousOn_const.sub continuousOn_id
      have hcont_f : ContinuousOn f (Set.Icc u₀ (1 / 2)) :=
        ((((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.mul
          (continuousOn_id.rpow_const
            fun x (hx : x ∈ Set.Icc u₀ (1 / 2)) ↦ Or.inl (show x ≠ 0 by linarith [hx.1]))).mul
          (h1sub_mid.rpow_const
            fun x (hx : x ∈ Set.Icc u₀ (1 / 2)) ↦
              Or.inl (sub_pos.mpr (show x < 1 by linarith [hx.2])).ne')).mul
          (H.contDiffOn.continuousOn.mono hsub_mid))
      have hunion : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 u₀ ∪ Set.Icc u₀ (1 / 2) := by
        intro x hx
        rcases lt_or_ge x u₀ with hlt | hge
        · exact Or.inl ⟨hx.1, hlt⟩
        · exact Or.inr ⟨hge, hx.2.le⟩
      exact (hint_u₀.union hcont_f.integrableOn_Icc).mono_set hunion
    · refine ((hint_inv.mono_set
          (Set.Ioo_subset_Ioo le_rfl (show (1 / 2 : ℝ) ≤ 1 by norm_num))).const_mul
          ((1 / 2 : ℝ) ^ (b - 1))).mono'
        (haesm.mono_set (Set.Ioo_subset_Ioo le_rfl (show (1 / 2 : ℝ) ≤ 1 by norm_num))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
      have hexp_le : Real.exp (-κ * (s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ.1])
      have h1κ_le : (1 - κ) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hκ.2]) (by linarith [H.b_lt_one])
      have hh_pos : 0 < h κ := H.h_pos ⟨hκ.1, by linarith [hκ.2]⟩
      have hnonneg_inv : 0 ≤ κ⁻¹ * h κ := mul_nonneg (inv_nonneg.mpr hκ.1.le) hh_pos.le
      have hnonneg_1k : 0 ≤ (1 - κ) ^ (b - 1) := Real.rpow_nonneg (by linarith [hκ.2]) _
      have hf_eq : f κ = Real.exp (-κ * (s / 2)) * (1 - κ) ^ (b - 1) * (κ⁻¹ * h κ) := by
        dsimp [f]
        rw [zero_sub, Real.rpow_neg_one]
        ring
      rw [Real.norm_of_nonneg (by
        rw [hf_eq]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hnonneg_1k) hnonneg_inv), hf_eq]
      calc
        Real.exp (-κ * (s / 2)) * (1 - κ) ^ (b - 1) * (κ⁻¹ * h κ)
          ≤ 1 * (1 / 2 : ℝ) ^ (b - 1) * (κ⁻¹ * h κ) := by gcongr
        _ = (1 / 2 : ℝ) ^ (b - 1) * (κ⁻¹ * h κ) := by ring
  have hae_union : (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1) =ᵐ[volume] Set.Ioo 0 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 / 2 : ℝ))] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_union, Set.mem_Ioo]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hx).imp (fun hlt ↦ ⟨h1, hlt⟩) (fun hgt ↦ ⟨hgt, h2⟩)⟩
  exact (hint_lower.union hint_upper).congr_set_ae hae_union.symm

/-- Rao--Blackwellized Bayes estimator identity: averaging the
conditional posterior mean `(1 - \kappa) y` against the marginal posterior density
`\pi(\kappa \mid y)` recovers `\hat{\beta}(y)`. -/
theorem raoBlackwell_bayesEstimator {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    (∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
          (1 - κ) ^ (b - 1) * h κ)⁻¹ •
      (∫ κ in (0 : ℝ)..1,
        (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
          (1 - κ) ^ (b - 1) * h κ) • ((1 - κ) • y)) =
      bayesEstimator p a b h y := by
  let w0 : ℝ → ℝ := fun κ ↦
    Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
  let w1 : ℝ → ℝ := fun κ ↦
    Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ
  have hα0 : 0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hα1 : 0 < (p : ℝ) / 2 + a + 1 := by
    rcases hα0 with hgt | ⟨heq, _⟩ <;> linarith
  have hint0 : IntervalIntegrable w0 volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_posterior_weight H hα0 (‖y‖ ^ 2) (sq_nonneg _)).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hint1 : IntervalIntegrable w1 volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa [w1, add_sub_cancel_right] using
      (integrableOn_posterior_weight H (Or.inl hα1) (‖y‖ ^ 2) (sq_nonneg _)).congr_set_ae
        Ioo_ae_eq_Ioc.symm
  have hpull : (∫ κ in (0 : ℝ)..1, w0 κ • ((1 - κ) • y)) =
      (∫ κ in (0 : ℝ)..1, w0 κ * (1 - κ)) • y := by
    have hsmul : (fun κ ↦ w0 κ • ((1 - κ) • y)) = fun κ ↦ (w0 κ * (1 - κ)) • y := by
      ext κ
      rw [smul_smul]
    rw [hsmul]
    exact intervalIntegral.integral_smul_const _ _
  have hsplit : (∫ κ in (0 : ℝ)..1, w0 κ * (1 - κ)) =
      (∫ κ in (0 : ℝ)..1, w0 κ) - (∫ κ in (0 : ℝ)..1, w1 κ) := by
    have hcongr : (∫ κ in (0 : ℝ)..1, w0 κ * (1 - κ)) =
        ∫ κ in (0 : ℝ)..1, (w0 κ - w1 κ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
        (Eventually.of_forall fun κ hκ ↦ ?_)
      have hrpow : κ ^ ((p : ℝ) / 2 + a) = κ ^ ((p : ℝ) / 2 + a - 1) * κ := by
        conv_lhs =>
          rw [show (p : ℝ) / 2 + a = ((p : ℝ) / 2 + a - 1) + 1 by ring,
            Real.rpow_add hκ.1, Real.rpow_one]
      dsimp [w0, w1]
      rw [hrpow]
      ring
    rw [hcongr, intervalIntegral.integral_sub hint0 hint1]
  have hden_ne : (∫ κ in (0 : ℝ)..1, w0 κ) ≠ 0 := by
    intro hzero
    have hpos : (0 : ℝ) < ∫ κ in Set.Ioo (0 : ℝ) 1, w0 κ := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg hκ.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _))
            (H.h_pos ⟨hκ.1, hκ.2.le⟩).le)
        (integrableOn_posterior_weight H hα0 (‖y‖ ^ 2) (sq_nonneg _))]
      have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Function.support w0 ∩ Set.Ioo 0 1 := by
        intro κ hκ
        have hκ_ioo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
        refine ⟨ne_of_gt ?_, hκ_ioo⟩
        exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hκ_ioo.1 _))
          (Real.rpow_pos_of_pos (sub_pos.mpr hκ_ioo.2) _)) (H.h_pos ⟨hκ_ioo.1, hκ_ioo.2.le⟩)
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo]; norm_num) (measure_mono hsub)
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm] at hzero
    linarith
  have hw0_eq : (∫ κ in (0 : ℝ)..1, w0 κ) =
      ∫ κ in (0 : ℝ)..1, Real.exp (-(‖y‖ ^ 2 * κ / 2)) *
        κ ^ (((p : ℝ) + 2 * a - 2) / 2) * (1 - κ) ^ (b - 1) * h κ := by
    dsimp [w0]
    congr 1 with κ
    have hexp : -κ * (‖y‖ ^ 2 / 2) = -(‖y‖ ^ 2 * κ / 2) := by ring
    have hexpon : (p : ℝ) / 2 + a - 1 = ((p : ℝ) + 2 * a - 2) / 2 := by ring
    rw [hexp, hexpon]
  have hw1_eq : (∫ κ in (0 : ℝ)..1, w1 κ) =
      ∫ κ in (0 : ℝ)..1, Real.exp (-(‖y‖ ^ 2 * κ / 2)) *
        κ ^ (((p : ℝ) + 2 * a) / 2) * (1 - κ) ^ (b - 1) * h κ := by
    dsimp [w1]
    congr 1 with κ
    have hexp : -κ * (‖y‖ ^ 2 / 2) = -(‖y‖ ^ 2 * κ / 2) := by ring
    have hexpon : (p : ℝ) / 2 + a = ((p : ℝ) + 2 * a) / 2 := by ring
    rw [hexp, hexpon]
  rw [hpull, hsplit, smul_smul, bayesEstimator_eq_ratio_smul]
  congr 1
  rw [hw0_eq] at hden_ne
  rw [hw0_eq, hw1_eq, inv_mul_eq_div, sub_div, div_self hden_ne]

end Papers.arxiv_2308_09339
