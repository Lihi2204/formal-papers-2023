module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2308_11660.ModelAndDuration

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Maximum Likelihood Estimation under T1–T2 Mixture Censoring

Formalizes Section 5 of K. K. Anakha and V. M. Chacko, *Type I-Type II Mixture Censoring Scheme
for Lifetime Data Analysis* (`arXiv:2308.11660v1`, `mixture.tex:227-267`, Eqs. (3)–(6)):

1. **Score functions and derivatives (`mixture.tex:231-253`, Eqs. (3)–(4))**:
   - Auxiliary sums `weibullQ`, `weibullP`, and `weibullR`, with $Q' = P$ (`hasDerivAt_weibullQ`)
     and $P' = R$ (`hasDerivAt_weibullP`), Case I ($w = n$) simplifications, and $w \le n$
     real-subtraction forms.
   - Exact partial derivatives `hasDerivAt_weibullCensoredLogLikelihood_gamma` and
     `hasDerivAt_weibullCensoredLogLikelihood_delta` in Case I ($w = n$) and Case II ($w < n$).
2. **Profile estimator, fixed-point equivalence, and denominator positivity (`mixture.tex:255-264`,
   Eqs. (5)–(6))**:
   - Profile estimator $\hat{\delta} = v(\gamma) = w / Q(\gamma)$ (`weibullProfileDelta`) and strict
     global optimality over $\delta > 0$ (`weibullCensoredLogLikelihood_le_profileDelta`,
     `weibullCensoredLogLikelihood_eq_profileDelta_iff`).
   - Unconditional positivity of $v(\gamma) P(\gamma) - \sum \log x_i$ on non-degenerate
     censored data (`weibullProfileDelta_mul_weibullP_sub_sum_log_pos`), yielding
     `mleScoreEquations_iff_fixedPoint_of_nonconst`.
3. **Profile concavity and uniqueness of the MLE (`mixture.tex:249-267`)**:
   - Cauchy–Schwarz inequality $P(\gamma)^2 \le Q(\gamma) R(\gamma)$
     (`sq_weibullP_le_weibullQ_mul_weibullR`), strict concavity of the profile log-likelihood
     $\gamma \mapsto \ell(\gamma, v(\gamma))$ on $(0, \infty)$
     (`strictConcaveOn_weibullProfileLogLikelihood`), and uniqueness and strict global
     maximality of any positive critical point solving Eqs. (3)–(4)
     (`mleScoreEquations_unique`, `mleScoreEquations_strictGlobalMax`).

## Main declarations

- `Papers.arxiv_2308_11660.weibullP`, `Papers.arxiv_2308_11660.weibullQ`,
  `Papers.arxiv_2308_11660.weibullR`
- `Papers.arxiv_2308_11660.hasDerivAt_weibullCensoredLogLikelihood_gamma`,
  `Papers.arxiv_2308_11660.hasDerivAt_weibullCensoredLogLikelihood_delta`
- `Papers.arxiv_2308_11660.weibullProfileDelta`,
  `Papers.arxiv_2308_11660.weibullFixedPointGamma`,
  `Papers.arxiv_2308_11660.weibullProfileLogLikelihood`
- `Papers.arxiv_2308_11660.weibullProfileDelta_mul_weibullP_sub_sum_log_pos`,
  `Papers.arxiv_2308_11660.mleScoreEquations_iff_fixedPoint_of_nonconst`
- `Papers.arxiv_2308_11660.strictConcaveOn_weibullProfileLogLikelihood`,
  `Papers.arxiv_2308_11660.mleScoreEquations_unique`,
  `Papers.arxiv_2308_11660.mleScoreEquations_strictGlobalMax`

## Source correspondence

- `mixture.tex:231-245` (partial derivatives of $\log L$ in Case I and Case II):
  `hasDerivAt_weibullCensoredLogLikelihood_gamma`,
  `hasDerivAt_weibullCensoredLogLikelihood_gamma_case_one`,
  `hasDerivAt_weibullCensoredLogLikelihood_delta`,
  `hasDerivAt_weibullCensoredLogLikelihood_delta_case_one`.
- `mixture.tex:249-253` (Eqs. (3)–(4), combined score equations with $P$ and $Q$):
  `weibullP`, `weibullQ`, `weibullP_case_one`, `weibullQ_case_one`, `hasDerivAt_weibullQ`.
- `mixture.tex:255-264` (Eqs. (5)–(6), profile MLE $v(\gamma)$ and fixed-point function
  $u(\gamma)$): `weibullProfileDelta`, `weibullFixedPointGamma`, `scoreDelta_eq_zero_iff`,
  `weibullCensoredLogLikelihood_le_profileDelta`,
  `weibullCensoredLogLikelihood_eq_profileDelta_iff`,
  `weibullProfileDelta_mul_weibullP_sub_sum_log_pos`,
  `scoreGamma_profile_eq_zero_iff_of_nonconst`, `mleScoreEquations_iff_fixedPoint_of_nonconst`,
  `strictConcaveOn_weibullProfileLogLikelihood`, `mleScoreEquations_unique`,
  `mleScoreEquations_strictGlobalMax`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function Real Set
open scoped Topology

/-! ### 1. Auxiliary Power Sums and Score Derivatives -/

section ScoreFunctions

/-- The auxiliary log-weighted power sum
$P(\gamma) = \sum_{i=1}^w x_i^\gamma \log x_i + (n - w) U^\gamma \log U$ (`mixture.tex:253`). -/
@[expose] noncomputable def weibullP (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (∑ i : Fin w, x i ^ γ * Real.log (x i)) + (n - w : ℕ) * (U ^ γ * Real.log U)

/-- Definitional expansion of `weibullP`. -/
theorem weibullP_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullP n w x U γ =
      (∑ i : Fin w, x i ^ γ * Real.log (x i)) + (n - w : ℕ) * (U ^ γ * Real.log U) := rfl

/-- Real-subtraction expansion of `weibullP` under $w \le n$. -/
theorem weibullP_eq_cast {n w : ℕ} (hwn : w ≤ n) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullP n w x U γ =
      (∑ i : Fin w, x i ^ γ * Real.log (x i)) +
        ((n : ℝ) - (w : ℝ)) * (U ^ γ * Real.log U) := by
  rw [weibullP_def, Nat.cast_sub hwn]

/-- The auxiliary power sum
$Q(\gamma) = \sum_{i=1}^w x_i^\gamma + (n - w) U^\gamma$ (`mixture.tex:253`). -/
@[expose] noncomputable def weibullQ (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (∑ i : Fin w, x i ^ γ) + (n - w : ℕ) * U ^ γ

/-- Definitional expansion of `weibullQ`. -/
theorem weibullQ_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullQ n w x U γ = (∑ i : Fin w, x i ^ γ) + (n - w : ℕ) * U ^ γ := rfl

/-- Real-subtraction expansion of `weibullQ` under $w \le n$. -/
theorem weibullQ_eq_cast {n w : ℕ} (hwn : w ≤ n) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullQ n w x U γ = (∑ i : Fin w, x i ^ γ) + ((n : ℝ) - (w : ℝ)) * U ^ γ := by
  rw [weibullQ_def, Nat.cast_sub hwn]

/-- Second-derivative log-squared power sum
$R(\gamma) = \sum_{i=1}^w x_i^\gamma (\log x_i)^2 + (n - w) U^\gamma (\log U)^2$. -/
@[expose] noncomputable def weibullR (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (∑ i : Fin w, x i ^ γ * (Real.log (x i)) ^ 2) + (n - w : ℕ) * (U ^ γ * (Real.log U) ^ 2)

/-- Definitional expansion of `weibullR`. -/
theorem weibullR_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullR n w x U γ =
      (∑ i : Fin w, x i ^ γ * (Real.log (x i)) ^ 2) +
        (n - w : ℕ) * (U ^ γ * (Real.log U) ^ 2) := rfl

/-- In Case I ($w = n$), $P(\gamma)$ simplifies to $\sum_{i=1}^n x_i^\gamma \log x_i$
(`mixture.tex:253`). -/
@[simp]
theorem weibullP_case_one (n : ℕ) (x : Fin n → ℝ) (U γ : ℝ) :
    weibullP n n x U γ = ∑ i : Fin n, x i ^ γ * Real.log (x i) := by
  simp [weibullP_def]

/-- In Case I ($w = n$), $Q(\gamma)$ simplifies to $\sum_{i=1}^n x_i^\gamma$
(`mixture.tex:253`). -/
@[simp]
theorem weibullQ_case_one (n : ℕ) (x : Fin n → ℝ) (U γ : ℝ) :
    weibullQ n n x U γ = ∑ i : Fin n, x i ^ γ := by
  simp [weibullQ_def]

/-- Whenever $w > 0$, $x_i > 0$, and $U \ge 0$, the power sum $Q(\gamma)$ is strictly positive. -/
theorem weibullQ_pos (n : ℕ) {w : ℕ} (hw : 0 < w) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) (γ : ℝ) :
    0 < weibullQ n w x U γ := by
  have : Nonempty (Fin w) := Fin.pos_iff_nonempty.mp hw
  have hsum : 0 < ∑ i : Fin w, x i ^ γ :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) γ) Finset.univ_nonempty
  have htail : 0 ≤ (n - w : ℕ) * U ^ γ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hU γ)
  rw [weibullQ_def]
  linarith

/-- Nonnegativity of `weibullR` for $x_i > 0$ and $U \ge 0$. -/
theorem weibullR_nonneg (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) (γ : ℝ) :
    0 ≤ weibullR n w x U γ := by
  rw [weibullR_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx i).le γ) (sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hU γ) (sq_nonneg _)))

/-- The derivative of $Q(\gamma)$ with respect to $\gamma$ is $P(\gamma)$ for $x_i > 0$ and
$U > 0$. -/
theorem hasDerivAt_weibullQ (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 < U) (γ : ℝ) :
    HasDerivAt (weibullQ n w x U) (weibullP n w x U γ) γ := by
  have hq : weibullQ n w x U = fun γ' ↦ (∑ i : Fin w, x i ^ γ') + (n - w : ℕ) * U ^ γ' := by
    ext γ'; exact weibullQ_def n w x U γ'
  rw [hq, weibullP_def]
  have hsum : HasDerivAt (fun γ' : ℝ ↦ ∑ i : Fin w, x i ^ γ')
      (∑ i : Fin w, x i ^ γ * Real.log (x i)) γ := by
    have h := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin w))) ↦
      (hasDerivAt_id γ).const_rpow (hx i)
    simpa [Finset.sum_fn, mul_comm] using h
  have htail : HasDerivAt (fun γ' : ℝ ↦ ((n - w : ℕ) : ℝ) * U ^ γ')
      (((n - w : ℕ) : ℝ) * (U ^ γ * Real.log U)) γ := by
    simpa [mul_comm (Real.log U)] using
      ((hasDerivAt_id γ).const_rpow hU).const_mul ((n - w : ℕ) : ℝ)
  exact hsum.add htail

/-- The derivative of $P(\gamma)$ with respect to $\gamma$ is $R(\gamma)$ for $x_i > 0$ and
$U > 0$. -/
theorem hasDerivAt_weibullP (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 < U) (γ : ℝ) :
    HasDerivAt (weibullP n w x U) (weibullR n w x U γ) γ := by
  have hp : weibullP n w x U =
      fun γ' ↦ (∑ i : Fin w, x i ^ γ' * Real.log (x i)) +
        (n - w : ℕ) * (U ^ γ' * Real.log U) := by
    ext γ'; exact weibullP_def n w x U γ'
  rw [hp, weibullR_def]
  have hsum : HasDerivAt (fun γ' : ℝ ↦ ∑ i : Fin w, x i ^ γ' * Real.log (x i))
      (∑ i : Fin w, x i ^ γ * (Real.log (x i)) ^ 2) γ := by
    have h := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin w))) ↦
      (((hasDerivAt_id γ).const_rpow (hx i)).mul_const (Real.log (x i)))
    have h' : HasDerivAt (fun γ' ↦ ∑ i : Fin w, x i ^ γ' * Real.log (x i))
        (∑ i : Fin w, Real.log (x i) * 1 * x i ^ id γ * Real.log (x i)) γ := by
      simpa [Finset.sum_fn] using h
    refine h'.congr_deriv ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [id]
    ring
  have htail : HasDerivAt (fun γ' : ℝ ↦ ((n - w : ℕ) : ℝ) * (U ^ γ' * Real.log U))
      (((n - w : ℕ) : ℝ) * (U ^ γ * (Real.log U) ^ 2)) γ := by
    have h := (((hasDerivAt_id γ).const_rpow hU).mul_const (Real.log U)).const_mul
      ((n - w : ℕ) : ℝ)
    refine h.congr_deriv ?_
    dsimp only [id]
    ring
  exact hsum.add htail

/-- Algebraic expression of `weibullCensoredLogLikelihood` in terms of `weibullQ`. -/
theorem weibullCensoredLogLikelihood_eq_sub_weibullQ (n w : ℕ) (x : Fin w → ℝ) (U γ δ : ℝ) :
    weibullCensoredLogLikelihood n w x U γ δ =
      (w : ℝ) * Real.log γ + (w : ℝ) * Real.log δ + (γ - 1) * (∑ i : Fin w, Real.log (x i)) -
        δ * weibullQ n w x U γ := by
  rw [weibullCensoredLogLikelihood_def, weibullQ_def]
  ring

/-- **Score derivative with respect to $\gamma$ (Section 5, Eq. (3), `mixture.tex:231-238, 250`)**:
for $\gamma > 0$, $x_i > 0$, and $U > 0$,
$\frac{\partial \log L}{\partial \gamma}(\gamma, \delta) =
\frac{w}{\gamma} + \sum_{i=1}^w \log x_i - \delta P(\gamma)$. -/
theorem hasDerivAt_weibullCensoredLogLikelihood_gamma (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) {γ : ℝ} (hγ : 0 < γ) (δ : ℝ) :
    HasDerivAt (fun γ' ↦ weibullCensoredLogLikelihood n w x U γ' δ)
      ((w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) - δ * weibullP n w x U γ) γ := by
  simp_rw [weibullCensoredLogLikelihood_eq_sub_weibullQ]
  have h1 : HasDerivAt (fun γ' : ℝ ↦ (w : ℝ) * Real.log γ') ((w : ℝ) * γ⁻¹) γ :=
    (Real.hasDerivAt_log hγ.ne').const_mul (w : ℝ)
  have h2 : HasDerivAt (fun _ : ℝ ↦ (w : ℝ) * Real.log δ) 0 γ :=
    hasDerivAt_const γ ((w : ℝ) * Real.log δ)
  have h3 : HasDerivAt (fun γ' : ℝ ↦ (γ' - 1) * ∑ i : Fin w, Real.log (x i))
      (1 * ∑ i : Fin w, Real.log (x i)) γ :=
    ((hasDerivAt_id γ).sub_const 1).mul_const (∑ i : Fin w, Real.log (x i))
  have h4 : HasDerivAt (fun γ' : ℝ ↦ δ * weibullQ n w x U γ')
      (δ * weibullP n w x U γ) γ :=
    (hasDerivAt_weibullQ n w hx hU γ).const_mul δ
  convert ((h1.add h2).add h3).sub h4 using 1
  ring

/-- **Case I ($w = n$) score derivative with respect to $\gamma$ (`mixture.tex:234`)**. -/
theorem hasDerivAt_weibullCensoredLogLikelihood_gamma_case_one (n : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) {γ : ℝ} (hγ : 0 < γ) (δ : ℝ) :
    HasDerivAt (fun γ' ↦ weibullCensoredLogLikelihood n n x U γ' δ)
      ((n : ℝ) / γ + (∑ i : Fin n, Real.log (x i)) -
        δ * ∑ i : Fin n, x i ^ γ * Real.log (x i)) γ := by
  simpa [weibullP_case_one] using
    hasDerivAt_weibullCensoredLogLikelihood_gamma n n hx hU hγ δ

/-- **Score derivative with respect to $\delta$ (Section 5, Eq. (4), `mixture.tex:240-245, 251`)**:
for $\delta > 0$,
$\frac{\partial \log L}{\partial \delta}(\gamma, \delta) = \frac{w}{\delta} - Q(\gamma)$. -/
theorem hasDerivAt_weibullCensoredLogLikelihood_delta (n w : ℕ) (x : Fin w → ℝ)
    (U γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun δ' ↦ weibullCensoredLogLikelihood n w x U γ δ')
      ((w : ℝ) / δ - weibullQ n w x U γ) δ := by
  simp_rw [weibullCensoredLogLikelihood_eq_sub_weibullQ]
  have h1 : HasDerivAt
      (fun δ' : ℝ ↦ (w : ℝ) * Real.log γ + (w : ℝ) * Real.log δ' +
        (γ - 1) * ∑ i : Fin w, Real.log (x i))
      ((w : ℝ) * δ⁻¹) δ := by
    have hlog : HasDerivAt (fun δ' : ℝ ↦ (w : ℝ) * Real.log δ') ((w : ℝ) * δ⁻¹) δ :=
      (Real.hasDerivAt_log hδ.ne').const_mul (w : ℝ)
    convert ((hasDerivAt_const δ ((w : ℝ) * Real.log γ)).add hlog).add
      (hasDerivAt_const δ ((γ - 1) * ∑ i : Fin w, Real.log (x i))) using 1
    ring
  have h2 : HasDerivAt (fun δ' : ℝ ↦ δ' * weibullQ n w x U γ)
      (1 * weibullQ n w x U γ) δ :=
    (hasDerivAt_id δ).mul_const (weibullQ n w x U γ)
  convert h1.sub h2 using 1
  ring

/-- **Case I ($w = n$) score derivative with respect to $\delta$ (`mixture.tex:242`)**. -/
theorem hasDerivAt_weibullCensoredLogLikelihood_delta_case_one (n : ℕ) (x : Fin n → ℝ)
    (U γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun δ' ↦ weibullCensoredLogLikelihood n n x U γ δ')
      ((n : ℝ) / δ - ∑ i : Fin n, x i ^ γ) δ := by
  simpa [weibullQ_case_one] using
    hasDerivAt_weibullCensoredLogLikelihood_delta n n x U γ hδ

end ScoreFunctions

/-! ### 2. Profile Estimator, Fixed-Point Characterization, and Strict Concavity -/

section ProfileLikelihood

/-- **Equation (5) (`mixture.tex:257`)**: the profile scale estimator
$\hat{\delta} = v(\gamma) = \frac{w}{Q(\gamma)}$. -/
@[expose] noncomputable def weibullProfileDelta (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (w : ℝ) / weibullQ n w x U γ

/-- Definitional expansion of `weibullProfileDelta`. -/
theorem weibullProfileDelta_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullProfileDelta n w x U γ = (w : ℝ) / weibullQ n w x U γ := rfl

/-- **Equation (6) (`mixture.tex:261`)**: the profile fixed-point function
$u(\gamma) = \frac{w}{v(\gamma) P(\gamma) - \sum_{i=1}^w \log x_i}$. -/
@[expose] noncomputable def weibullFixedPointGamma (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (w : ℝ) / (weibullProfileDelta n w x U γ * weibullP n w x U γ - ∑ i : Fin w, Real.log (x i))

/-- Definitional expansion of `weibullFixedPointGamma`. -/
theorem weibullFixedPointGamma_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullFixedPointGamma n w x U γ =
      (w : ℝ) /
        (weibullProfileDelta n w x U γ * weibullP n w x U γ - ∑ i : Fin w, Real.log (x i)) := rfl

/-- Profile log-likelihood function $\ell_{\mathrm{prof}}(\gamma) = \ell(\gamma, v(\gamma))$
obtained by substituting Eq. (5) into $\ell(\gamma, \delta)$. -/
@[expose] noncomputable def weibullProfileLogLikelihood (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  weibullCensoredLogLikelihood n w x U γ (weibullProfileDelta n w x U γ)

/-- Definitional expansion of `weibullProfileLogLikelihood`. -/
theorem weibullProfileLogLikelihood_def (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) :
    weibullProfileLogLikelihood n w x U γ =
      weibullCensoredLogLikelihood n w x U γ (weibullProfileDelta n w x U γ) := rfl

/-- Explicit expansion of `weibullProfileLogLikelihood` for $w > 0$ and $Q(\gamma) > 0$. -/
theorem weibullProfileLogLikelihood_eq {n w : ℕ} (hw : 0 < w) (x : Fin w → ℝ) (U γ : ℝ)
    (hQ : 0 < weibullQ n w x U γ) :
    weibullProfileLogLikelihood n w x U γ =
      (w : ℝ) * Real.log γ + (w : ℝ) * Real.log (w : ℝ) -
        (w : ℝ) * Real.log (weibullQ n w x U γ) +
        (γ - 1) * (∑ i : Fin w, Real.log (x i)) - (w : ℝ) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  rw [weibullProfileLogLikelihood_def, weibullCensoredLogLikelihood_eq_sub_weibullQ,
    weibullProfileDelta_def, Real.log_div hw_pos.ne' hQ.ne',
    div_mul_cancel₀ _ hQ.ne']
  ring

/-- **Characterization of the $\delta$-score equation (Eq. (4) $\leftrightarrow$ Eq. (5),
`mixture.tex:251, 257`)**. -/
theorem scoreDelta_eq_zero_iff (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hQ : 0 < weibullQ n w x U γ) :
    (w : ℝ) / δ - weibullQ n w x U γ = 0 ↔ δ = weibullProfileDelta n w x U γ := by
  rw [weibullProfileDelta_def, sub_eq_zero, div_eq_iff hδ.ne', eq_div_iff hQ.ne', mul_comm]
  exact eq_comm

/-- **Global profile maximization of $\ell(\gamma, \delta)$ at $\delta = v(\gamma)$**. -/
theorem weibullCensoredLogLikelihood_le_profileDelta {n w : ℕ} (hw : 0 < w)
    (x : Fin w → ℝ) (U γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hQ : 0 < weibullQ n w x U γ) :
    weibullCensoredLogLikelihood n w x U γ δ ≤ weibullProfileLogLikelihood n w x U γ := by
  rw [weibullProfileLogLikelihood_def]
  set δ₀ := weibullProfileDelta n w x U γ
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hδ₀_pos : 0 < δ₀ := div_pos hw_pos hQ
  have hQ_eq : weibullQ n w x U γ = (w : ℝ) / δ₀ := by
    dsimp [δ₀]
    rw [weibullProfileDelta_def, div_div_cancel₀ hw_pos.ne']
  have hdiff : weibullCensoredLogLikelihood n w x U γ δ -
      weibullCensoredLogLikelihood n w x U γ δ₀ =
      (w : ℝ) * (Real.log (δ / δ₀) - (δ / δ₀ - 1)) := by
    rw [weibullCensoredLogLikelihood_eq_sub_weibullQ,
      weibullCensoredLogLikelihood_eq_sub_weibullQ, hQ_eq,
      Real.log_div hδ.ne' hδ₀_pos.ne']
    field_simp [hδ₀_pos.ne']
    ring
  have hlog : Real.log (δ / δ₀) ≤ δ / δ₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hδ hδ₀_pos)
  have hle : weibullCensoredLogLikelihood n w x U γ δ -
      weibullCensoredLogLikelihood n w x U γ δ₀ ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hw_pos.le (sub_nonpos.mpr hlog)
  linarith

/-- **Strict uniqueness of the profile maximizer $\delta = v(\gamma)$**. -/
theorem weibullCensoredLogLikelihood_eq_profileDelta_iff {n w : ℕ} (hw : 0 < w)
    (x : Fin w → ℝ) (U γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hQ : 0 < weibullQ n w x U γ) :
    weibullCensoredLogLikelihood n w x U γ δ = weibullProfileLogLikelihood n w x U γ ↔
      δ = weibullProfileDelta n w x U γ := by
  rw [weibullProfileLogLikelihood_def]
  set δ₀ := weibullProfileDelta n w x U γ
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hδ₀_pos : 0 < δ₀ := div_pos hw_pos hQ
  have hQ_eq : weibullQ n w x U γ = (w : ℝ) / δ₀ := by
    dsimp [δ₀]
    rw [weibullProfileDelta_def, div_div_cancel₀ hw_pos.ne']
  constructor
  · intro heq
    have hdiff : weibullCensoredLogLikelihood n w x U γ δ -
        weibullCensoredLogLikelihood n w x U γ δ₀ =
        (w : ℝ) * (Real.log (δ / δ₀) - (δ / δ₀ - 1)) := by
      rw [weibullCensoredLogLikelihood_eq_sub_weibullQ,
        weibullCensoredLogLikelihood_eq_sub_weibullQ, hQ_eq,
        Real.log_div hδ.ne' hδ₀_pos.ne']
      field_simp [hδ₀_pos.ne']
      ring
    rw [heq, sub_self] at hdiff
    have hlog_eq : Real.log (δ / δ₀) = δ / δ₀ - 1 := by
      have hzero := (mul_eq_zero.mp hdiff.symm).resolve_left hw_pos.ne'
      linarith
    have hone : δ / δ₀ = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (div_pos hδ hδ₀_pos) hne]
    exact (div_eq_one_iff_eq hδ₀_pos.ne').mp hone
  · rintro rfl
    rfl

/-- **Unconditional positivity of the fixed-point denominator (`mixture.tex:261`)**:
whenever $0 < w \le n$, all failure times $x_i > 0$ satisfy $x_i \le U$ ($U > 0$), $\gamma > 0$,
and the censored data are non-degenerate (either two failure times are distinct or $w < n$ with at
least one failure time strictly below $U$), the denominator
$v(\gamma) P(\gamma) - \sum_{i=1}^w \log x_i$ is strictly positive. -/
theorem weibullProfileDelta_mul_weibullP_sub_sum_log_pos {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) (hxU : ∀ i, x i ≤ U)
    {γ : ℝ} (hγ : 0 < γ) (hnc : (∃ i j, x i ≠ x j) ∨ (w < n ∧ ∃ i, x i < U)) :
    0 < weibullProfileDelta n w x U γ * weibullP n w x U γ - ∑ i : Fin w, Real.log (x i) := by
  have hQ := weibullQ_pos n hw hx hU.le γ
  rw [weibullProfileDelta_def, div_mul_eq_mul_div, sub_pos, lt_div_iff₀ hQ]
  set Q₀ : ℝ := ∑ i : Fin w, x i ^ γ
  set P₀ : ℝ := ∑ i : Fin w, x i ^ γ * Real.log (x i)
  set L : ℝ := ∑ i : Fin w, Real.log (x i)
  have hdecomp : (w : ℝ) * weibullP n w x U γ - L * weibullQ n w x U γ =
      ((w : ℝ) * P₀ - L * Q₀) +
        ((n - w : ℕ) : ℝ) * U ^ γ * ∑ i : Fin w, (Real.log U - Real.log (x i)) := by
    rw [weibullP_def, weibullQ_def]
    have hsumU : ∑ i : Fin w, (Real.log U - Real.log (x i)) = (w : ℝ) * Real.log U - L := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsumU]
    dsimp [P₀, Q₀, L]
    ring
  have hcheb_eq : 2 * ((w : ℝ) * P₀ - L * Q₀) =
      ∑ i : Fin w, ∑ j : Fin w, (x i ^ γ - x j ^ γ) * (Real.log (x i) - Real.log (x j)) := by
    have hterm : ∀ i j : Fin w,
        (x i ^ γ - x j ^ γ) * (Real.log (x i) - Real.log (x j)) =
          x i ^ γ * Real.log (x i) - x i ^ γ * Real.log (x j) -
            x j ^ γ * Real.log (x i) + x j ^ γ * Real.log (x j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin w, ∑ _j : Fin w, x i ^ γ * Real.log (x i)) = (w : ℝ) * P₀ := by
      simp [P₀, Finset.mul_sum]
    have h2 : (∑ i : Fin w, ∑ j : Fin w, x i ^ γ * Real.log (x j)) = L * Q₀ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [L, Q₀]
      ring
    have h3 : (∑ i : Fin w, ∑ j : Fin w, x j ^ γ * Real.log (x i)) = L * Q₀ := by
      simp_rw [mul_comm (x _ ^ γ), ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [L, Q₀]
    have h4 : (∑ _i : Fin w, ∑ j : Fin w, x j ^ γ * Real.log (x j)) = (w : ℝ) * P₀ := by
      simp [P₀, Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  have hpair_nn : ∀ i j : Fin w,
      0 ≤ (x i ^ γ - x j ^ γ) * (Real.log (x i) - Real.log (x j)) := fun i j ↦ by
    rcases lt_trichotomy (x i) (x j) with hij | hij | hij
    · have hp := Real.rpow_lt_rpow (hx i).le hij hγ
      have hl := Real.log_lt_log (hx i) hij
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp.le) (sub_nonpos.mpr hl.le)
    · simp [hij]
    · have hp := Real.rpow_lt_rpow (hx j).le hij hγ
      have hl := Real.log_lt_log (hx j) hij
      exact mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hl.le)
  have hpair_pos : ∀ {i j : Fin w}, x i ≠ x j →
      0 < (x i ^ γ - x j ^ γ) * (Real.log (x i) - Real.log (x j)) := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp := Real.rpow_lt_rpow (hx i).le hlt hγ
      have hl := Real.log_lt_log (hx i) hlt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr hl)
    · have hp := Real.rpow_lt_rpow (hx j).le hgt hγ
      have hl := Real.log_lt_log (hx j) hgt
      exact mul_pos (sub_pos.mpr hp) (sub_pos.mpr hl)
  have hcheb_nn : 0 ≤ (w : ℝ) * P₀ - L * Q₀ := by
    have hsum_nn : 0 ≤ ∑ i : Fin w, ∑ j : Fin w,
        (x i ^ γ - x j ^ γ) * (Real.log (x i) - Real.log (x j)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hpair_nn i j
    linarith
  have htail_sum_nn : 0 ≤ ∑ i : Fin w, (Real.log U - Real.log (x i)) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Real.log_le_log (hx i) (hxU i))
  have htail_nn : 0 ≤ ((n - w : ℕ) : ℝ) * U ^ γ * ∑ i : Fin w, (Real.log U - Real.log (x i)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hU γ).le) htail_sum_nn
  suffices hpos : 0 < (w : ℝ) * weibullP n w x U γ - L * weibullQ n w x U γ by linarith
  rw [hdecomp]
  rcases hnc with ⟨i, j, hij⟩ | ⟨hwn, i, hiU⟩
  · have hpair := hpair_pos hij
    have h2pos : 0 < 2 * ((w : ℝ) * P₀ - L * Q₀) := by
      rw [hcheb_eq]
      have hinner : 0 < ∑ j' : Fin w, (x i ^ γ - x j' ^ γ) * (Real.log (x i) - Real.log (x j')) :=
        Finset.sum_pos' (fun j' _ ↦ hpair_nn i j') ⟨j, Finset.mem_univ j, hpair⟩
      exact Finset.sum_pos' (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hpair_nn i' j')
        ⟨i, Finset.mem_univ i, hinner⟩
    linarith
  · have hnw_pos : (0 : ℝ) < ((n - w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hwn
    have hsum_pos : 0 < ∑ i' : Fin w, (Real.log U - Real.log (x i')) :=
      Finset.sum_pos' (fun i' _ ↦ sub_nonneg.mpr (Real.log_le_log (hx i') (hxU i')))
        ⟨i, Finset.mem_univ i, sub_pos.mpr (Real.log_lt_log (hx i) hiU)⟩
    have htail_pos :
        0 < ((n - w : ℕ) : ℝ) * U ^ γ * ∑ i' : Fin w, (Real.log U - Real.log (x i')) :=
      mul_pos (mul_pos hnw_pos (Real.rpow_pos_of_pos hU γ)) hsum_pos
    linarith

/-- **Characterization of the profile $\gamma$-score equation (Eq. (3) $\leftrightarrow$ Eq. (6),
`mixture.tex:250, 261`)** on non-degenerate censored data without an explicit `hdenom ≠ 0`
assumption. -/
theorem scoreGamma_profile_eq_zero_iff_of_nonconst {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) (hxU : ∀ i, x i ≤ U)
    {γ : ℝ} (hγ : 0 < γ) (hnc : (∃ i j, x i ≠ x j) ∨ (w < n ∧ ∃ i, x i < U)) :
    (w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) -
        weibullProfileDelta n w x U γ * weibullP n w x U γ = 0 ↔
      γ = weibullFixedPointGamma n w x U γ := by
  have hdenom := (weibullProfileDelta_mul_weibullP_sub_sum_log_pos hw hx hU hxU hγ hnc).ne'
  rw [weibullFixedPointGamma_def]
  have hsub : (w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) -
      weibullProfileDelta n w x U γ * weibullP n w x U γ =
      (w : ℝ) / γ -
        (weibullProfileDelta n w x U γ * weibullP n w x U γ - ∑ i : Fin w, Real.log (x i)) := by
    ring
  rw [hsub, sub_eq_zero, div_eq_iff hγ.ne', eq_div_iff hdenom, mul_comm]
  exact eq_comm

/-- **Joint MLE fixed-point theorem (Eqs. (3)–(4) $\leftrightarrow$ Eqs. (5)–(6),
`mixture.tex:249-264`)** on non-degenerate censored data, discharging the fixed-point
denominator condition unconditionally. -/
theorem mleScoreEquations_iff_fixedPoint_of_nonconst {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) (hxU : ∀ i, x i ≤ U)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hnc : (∃ i j, x i ≠ x j) ∨ (w < n ∧ ∃ i, x i < U)) :
    ((w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) - δ * weibullP n w x U γ = 0 ∧
      (w : ℝ) / δ - weibullQ n w x U γ = 0) ↔
    (δ = weibullProfileDelta n w x U γ ∧ γ = weibullFixedPointGamma n w x U γ) := by
  have hQ := weibullQ_pos n hw hx hU.le γ
  rw [scoreDelta_eq_zero_iff n w x U γ hδ hQ]
  constructor
  · rintro ⟨hγ_eq, rfl⟩
    exact ⟨rfl, (scoreGamma_profile_eq_zero_iff_of_nonconst hw hx hU hxU hγ hnc).mp hγ_eq⟩
  · rintro ⟨rfl, hγ_fp⟩
    exact ⟨(scoreGamma_profile_eq_zero_iff_of_nonconst hw hx hU hxU hγ hnc).mpr hγ_fp, rfl⟩

/-- **Cauchy–Schwarz inequality for Weibull censored power sums**: for $x_i > 0$ and $U > 0$,
$P(\gamma)^2 \le Q(\gamma) R(\gamma)$. -/
theorem sq_weibullP_le_weibullQ_mul_weibullR (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 < U) (γ : ℝ) :
    weibullP n w x U γ ^ 2 ≤ weibullQ n w x U γ * weibullR n w x U γ := by
  set Q₀ : ℝ := ∑ i : Fin w, x i ^ γ
  set P₀ : ℝ := ∑ i : Fin w, x i ^ γ * Real.log (x i)
  set R₀ : ℝ := ∑ i : Fin w, x i ^ γ * (Real.log (x i)) ^ 2
  set c : ℝ := ((n - w : ℕ) : ℝ) * U ^ γ
  have hcs₀ : P₀ ^ 2 ≤ Q₀ * R₀ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w))
      (fun i ↦ Real.sqrt (x i ^ γ)) (fun i ↦ Real.sqrt (x i ^ γ) * Real.log (x i))
    have hL : ∑ i : Fin w, Real.sqrt (x i ^ γ) * (Real.sqrt (x i ^ γ) * Real.log (x i)) = P₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Real.rpow_pos_of_pos (hx i) γ).le]
    have hQ : ∑ i : Fin w, Real.sqrt (x i ^ γ) ^ 2 = Q₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Real.sq_sqrt (Real.rpow_pos_of_pos (hx i) γ).le
    have hR : ∑ i : Fin w, (Real.sqrt (x i ^ γ) * Real.log (x i)) ^ 2 = R₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Real.rpow_pos_of_pos (hx i) γ).le]
    rwa [hL, hQ, hR] at hcs
  have hrem_nn : 0 ≤ c * (R₀ - 2 * P₀ * Real.log U + Q₀ * (Real.log U) ^ 2) := by
    have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hU γ).le
    have hid : R₀ - 2 * P₀ * Real.log U + Q₀ * (Real.log U) ^ 2 =
        ∑ i : Fin w, x i ^ γ * (Real.log (x i) - Real.log U) ^ 2 := by
      have hterm : ∀ i : Fin w,
          x i ^ γ * (Real.log (x i) - Real.log U) ^ 2 =
            x i ^ γ * (Real.log (x i)) ^ 2 -
              (2 * Real.log U) * (x i ^ γ * Real.log (x i)) +
              (Real.log U) ^ 2 * x i ^ γ := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [P₀, Q₀, R₀]
      ring
    rw [hid]
    exact mul_nonneg hc_nn (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_pos_of_pos (hx i) γ).le (sq_nonneg _))
  have hdiff : weibullQ n w x U γ * weibullR n w x U γ - weibullP n w x U γ ^ 2 =
      (Q₀ * R₀ - P₀ ^ 2) + c * (R₀ - 2 * P₀ * Real.log U + Q₀ * (Real.log U) ^ 2) := by
    rw [weibullP_def, weibullQ_def, weibullR_def]
    dsimp [P₀, Q₀, R₀, c]
    ring
  linarith

private noncomputable def weibullProfileScore (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) : ℝ :=
  (w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) -
    weibullProfileDelta n w x U γ * weibullP n w x U γ

private lemma hasDerivAt_weibullProfileLogLikelihood {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (weibullProfileLogLikelihood n w x U) (weibullProfileScore n w x U γ) γ := by
  have hQ_fun : ∀ γ', 0 < weibullQ n w x U γ' := fun γ' ↦ weibullQ_pos n hw hx hU.le γ'
  have hfun : weibullProfileLogLikelihood n w x U =
      fun γ' ↦ (w : ℝ) * Real.log γ' + (w : ℝ) * Real.log (w : ℝ) -
        (w : ℝ) * Real.log (weibullQ n w x U γ') +
        (γ' - 1) * (∑ i : Fin w, Real.log (x i)) - (w : ℝ) := by
    ext γ'
    exact weibullProfileLogLikelihood_eq hw x U γ' (hQ_fun γ')
  rw [hfun]
  have h1 : HasDerivAt (fun γ' : ℝ ↦ (w : ℝ) * Real.log γ') ((w : ℝ) * γ⁻¹) γ :=
    (Real.hasDerivAt_log hγ.ne').const_mul (w : ℝ)
  have h2 : HasDerivAt (fun _ : ℝ ↦ (w : ℝ) * Real.log (w : ℝ)) 0 γ :=
    hasDerivAt_const _ _
  have h3 : HasDerivAt (fun γ' : ℝ ↦ (w : ℝ) * Real.log (weibullQ n w x U γ'))
      ((w : ℝ) * (weibullP n w x U γ / weibullQ n w x U γ)) γ :=
    ((hasDerivAt_weibullQ n w hx hU γ).log (hQ_fun γ).ne').const_mul (w : ℝ)
  have h4 : HasDerivAt (fun γ' : ℝ ↦ (γ' - 1) * ∑ i : Fin w, Real.log (x i))
      (1 * ∑ i : Fin w, Real.log (x i)) γ :=
    ((hasDerivAt_id γ).sub_const 1).mul_const _
  have h5 : HasDerivAt (fun _ : ℝ ↦ (w : ℝ)) 0 γ := hasDerivAt_const _ _
  convert (((h1.add h2).sub h3).add h4).sub h5 using 1
  rw [weibullProfileScore, weibullProfileDelta_def]
  ring

private lemma hasDerivAt_weibullProfileScore (n : ℕ) {w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (weibullProfileScore n w x U)
      (-((w : ℝ) / γ ^ 2) -
        (w : ℝ) * (weibullQ n w x U γ * weibullR n w x U γ - weibullP n w x U γ ^ 2) /
          weibullQ n w x U γ ^ 2) γ := by
  have hQ_pos := weibullQ_pos n hw hx hU.le γ
  have hfun : weibullProfileScore n w x U = fun γ' ↦
      (w : ℝ) * γ'⁻¹ + (∑ i : Fin w, Real.log (x i)) -
        (w : ℝ) * (weibullP n w x U γ' / weibullQ n w x U γ') := by
    ext γ'
    rw [weibullProfileScore, weibullProfileDelta_def]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun γ' : ℝ ↦ (w : ℝ) * γ'⁻¹) ((w : ℝ) * (-(γ ^ 2)⁻¹)) γ :=
    (hasDerivAt_inv hγ.ne').const_mul (w : ℝ)
  have h2 : HasDerivAt (fun _ : ℝ ↦ ∑ i : Fin w, Real.log (x i)) 0 γ := hasDerivAt_const _ _
  have h3 : HasDerivAt (fun γ' : ℝ ↦ (w : ℝ) * (weibullP n w x U γ' / weibullQ n w x U γ'))
      ((w : ℝ) * ((weibullR n w x U γ * weibullQ n w x U γ -
        weibullP n w x U γ * weibullP n w x U γ) / weibullQ n w x U γ ^ 2)) γ :=
    ((hasDerivAt_weibullP n w hx hU γ).div (hasDerivAt_weibullQ n w hx hU γ) hQ_pos.ne').const_mul
      (w : ℝ)
  convert (h1.add h2).sub h3 using 1
  ring

/-- **Strict anti-monotonicity of the profile score $\ell_{\mathrm{prof}}'(\gamma)$ on
$(0, \infty)$**. -/
theorem strictAntiOn_weibullProfileScore (n : ℕ) {w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) :
    StrictAntiOn (fun γ ↦ (w : ℝ) / γ + (∑ i : Fin w, Real.log (x i)) -
      weibullProfileDelta n w x U γ * weibullP n w x U γ) (Ioi (0 : ℝ)) := by
  change StrictAntiOn (weibullProfileScore n w x U) (Ioi (0 : ℝ))
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro γ hγ
    exact (hasDerivAt_weibullProfileScore n hw hx hU hγ).continuousAt.continuousWithinAt
  · intro γ hγ
    rw [interior_Ioi] at hγ
    have hhd := hasDerivAt_weibullProfileScore n hw hx hU hγ
    rw [hhd.deriv]
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    have h1 : -((w : ℝ) / γ ^ 2) < 0 := neg_neg_of_pos (div_pos hw_pos (sq_pos_of_ne_zero hγ.ne'))
    have h2 : 0 ≤ (w : ℝ) * (weibullQ n w x U γ * weibullR n w x U γ - weibullP n w x U γ ^ 2) /
        weibullQ n w x U γ ^ 2 := by
      have hdiff : 0 ≤ weibullQ n w x U γ * weibullR n w x U γ - weibullP n w x U γ ^ 2 :=
        sub_nonneg.mpr (sq_weibullP_le_weibullQ_mul_weibullR n w hx hU γ)
      exact div_nonneg (mul_nonneg hw_pos.le hdiff) (sq_nonneg _)
    linarith

/-- **Strict concavity of the Weibull profile log-likelihood on $(0, \infty)$**:
for $w > 0$, $x_i > 0$, and $U > 0$, $\gamma \mapsto \ell(\gamma, v(\gamma))$ is strictly concave
on $(0, \infty)$. -/
theorem strictConcaveOn_weibullProfileLogLikelihood {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (weibullProfileLogLikelihood n w x U) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro γ hγ
    exact (hasDerivAt_weibullProfileLogLikelihood hw hx hU hγ).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro γ₁ hγ₁ γ₂ hγ₂ hlt
    rw [(hasDerivAt_weibullProfileLogLikelihood hw hx hU hγ₁).deriv,
      (hasDerivAt_weibullProfileLogLikelihood hw hx hU hγ₂).deriv]
    exact strictAntiOn_weibullProfileScore n hw hx hU hγ₁ hγ₂ hlt

/-- **Uniqueness of the MLE critical point solving Eqs. (3)–(4)**:
at most one pair $(\gamma, \delta) \in (0, \infty)^2$ satisfies the joint score equations. -/
theorem mleScoreEquations_unique {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U)
    {γ₁ δ₁ γ₂ δ₂ : ℝ} (hγ₁ : 0 < γ₁) (hδ₁ : 0 < δ₁) (hγ₂ : 0 < γ₂) (hδ₂ : 0 < δ₂)
    (hs₁ : (w : ℝ) / γ₁ + (∑ i : Fin w, Real.log (x i)) - δ₁ * weibullP n w x U γ₁ = 0 ∧
      (w : ℝ) / δ₁ - weibullQ n w x U γ₁ = 0)
    (hs₂ : (w : ℝ) / γ₂ + (∑ i : Fin w, Real.log (x i)) - δ₂ * weibullP n w x U γ₂ = 0 ∧
      (w : ℝ) / δ₂ - weibullQ n w x U γ₂ = 0) :
    γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  have hQ₁ := weibullQ_pos n hw hx hU.le γ₁
  have hQ₂ := weibullQ_pos n hw hx hU.le γ₂
  have hδ₁_eq : δ₁ = weibullProfileDelta n w x U γ₁ :=
    (scoreDelta_eq_zero_iff n w x U γ₁ hδ₁ hQ₁).mp hs₁.2
  have hδ₂_eq : δ₂ = weibullProfileDelta n w x U γ₂ :=
    (scoreDelta_eq_zero_iff n w x U γ₂ hδ₂ hQ₂).mp hs₂.2
  have hscore₁ : weibullProfileScore n w x U γ₁ = 0 := by
    rw [weibullProfileScore, ← hδ₁_eq]; exact hs₁.1
  have hscore₂ : weibullProfileScore n w x U γ₂ = 0 := by
    rw [weibullProfileScore, ← hδ₂_eq]; exact hs₂.1
  have hγ_eq : γ₁ = γ₂ := by
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · have hlt_sc := strictAntiOn_weibullProfileScore n hw hx hU hγ₁ hγ₂ hlt
      exact absurd (hscore₁.trans hscore₂.symm) hlt_sc.ne'
    · rfl
    · have hlt_sc := strictAntiOn_weibullProfileScore n hw hx hU hγ₂ hγ₁ hgt
      exact absurd (hscore₂.trans hscore₁.symm) hlt_sc.ne'
  subst hγ_eq
  exact ⟨rfl, hδ₁_eq.trans hδ₂_eq.symm⟩

/-- **Strict global maximality of any critical point solving Eqs. (3)–(4)**:
if $(\gamma^*, \delta^*) \in (0, \infty)^2$ solves the joint score equations, then
$\ell(\gamma, \delta) < \ell(\gamma^*, \delta^*)$ for every $(\gamma, \delta) \in (0, \infty)^2$
distinct from $(\gamma^*, \delta^*)$. -/
theorem mleScoreEquations_strictGlobalMax {n w : ℕ} (hw : 0 < w)
    {x : Fin w → ℝ} (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 < U)
    {γStar δStar : ℝ} (hγStar : 0 < γStar) (hδStar : 0 < δStar)
    (hs : (w : ℝ) / γStar + (∑ i : Fin w, Real.log (x i)) -
        δStar * weibullP n w x U γStar = 0 ∧
      (w : ℝ) / δStar - weibullQ n w x U γStar = 0)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hne : γ ≠ γStar ∨ δ ≠ δStar) :
    weibullCensoredLogLikelihood n w x U γ δ <
      weibullCensoredLogLikelihood n w x U γStar δStar := by
  have hQStar := weibullQ_pos n hw hx hU.le γStar
  have hQ := weibullQ_pos n hw hx hU.le γ
  have hδStar_eq : δStar = weibullProfileDelta n w x U γStar :=
    (scoreDelta_eq_zero_iff n w x U γStar hδStar hQStar).mp hs.2
  have hscoreStar : weibullProfileScore n w x U γStar = 0 := by
    rw [weibullProfileScore, ← hδStar_eq]; exact hs.1
  have hprofStar : weibullProfileLogLikelihood n w x U γStar =
      weibullCensoredLogLikelihood n w x U γStar δStar := by
    rw [weibullProfileLogLikelihood_def, hδStar_eq]
  have hle_prof := weibullCensoredLogLikelihood_le_profileDelta hw x U γ hδ hQ
  by_cases hγ_eq : γ = γStar
  · subst hγ_eq
    have hδ_ne : δ ≠ δStar := hne.resolve_left (fun h ↦ h rfl)
    have hne_eq : weibullCensoredLogLikelihood n w x U γ δ ≠
        weibullProfileLogLikelihood n w x U γ := by
      intro heq
      rw [weibullCensoredLogLikelihood_eq_profileDelta_iff hw x U γ hδ hQStar] at heq
      exact hδ_ne (heq.trans hδStar_eq.symm)
    rw [← hprofStar]
    exact lt_of_le_of_ne hle_prof hne_eq
  · have hprof_lt : weibullProfileLogLikelihood n w x U γ <
        weibullProfileLogLikelihood n w x U γStar := by
      rcases lt_or_gt_of_ne hγ_eq with hlt | hgt
      · have hcont : ContinuousOn (weibullProfileLogLikelihood n w x U) (Icc γ γStar) := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hγ ht.1
          exact (hasDerivAt_weibullProfileLogLikelihood hw hx hU
            ht_pos).continuousAt.continuousWithinAt
        have hderiv : ∀ t ∈ Ioo γ γStar,
            HasDerivAt (weibullProfileLogLikelihood n w x U) (weibullProfileScore n w x U t) t :=
          fun t ht ↦ hasDerivAt_weibullProfileLogLikelihood hw hx hU (lt_trans hγ ht.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (weibullProfileLogLikelihood n w x U)
          (weibullProfileScore n w x U) hlt hcont hderiv
        have hc_pos : 0 < c := lt_trans hγ hc.1
        have hsc_pos : 0 < weibullProfileScore n w x U c := by
          rw [← hscoreStar]
          exact strictAntiOn_weibullProfileScore n hw hx hU hc_pos hγStar hc.2
        have hnum : (weibullProfileLogLikelihood n w x U γStar -
            weibullProfileLogLikelihood n w x U γ) =
            weibullProfileScore n w x U c * (γStar - γ) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        nlinarith [sub_pos.mpr hlt]
      · have hcont : ContinuousOn (weibullProfileLogLikelihood n w x U) (Icc γStar γ) := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hγStar ht.1
          exact (hasDerivAt_weibullProfileLogLikelihood hw hx hU
            ht_pos).continuousAt.continuousWithinAt
        have hderiv : ∀ t ∈ Ioo γStar γ,
            HasDerivAt (weibullProfileLogLikelihood n w x U) (weibullProfileScore n w x U t) t :=
          fun t ht ↦ hasDerivAt_weibullProfileLogLikelihood hw hx hU (lt_trans hγStar ht.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (weibullProfileLogLikelihood n w x U)
          (weibullProfileScore n w x U) hgt hcont hderiv
        have hc_pos : 0 < c := lt_trans hγStar hc.1
        have hsc_neg : weibullProfileScore n w x U c < 0 := by
          rw [← hscoreStar]
          exact strictAntiOn_weibullProfileScore n hw hx hU hγStar hc_pos hc.1
        have hnum : (weibullProfileLogLikelihood n w x U γ -
            weibullProfileLogLikelihood n w x U γStar) =
            weibullProfileScore n w x U c * (γ - γStar) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        nlinarith [sub_pos.mpr hgt]
    linarith [hle_prof, hprof_lt, hprofStar]

end ProfileLikelihood

end Papers.arxiv_2308_11660
