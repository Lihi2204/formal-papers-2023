module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2308_11265.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Probability.Independence.Integration

/-!
# Order and Period Identification, Validation, and Yule–Walker Estimation

This module formalizes the model identification, goodness-of-fit validation, simulation study
specifications, and modified errors-in-variables Yule–Walker estimation algorithm for the
finite-variance noise-corrupted periodic autoregressive model ($\mathrm{PAR}(p)$ with additive
noise).

## Main declarations

- `Papers.arxiv_2308_11265.generalBIC`, `Papers.arxiv_2308_11265.parResidualBIC`,
  `Papers.arxiv_2308_11265.parGaussianResidualBIC`, `Papers.arxiv_2308_11265.isOptimalOrder`,
  `Papers.arxiv_2308_11265.isOptimalOrderPeriod`: Bayesian information criterion for
  $T$-dimensional block residuals and optimal $(p^*, T^*)$ selection.
- `Papers.arxiv_2308_11265.empiricalBlockCharFun`, `Papers.arxiv_2308_11265.cfDistanceStat`,
  `Papers.arxiv_2308_11265.cfTestGrid2D`, `Papers.arxiv_2308_11265.bootstrapPValue`,
  `Papers.arxiv_2308_11265.rejectNullHypothesis`: empirical characteristic function
  goodness-of-fit
  statistic and parametric bootstrap hypothesis test.
- `Papers.arxiv_2308_11265.signalToNoiseRatio`, `Papers.arxiv_2308_11265.simPhi1`,
  `Papers.arxiv_2308_11265.simPhi2`, `Papers.arxiv_2308_11265.simPhi3`: signal-to-noise ratio
  and Monte Carlo benchmark parameter matrices for $T = 4$ and $p \in \{1, 2, 3\}$.
- `Papers.arxiv_2308_11265.periodicAutocov`, `Papers.arxiv_2308_11265.lowOrderYWMatrix`,
  `Papers.arxiv_2308_11265.lowOrderYWVec`, `Papers.arxiv_2308_11265.highOrderYWMatrix`,
  `Papers.arxiv_2308_11265.highOrderYWVec`, `Papers.arxiv_2308_11265.empPeriodicAutocov`,
  `Papers.arxiv_2308_11265.empAugCovMatrix`, `Papers.arxiv_2308_11265.hoywStageCost`,
  `Papers.arxiv_2308_11265.hoywTotalCost`, `Papers.arxiv_2308_11265.estPhiVec`,
  `Papers.arxiv_2308_11265.estInnovVarAt`, `Papers.arxiv_2308_11265.estInnovVar`: population
  and empirical low-order and high-order Yule–Walker equations and modified errors-in-variables
  estimators.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 3, Eqs. (9)–(10): `generalBIC`, `parResidualBIC`,
  `parResidualBIC_eq_generalBIC`, `parGaussianResidualBIC`, `isOptimalOrder`,
  `exists_isOptimalOrder`, `isOptimalOrderPeriod`, and `exists_isOptimalOrderPeriod`.
- Section 4, Eq. (14): `empiricalBlockCharFun`,
  `empiricalBlockCharFun_zero`, `norm_empiricalBlockCharFun_le_one`, `cfDistanceStat`,
  `cfDistanceStat_nonneg`, `le_cfDistanceStat`, `bootstrapPValue`, `bootstrapPValue_nonneg`,
  `bootstrapPValue_le_one`, and `rejectNullHypothesis`.
- Section 5, Eqs. (15)–(16): `simPhi1`, `simPhi2`, `simPhi3`,
  `periodicCoeffFromMatrix`, `isPeriodicCoeff_periodicCoeffFromMatrix`, `signalToNoiseRatio`,
  `signalToNoiseRatio_nonneg`, `IsNoiseCorruptedPAR.signalToNoiseRatio_eq`,
  `IsNoiseCorruptedPAR.signalToNoiseRatio_add_period`, `cfTestGrid2D`, and `zero_mem_cfTestGrid2D`.
- Appendix D, Eqs. (D.1)–(D.13) and Algorithm 1: `periodicAutocov`,
  `periodicAutocov_eq_covariance`, `IsPeriodicallyCorrelated.periodicAutocov_add_zsmul`,
  `lowOrderYWMatrix`, `lowOrderYWVec`, `parCoeffVec`, `highOrderYWMatrix`, `highOrderYWVec`,
  `IsNoiseCorruptedPAR.lowOrderYW_eq`, `IsNoiseCorruptedPAR.highOrderYW_eq`,
  `IsNoiseCorruptedPAR.innovVar_eq_autocov_sub`, `empPeriodicAutocov`, `empPeriodicAutocov_symm`,
  `empLowOrderYWMatrix`, `empLowOrderYWVec`, `empHighOrderYWMatrix`, `empHighOrderYWVec`,
  `empAugCovMatrix`, `empAugCovMatrix_isSymm`, `augCovMinEigBound`, `hoywStageCost`,
  `hoywTotalCost`, `isOptimalNoiseVarEst`, `estPhiVec`, `estInnovVarAt`, and `estInnovVar`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Bayesian Information Criterion for Order and Period Selection -/

section BICSelection

/-- General Bayesian information criterion $\mathrm{BIC} = -2\log(\mathcal{L}) + \log(N) K$ for
log-likelihood `logLik`, sample size `N`, and parameter count `K`. -/
noncomputable def generalBIC (logLik : ℝ) (N K : ℕ) : ℝ :=
  -2 * logLik + Real.log (N : ℝ) * (K : ℝ)

/-- Evaluation lemma for `generalBIC`. -/
@[simp, grind =]
lemma generalBIC_apply (logLik : ℝ) (N K : ℕ) :
    generalBIC logLik N K = -2 * logLik + Real.log (N : ℝ) * (K : ℝ) := by
  rw [generalBIC]

/-- Block-residual Bayesian information criterion
$\mathrm{BIC}(p^*, T) = -2\sum_{n=1}^{N-1} \log(f_{\mathbf{R}_n}(\mathbf{r}_n)) +
\log(NT)(Tp^* + 2)$
evaluated on $T$-dimensional residual blocks $\mathbf{r}_1, \dots, \mathbf{r}_{N-1}$. -/
noncomputable def parResidualBIC (pStar T N : ℕ) (fR : EuclideanSpace ℝ (Fin T) → ℝ)
    (r : ℤ → EuclideanSpace ℝ (Fin T)) : ℝ :=
  -2 * (∑ n ∈ Finset.Icc 1 (N - 1), Real.log (fR (r (n : ℤ)))) +
    Real.log ((N * T : ℕ) : ℝ) * ((T * pStar + 2 : ℕ) : ℝ)

/-- The block-residual BIC formula specializes `generalBIC` with log-likelihood
$\sum_{n=1}^{N-1} \log f_{\mathbf{R}_n}(\mathbf{r}_n)$, observation count $NT$, and parameter
count $Tp^* + 2$. -/
theorem parResidualBIC_eq_generalBIC (pStar T N : ℕ) (fR : EuclideanSpace ℝ (Fin T) → ℝ)
    (r : ℤ → EuclideanSpace ℝ (Fin T)) :
    parResidualBIC pStar T N fR r =
      generalBIC (∑ n ∈ Finset.Icc 1 (N - 1), Real.log (fR (r (n : ℤ))))
        (N * T) (T * pStar + 2) := by
  rw [parResidualBIC, generalBIC]

/-- Gaussian block-residual BIC criterion using the zero-mean multivariate Gaussian density with
residual covariance matrix $\mathbf{\Gamma}^R = \sigma_\xi^2 \mathbf{I}_T + \sigma_Z^2
\mathbf{A}'\mathbf{A}$. -/
noncomputable def parGaussianResidualBIC (pStar T N : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ)
    (r : ℤ → EuclideanSpace ℝ (Fin T)) : ℝ :=
  parResidualBIC pStar T N
    (TauCeti.Probability.multivariateGaussianPDFReal 0
      (residualCovMatrix pStar T φ σξSq σZSq)) r

/-- Optimality predicate for order selection with known period $T$: $p^*_{\mathrm{opt}} \in
\{1, \dots, p_{\max}\}$ minimizes the criterion `bic` over $\{1, \dots, p_{\max}\}$. -/
def isOptimalOrder (pMax pOpt : ℕ) (bic : ℕ → ℝ) : Prop :=
  pOpt ∈ Finset.Icc 1 pMax ∧ ∀ pStar ∈ Finset.Icc 1 pMax, bic pOpt ≤ bic pStar

/-- Whenever $1 \le p_{\max}$, there exists at least one optimal order $p^*_{\mathrm{opt}} \in
\{1, \dots, p_{\max}\}$ minimizing `bic`. -/
theorem exists_isOptimalOrder {pMax : ℕ} (hpMax : 1 ≤ pMax) (bic : ℕ → ℝ) :
    ∃ pOpt, isOptimalOrder pMax pOpt bic := by
  obtain ⟨pOpt, hpOpt, hmin⟩ :=
    Finset.exists_min_image (Finset.Icc 1 pMax) bic (Finset.nonempty_Icc.mpr hpMax)
  exact ⟨pOpt, hpOpt, hmin⟩

/-- Optimality predicate for simultaneous order and period selection: $(p^*_{\mathrm{opt}},
T^*_{\mathrm{opt}})$ with $1 \le p^* \le p_{\max}$, $1 \le T^* \le T_{\max}$, and $p^* < T^*$
minimizes the criterion `bic`. -/
def isOptimalOrderPeriod (pMax TMax pOpt TOpt : ℕ) (bic : ℕ → ℕ → ℝ) : Prop :=
  pOpt ∈ Finset.Icc 1 pMax ∧
    TOpt ∈ Finset.Icc 1 TMax ∧
    pOpt < TOpt ∧
    ∀ pStar ∈ Finset.Icc 1 pMax, ∀ TStar ∈ Finset.Icc 1 TMax,
      pStar < TStar → bic pOpt TOpt ≤ bic pStar TStar

/-- Whenever $1 \le p_{\max}$ and $2 \le T_{\max}$, there exists an optimal pair
$(p^*_{\mathrm{opt}}, T^*_{\mathrm{opt}})$ with $p^*_{\mathrm{opt}} < T^*_{\mathrm{opt}}$
minimizing `bic`. -/
theorem exists_isOptimalOrderPeriod {pMax TMax : ℕ} (hpMax : 1 ≤ pMax) (hTMax : 2 ≤ TMax)
    (bic : ℕ → ℕ → ℝ) :
    ∃ pOpt TOpt, isOptimalOrderPeriod pMax TMax pOpt TOpt bic := by
  let cand : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 pMax ×ˢ Finset.Icc 1 TMax).filter fun pT ↦ pT.1 < pT.2
  have hmem12 : (1, 2) ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  obtain ⟨⟨pOpt, TOpt⟩, hpT, hmin⟩ :=
    Finset.exists_min_image cand (fun pT ↦ bic pT.1 pT.2) ⟨(1, 2), hmem12⟩
  simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpT
  refine ⟨pOpt, TOpt, Finset.mem_Icc.mpr hpT.1.1, Finset.mem_Icc.mpr hpT.1.2, hpT.2, ?_⟩
  intro pStar hpStar TStar hTStar hlt
  refine hmin (pStar, TStar) ?_
  simp only [cand, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hpStar, hTStar⟩, hlt⟩

end BICSelection

/-! ### Empirical Characteristic Function Validation and Bootstrap Test -/

section ResidualValidation

/-- Empirical characteristic function
$\hat{\Phi}_{\mathbf{R}}(\mathbf{t}) = \frac{1}{N-1} \sum_{n=1}^{N-1}
\exp(i \langle \mathbf{r}_n, \mathbf{t} \rangle)$ of $T$-dimensional residual blocks. -/
noncomputable def empiricalBlockCharFun (T N : ℕ) (r : ℤ → EuclideanSpace ℝ (Fin T))
    (t : EuclideanSpace ℝ (Fin T)) : ℂ :=
  ((N - 1 : ℕ) : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc 1 (N - 1), Complex.exp ((inner ℝ (r (n : ℤ)) t : ℂ) * Complex.I)

/-- At the origin $\mathbf{t} = 0$, the empirical characteristic function equals $1$ whenever
$2 \le N$. -/
theorem empiricalBlockCharFun_zero (T : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (r : ℤ → EuclideanSpace ℝ (Fin T)) :
    empiricalBlockCharFun T N r 0 = 1 := by
  rw [empiricalBlockCharFun]
  have hsum :
      (∑ n ∈ Finset.Icc 1 (N - 1),
        Complex.exp ((inner ℝ (r (n : ℤ)) (0 : EuclideanSpace ℝ (Fin T)) : ℂ) * Complex.I)) =
      ((N - 1 : ℕ) : ℂ) := by
    simp
  have hne : ((N - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  rw [hsum, inv_mul_cancel₀ hne]

/-- The modulus of the empirical characteristic function is bounded above by $1$. -/
theorem norm_empiricalBlockCharFun_le_one (T N : ℕ) (r : ℤ → EuclideanSpace ℝ (Fin T))
    (t : EuclideanSpace ℝ (Fin T)) :
    ‖empiricalBlockCharFun T N r t‖ ≤ 1 := by
  rw [empiricalBlockCharFun, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hN : N - 1 = 0
  · simp [hN]
  · have hsum :
        ‖∑ n ∈ Finset.Icc 1 (N - 1), Complex.exp ((inner ℝ (r (n : ℤ)) t : ℂ) * Complex.I)‖ ≤
          ((N - 1 : ℕ) : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 (N - 1), Complex.exp ((inner ℝ (r (n : ℤ)) t : ℂ) * Complex.I)‖ ≤
            ∑ n ∈ Finset.Icc 1 (N - 1),
              ‖Complex.exp ((inner ℝ (r (n : ℤ)) t : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Complex.norm_exp_ofReal_mul_I _
        _ = ((N - 1 : ℕ) : ℝ) := by simp
    have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc
      (((N - 1 : ℕ) : ℝ))⁻¹ *
          ‖∑ n ∈ Finset.Icc 1 (N - 1), Complex.exp ((inner ℝ (r (n : ℤ)) t : ℂ) * Complex.I)‖ ≤
        (((N - 1 : ℕ) : ℝ))⁻¹ * ((N - 1 : ℕ) : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Sup-norm characteristic function discrepancy statistic
$D(S) = \max_{\mathbf{t} \in S} \|\hat{\Phi}_{\mathbf{R}}(\mathbf{t}) -
\Phi_{\mathbf{R}}(\mathbf{t})\|$ over a finite evaluation grid $S$ (defaulting to $0$ on the
empty grid). -/
noncomputable def cfDistanceStat {T : ℕ} (S : Finset (EuclideanSpace ℝ (Fin T)))
    (empCF theoCF : EuclideanSpace ℝ (Fin T) → ℂ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun t ↦ ‖empCF t - theoCF t‖ else 0

/-- The characteristic function discrepancy statistic `cfDistanceStat` is always nonnegative. -/
theorem cfDistanceStat_nonneg {T : ℕ} (S : Finset (EuclideanSpace ℝ (Fin T)))
    (empCF theoCF : EuclideanSpace ℝ (Fin T) → ℂ) :
    0 ≤ cfDistanceStat S empCF theoCF := by
  rw [cfDistanceStat]
  split_ifs with hS
  · obtain ⟨t₀, ht₀⟩ := hS
    exact (norm_nonneg (empCF t₀ - theoCF t₀)).trans
      (Finset.le_sup' (fun u ↦ ‖empCF u - theoCF u‖) ht₀)
  · exact le_refl 0

/-- Pointwise bound: for every grid point $\mathbf{t} \in S$,
$\|\hat{\Phi}_{\mathbf{R}}(\mathbf{t}) - \Phi_{\mathbf{R}}(\mathbf{t})\| \le D(S)$. -/
theorem le_cfDistanceStat {T : ℕ} {S : Finset (EuclideanSpace ℝ (Fin T))}
    (empCF theoCF : EuclideanSpace ℝ (Fin T) → ℂ) {t : EuclideanSpace ℝ (Fin T)} (ht : t ∈ S) :
    ‖empCF t - theoCF t‖ ≤ cfDistanceStat S empCF theoCF := by
  have hS : S.Nonempty := ⟨t, ht⟩
  simp only [cfDistanceStat, hS, ↓reduceDIte]
  exact Finset.le_sup' (fun u ↦ ‖empCF u - theoCF u‖) ht

/-- Parametric bootstrap $p$-value equal to the fraction of simulated statistics $D_1, \dots, D_M$
strictly exceeding the observed statistic $D$. -/
noncomputable def bootstrapPValue (M : ℕ) (D : ℝ) (Dsim : Fin M → ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin M ↦ D < Dsim i).card : ℝ) / (M : ℝ)

/-- Hypothesis rejection rule: reject $H_0$ at significance level $\alpha$ when the bootstrap
$p$-value is strictly less than $\alpha$. -/
def rejectNullHypothesis (M : ℕ) (D : ℝ) (Dsim : Fin M → ℝ) (α : ℝ) : Prop :=
  bootstrapPValue M D Dsim < α

/-- The bootstrap $p$-value is always nonnegative. -/
theorem bootstrapPValue_nonneg (M : ℕ) (D : ℝ) (Dsim : Fin M → ℝ) :
    0 ≤ bootstrapPValue M D Dsim := by
  rw [bootstrapPValue]
  positivity

/-- The bootstrap $p$-value never exceeds $1$. -/
theorem bootstrapPValue_le_one (M : ℕ) (D : ℝ) (Dsim : Fin M → ℝ) :
    bootstrapPValue M D Dsim ≤ 1 := by
  rw [bootstrapPValue]
  by_cases hM : M = 0
  · simp [hM]
  · have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [div_le_one hpos]
    have hcard : (Finset.univ.filter fun i : Fin M ↦ D < Dsim i).card ≤ M :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard

end ResidualValidation

/-! ### Simulation Study Specifications and Signal-to-Noise Ratio -/

section SimulationStudy

/-- Signal-to-noise ratio $\mathrm{SNR}(t) = \mathrm{Var}(X_t) / \mathrm{Var}(Z_t)$ at time
$t \in \mathbb{Z}$. -/
noncomputable def signalToNoiseRatio {Ω : Type*} [MeasurableSpace Ω] (X Z : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) : ℝ :=
  Var[X t; P] / Var[Z t; P]

/-- Signal-to-noise ratio is always nonnegative. -/
theorem signalToNoiseRatio_nonneg {Ω : Type*} [MeasurableSpace Ω] (X Z : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) :
    0 ≤ signalToNoiseRatio X Z P t := by
  rw [signalToNoiseRatio]
  exact div_nonneg (variance_nonneg _ _) (variance_nonneg _ _)

/-- In a noise-corrupted $\mathrm{PAR}(p)$ model, $\mathrm{SNR}(t) = \mathrm{Var}(X_t) /
\sigma_Z^2$. -/
theorem IsNoiseCorruptedPAR.signalToNoiseRatio_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) :
    signalToNoiseRatio X Z P t = Var[X t; P] / σZSq := by
  rw [signalToNoiseRatio, h.noise_iid.variance_eq t]

/-- When the underlying pure $\mathrm{PAR}(p)$ process $X$ is periodically correlated with period
$T$, the signal-to-noise ratio $\mathrm{SNR}(t)$ is $T$-periodic. -/
theorem IsNoiseCorruptedPAR.signalToNoiseRatio_add_period {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hX : IsPeriodicallyCorrelated T X P)
    (t : ℤ) :
    signalToNoiseRatio X Z P (t + (T : ℤ)) = signalToNoiseRatio X Z P t := by
  rw [h.signalToNoiseRatio_eq (t + (T : ℤ)), h.signalToNoiseRatio_eq t]
  have hvar : Var[X (t + (T : ℤ)); P] = Var[X t; P] := by
    rw [← covariance_self (h.par.memLp (t + (T : ℤ))).aemeasurable,
      ← covariance_self (h.par.memLp t).aemeasurable]
    simpa only [add_zero] using hX.2.2 t 0
  rw [hvar]

/-- Simulation benchmark $4 \times 1$ parameter matrix $\Phi^{(1)}$ ($T = 4, p = 1$). -/
def simPhi1 : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun v _ ↦ match v.val with
    | 0 => -0.1208 | 1 => -0.5773 | 2 => -0.0362 | _ => -0.3254

/-- Simulation benchmark $4 \times 2$ parameter matrix $\Phi^{(2)}$ ($T = 4, p = 2$). -/
def simPhi2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun v i ↦ match v.val, i.val with
    | 0, 0 => -0.1208 | 0, _ => -0.0878
    | 1, 0 => -0.5773 | 1, _ => -0.9798
    | 2, 0 => -0.0362 | 2, _ => 0.9196
    | _, 0 => -0.3254 | _, _ => -0.5802

/-- Simulation benchmark $4 \times 3$ parameter matrix $\Phi^{(3)}$ ($T = 4, p = 3$). -/
def simPhi3 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun v i ↦ match v.val, i.val with
    | 0, 0 => -0.1208 | 0, 1 => -0.0878 | 0, _ => 0.6605
    | 1, 0 => -0.5773 | 1, 1 => -0.9798 | 1, _ => -0.6826
    | 2, 0 => -0.0362 | 2, 1 => 0.9196  | 2, _ => 0.6555
    | _, 0 => -0.3254 | _, 1 => -0.5802 | _, _ => -0.5313

/-- Periodically extends a $T \times p$ parameter table (indexed $1$-based on $\{1, \dots, T\}
\times \{1, \dots, p\}$) to a function $\phi_j(t)$ for $j \in \mathbb{N}$ and $t \in \mathbb{Z}$. -/
def periodicCoeffFromMatrix {T p : ℕ} (hT : 0 < T) (M : Matrix (Fin T) (Fin p) ℝ) (j : ℕ)
    (t : ℤ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ p then
    M ⟨(t - 1).natMod T, Int.natMod_lt hT.ne'⟩ ⟨j - 1, by omega⟩
  else 0

/-- Any coefficient family constructed from a $T \times p$ table via `periodicCoeffFromMatrix` is
$T$-periodic. -/
theorem isPeriodicCoeff_periodicCoeffFromMatrix {T p : ℕ} (hT : 0 < T)
    (M : Matrix (Fin T) (Fin p) ℝ) :
    IsPeriodicCoeff T p (periodicCoeffFromMatrix hT M) := by
  intro j hj t
  have hj' : 1 ≤ j ∧ j ≤ p := Finset.mem_Icc.mp hj
  simp only [periodicCoeffFromMatrix, hj', and_self, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Int.natMod, Int.natMod]
  have heq : t + (T : ℤ) - 1 = (t - 1) + (T : ℤ) := by ring
  rw [heq, Int.add_emod_right]

/-- Bivariate square evaluation grid $[-10, 10]^2$ with step size $0.01$ ($2001 \times 2001$
points) used for the characteristic function test statistic in Section 5.2. -/
noncomputable def cfTestGrid2D : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.Icc (-1000 : ℤ) 1000 ×ˢ Finset.Icc (-1000 : ℤ) 1000).image fun ij ↦
    WithLp.toLp 2 fun k : Fin 2 ↦
      if k = 0 then (0.01 : ℝ) * (ij.1 : ℝ)
      else (0.01 : ℝ) * (ij.2 : ℝ)

/-- The origin $(0, 0)$ lies in `cfTestGrid2D` (corresponding to grid indices $(0, 0)$). -/
theorem zero_mem_cfTestGrid2D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cfTestGrid2D := by
  rw [cfTestGrid2D, Finset.mem_image]
  refine ⟨(0, 0), by simp, ?_⟩
  ext k
  fin_cases k <;> norm_num

attribute [irreducible] cfTestGrid2D

end SimulationStudy

/-! ### Modified Errors-in-Variables Yule–Walker Equations and Estimators -/

section YuleWalkerEstimation

/-- Periodic autocovariance function $\gamma^Y(w, k) = \mathbb{E}[Y_w Y_{w-k}]$ at phase
$w \in \mathbb{Z}$ and lag $k \in \mathbb{Z}$. -/
noncomputable def periodicAutocov {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) (w k : ℤ) : ℝ :=
  ∫ ω, Y w ω * Y (w - k) ω ∂P

/-- For a centered square-integrable process, `periodicAutocov Y P w k` equals
$\mathrm{Cov}(Y_w, Y_{w-k})$. -/
theorem periodicAutocov_eq_covariance {Ω : Type*} [MeasurableSpace Ω] {Y : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmem : ∀ t : ℤ, MemLp (Y t) 2 P)
    (hzero : ∀ t : ℤ, ∫ ω, Y t ω ∂P = 0) (w k : ℤ) :
    periodicAutocov Y P w k = cov[Y w, Y (w - k); P] := by
  rw [periodicAutocov, covariance_eq_sub (hmem w) (hmem (w - k)), hzero w, zero_mul, sub_zero]
  simp only [Pi.mul_apply]

/-- For a zero-mean periodically correlated process with period $T$, `periodicAutocov` is
invariant under phase shifts $w \mapsto w + n T$ for all $n \in \mathbb{Z}$. -/
theorem IsPeriodicallyCorrelated.periodicAutocov_add_zsmul {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Y : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : IsPeriodicallyCorrelated T Y P) (hzero : ∀ t : ℤ, ∫ ω, Y t ω ∂P = 0) (w k n : ℤ) :
    periodicAutocov Y P (w + n * (T : ℤ)) k = periodicAutocov Y P w k := by
  rw [periodicAutocov_eq_covariance hY.1 hzero, periodicAutocov_eq_covariance hY.1 hzero]
  have hsub : w + n * (T : ℤ) - k = (w - k) + n * (T : ℤ) := by ring
  rw [hsub]
  exact hY.cov_add_zsmul w (w - k) n

/-- Population low-order Yule–Walker $p \times p$ matrix $\mathbf{\Gamma}^Y_v$ with
$(i, j)$-entry $\gamma^Y(v - (i + 1), j - i)$. -/
noncomputable def lowOrderYWMatrix (p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) (v : ℤ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ periodicAutocov Y P (v - ((i : ℤ) + 1)) ((j : ℤ) - (i : ℤ))

/-- Population low-order Yule–Walker right-hand side vector
$\mathbf{\gamma}^Y_v = [\gamma^Y(v, 1), \dots, \gamma^Y(v, p)]'$. -/
noncomputable def lowOrderYWVec (p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) (v : ℤ) : Fin p → ℝ :=
  fun i ↦ periodicAutocov Y P v ((i : ℤ) + 1)

/-- Autoregressive parameter vector $\mathbf{\Phi}_v = [\phi_1(v), \dots, \phi_p(v)]'$ at phase
$v \in \mathbb{Z}$. -/
def parCoeffVec (p : ℕ) (φ : ℕ → ℤ → ℝ) (v : ℤ) : Fin p → ℝ :=
  fun i ↦ φ (i.val + 1) v

/-- Population high-order Yule–Walker $s \times p$ matrix ${}_s\tilde{\mathbf{\Gamma}}^Y_v$ with
$(i, j)$-entry $\gamma^Y(v - (j + 1), p + i - j)$. -/
noncomputable def highOrderYWMatrix (p s : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) (v : ℤ) : Matrix (Fin s) (Fin p) ℝ :=
  Matrix.of fun i j ↦ periodicAutocov Y P (v - ((j : ℤ) + 1)) ((p : ℤ) + (i : ℤ) - (j : ℤ))

/-- Population high-order Yule–Walker right-hand side vector
${}_s\tilde{\mathbf{\gamma}}^Y_v = [\gamma^Y(v, p + 1), \dots, \gamma^Y(v, p + s)]'$. -/
noncomputable def highOrderYWVec (p s : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) (v : ℤ) : Fin s → ℝ :=
  fun i ↦ periodicAutocov Y P v ((p : ℤ) + (i : ℤ) + 1)

private lemma integrable_sum_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hsum : (fun ω ↦ ∑ j ∈ insert x s, f j ω) = fun ω ↦ f x ω + ∑ j ∈ s, f j ω := by
      ext ω; exact Finset.sum_insert hx
    rw [hsum]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ j ∈ s, Integrable (f j) P) :
    ∫ ω, (∑ j ∈ s, f j ω) ∂P = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hsum : (fun ω ↦ ∑ j ∈ insert x s, f j ω) = fun ω ↦ f x ω + ∑ j ∈ s, f j ω := by
      ext ω; exact Finset.sum_insert hx
    rw [hsum, integral_add (hf x (Finset.mem_insert_self x s))
      (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hx, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sum_Icc_one_eq_univ (p : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 p, g j = ∑ j : Fin p, g (j.val + 1) := by
  have hIcc : Finset.Icc 1 p = (Finset.range p).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨m, hm, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ hab ↦ by omega), ← Fin.sum_univ_eq_sum_range]

private lemma periodicAutocov_diff_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hXZ : ∀ t s : ℤ, ∫ ω, X t ω * Z s ω ∂P = 0) (v a b : ℤ) :
    periodicAutocov Y P (v - a) (b - a) =
      (∫ ω, X (v - a) ω * X (v - b) ω ∂P) + (∫ ω, Z (v - a) ω * Z (v - b) ω ∂P) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [periodicAutocov, show v - a - (b - a) = v - b by ring]
  have hexpand :
      (fun ω ↦ Y (v - a) ω * Y (v - b) ω) =
        fun ω ↦ X (v - a) ω * X (v - b) ω + X (v - a) ω * Z (v - b) ω +
          Z (v - a) ω * X (v - b) ω + Z (v - a) ω * Z (v - b) ω := by
    ext ω; rw [h.add_eq (v - a) ω, h.add_eq (v - b) ω]; ring
  have hXX : Integrable (fun ω ↦ X (v - a) ω * X (v - b) ω) P :=
    (h.par.memLp (v - a)).integrable_mul (h.par.memLp (v - b))
  have hXZ1 : Integrable (fun ω ↦ X (v - a) ω * Z (v - b) ω) P :=
    (h.par.memLp (v - a)).integrable_mul (h.noise_iid.memLp (v - b))
  have hZX1 : Integrable (fun ω ↦ Z (v - a) ω * X (v - b) ω) P :=
    (h.noise_iid.memLp (v - a)).integrable_mul (h.par.memLp (v - b))
  have hZZ : Integrable (fun ω ↦ Z (v - a) ω * Z (v - b) ω) P :=
    (h.noise_iid.memLp (v - a)).integrable_mul (h.noise_iid.memLp (v - b))
  have h12 : Integrable (fun ω ↦ X (v - a) ω * X (v - b) ω + X (v - a) ω * Z (v - b) ω) P :=
    hXX.add hXZ1
  have h123 : Integrable (fun ω ↦ X (v - a) ω * X (v - b) ω + X (v - a) ω * Z (v - b) ω +
      Z (v - a) ω * X (v - b) ω) P := h12.add hZX1
  have hZX_zero : ∫ ω, Z (v - a) ω * X (v - b) ω ∂P = 0 := by
    simpa [mul_comm] using hXZ (v - b) (v - a)
  rw [hexpand, integral_add h123 hZZ, integral_add h12 hZX1, integral_add hXX hXZ1,
    hXZ (v - a) (v - b), hZX_zero]
  ring

private lemma expectation_X_mul_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (v : ℤ)
    {W : Ω → ℝ} (hW : MemLp W 2 P) :
    (∫ ω, X v ω * W ω ∂P) =
      (∫ ω, ξ v ω * W ω ∂P) +
        ∑ j ∈ Finset.Icc 1 p, φ j v * ∫ ω, X (v - (j : ℤ)) ω * W ω ∂P := by
  have hX_rec :
      (fun ω ↦ X v ω * W ω) =
        fun ω ↦ ξ v ω * W ω + ∑ j ∈ Finset.Icc 1 p, φ j v * (X (v - (j : ℤ)) ω * W ω) := by
    ext ω
    have heq := h.par.eq v ω
    have hXv : X v ω = ξ v ω + ∑ j ∈ Finset.Icc 1 p, φ j v * X (v - (j : ℤ)) ω := by linarith
    rw [hXv, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hξW : Integrable (fun ω ↦ ξ v ω * W ω) P := (h.par.innov_iid.memLp v).integrable_mul hW
  have hterm :
      ∀ j ∈ Finset.Icc 1 p, Integrable (fun ω ↦ φ j v * (X (v - (j : ℤ)) ω * W ω)) P :=
    fun j _ ↦ ((h.par.memLp (v - (j : ℤ))).integrable_mul hW).const_mul _
  rw [hX_rec, integral_add hξW (integrable_sum_finset _ _ hterm), integral_sum_finset _ _ hterm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma periodicAutocov_of_pos_lag {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hXZ : ∀ t s : ℤ, ∫ ω, X t ω * Z s ω ∂P = 0)
    (hXξ : ∀ t : ℤ, ∀ m : ℕ, 1 ≤ m → ∫ ω, X (t - (m : ℤ)) ω * ξ t ω ∂P = 0)
    (v : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    periodicAutocov Y P v (k : ℤ) =
      ∑ j ∈ Finset.Icc 1 p, φ j v * ∫ ω, X (v - (j : ℤ)) ω * X (v - (k : ℤ)) ω ∂P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h0 : periodicAutocov Y P v (k : ℤ) = periodicAutocov Y P (v - 0) ((k : ℤ) - 0) := by simp
  rw [h0, periodicAutocov_diff_eq h hXZ v 0 (k : ℤ), sub_zero,
    h.noise_iid.integral_mul_eq_zero (by omega), add_zero,
    expectation_X_mul_eq h v (h.par.memLp (v - (k : ℤ)))]
  have hcomm : (∫ ω, ξ v ω * X (v - (k : ℤ)) ω ∂P) = 0 := by
    simpa [mul_comm] using hXξ v k hk
  rw [hcomm, zero_add]

/-- Population low-order Yule–Walker equations $(\mathbf{\Gamma}^Y_v - \sigma_Z^2 \mathbf{I}_p)
\mathbf{\Phi}_v = \mathbf{\gamma}^Y_v$ for a causal noise-corrupted $\mathrm{PAR}(p)$ process
whose pure signal is uncorrelated with the additive noise. -/
theorem IsNoiseCorruptedPAR.lowOrderYW_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hXZ : ∀ t s : ℤ, ∫ ω, X t ω * Z s ω ∂P = 0)
    (hXξ : ∀ t : ℤ, ∀ m : ℕ, 1 ≤ m → ∫ ω, X (t - (m : ℤ)) ω * ξ t ω ∂P = 0) (v : ℤ) :
    (lowOrderYWMatrix p Y P v - σZSq • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ parCoeffVec p φ v =
      lowOrderYWVec p Y P v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, lowOrderYWMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, parCoeffVec, lowOrderYWVec]
  rw [show ((i : ℤ) + 1) = ((i.val + 1 : ℕ) : ℤ) by push_cast; ring,
    periodicAutocov_of_pos_lag h hXZ hXξ v (by omega), sum_Icc_one_eq_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_diff : (j : ℤ) - (i : ℤ) = ((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hj_diff, periodicAutocov_diff_eq h hXZ v ((i.val + 1 : ℕ) : ℤ) ((j.val + 1 : ℕ) : ℤ)]
  have hXX_comm :
      (∫ ω, X (v - ((i.val + 1 : ℕ) : ℤ)) ω * X (v - ((j.val + 1 : ℕ) : ℤ)) ω ∂P) =
        ∫ ω, X (v - ((j.val + 1 : ℕ) : ℤ)) ω * X (v - ((i.val + 1 : ℕ) : ℤ)) ω ∂P := by
    simp_rw [mul_comm (X (v - ((i.val + 1 : ℕ) : ℤ)) _)]
  rw [hXX_comm]
  by_cases hij : i = j
  · subst hij
    have hsq :
        (∫ ω, Z (v - ((i.val + 1 : ℕ) : ℤ)) ω * Z (v - ((i.val + 1 : ℕ) : ℤ)) ω ∂P) = σZSq := by
      simpa [sq] using h.noise_iid.integral_sq_eq (v - ((i.val + 1 : ℕ) : ℤ))
    simp only [↓reduceIte, mul_one]
    rw [hsq]
    ring
  · have hne : v - ((i.val + 1 : ℕ) : ℤ) ≠ v - ((j.val + 1 : ℕ) : ℤ) := by
      intro heq; apply hij; ext; omega
    rw [h.noise_iid.integral_mul_eq_zero hne]; simp [hij]; ring

/-- Population high-order Yule–Walker equations ${}_s\tilde{\mathbf{\Gamma}}^Y_v \mathbf{\Phi}_v
= {}_s\tilde{\mathbf{\gamma}}^Y_v$ for a causal noise-corrupted $\mathrm{PAR}(p)$ process whose
pure signal is uncorrelated with the additive noise. -/
theorem IsNoiseCorruptedPAR.highOrderYW_eq {p s T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hXZ : ∀ t s : ℤ, ∫ ω, X t ω * Z s ω ∂P = 0)
    (hXξ : ∀ t : ℤ, ∀ m : ℕ, 1 ≤ m → ∫ ω, X (t - (m : ℤ)) ω * ξ t ω ∂P = 0) (v : ℤ) :
    highOrderYWMatrix p s Y P v *ᵥ parCoeffVec p φ v = highOrderYWVec p s Y P v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, highOrderYWMatrix, Matrix.of_apply, parCoeffVec,
    highOrderYWVec]
  rw [show (p : ℤ) + (i : ℤ) + 1 = ((p + i.val + 1 : ℕ) : ℤ) by push_cast; ring,
    periodicAutocov_of_pos_lag h hXZ hXξ v (by omega), sum_Icc_one_eq_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : (p : ℤ) + (i : ℤ) - (j : ℤ) =
      ((p + i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) := by push_cast; ring
  have hj1 : (j : ℤ) + 1 = ((j.val + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hdiff, hj1, periodicAutocov_diff_eq h hXZ v ((j.val + 1 : ℕ) : ℤ) ((p + i.val + 1 : ℕ) : ℤ)]
  have hne : v - ((j.val + 1 : ℕ) : ℤ) ≠ v - ((p + i.val + 1 : ℕ) : ℤ) := by
    have hj : j.val < p := j.isLt; omega
  rw [h.noise_iid.integral_mul_eq_zero hne, add_zero]; ring

/-- Population innovation variance identity
$\sigma_\xi^2 = \gamma^Y(v, 0) - \mathbf{\Phi}_v' \mathbf{\gamma}^Y_v - \sigma_Z^2$. -/
theorem IsNoiseCorruptedPAR.innovVar_eq_autocov_sub {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hXZ : ∀ t s : ℤ, ∫ ω, X t ω * Z s ω ∂P = 0)
    (hXξ : ∀ t : ℤ, ∀ m : ℕ, 1 ≤ m → ∫ ω, X (t - (m : ℤ)) ω * ξ t ω ∂P = 0) (v : ℤ) :
    periodicAutocov Y P v 0 - dotProduct (parCoeffVec p φ v) (lowOrderYWVec p Y P v) - σZSq =
      σξSq := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h0 : periodicAutocov Y P v 0 = (∫ ω, X v ω * X v ω ∂P) + σZSq := by
    have h00 : periodicAutocov Y P v 0 = periodicAutocov Y P (v - 0) (0 - 0) := by simp
    have hZsq : (∫ ω, Z v ω * Z v ω ∂P) = σZSq := by simpa [sq] using h.noise_iid.integral_sq_eq v
    rw [h00, periodicAutocov_diff_eq h hXZ v 0 0, sub_zero, hZsq]
  have hdot :
      dotProduct (parCoeffVec p φ v) (lowOrderYWVec p Y P v) =
        ∑ j ∈ Finset.Icc 1 p, φ j v * ∫ ω, X (v - (j : ℤ)) ω * X v ω ∂P := by
    simp only [dotProduct, parCoeffVec, lowOrderYWVec]
    rw [sum_Icc_one_eq_univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : periodicAutocov Y P v ((j : ℤ) + 1) =
        periodicAutocov Y P (v - 0) (((j.val + 1 : ℕ) : ℤ) - 0) := by push_cast; simp
    rw [hj_eq, periodicAutocov_diff_eq h hXZ v 0 ((j.val + 1 : ℕ) : ℤ), sub_zero,
      h.noise_iid.integral_mul_eq_zero (by omega), add_zero]
    simp_rw [mul_comm (X v _)]
  have hξX : (∫ ω, ξ v ω * X v ω ∂P) = σξSq := by
    have hcomm : (∫ ω, ξ v ω * X v ω ∂P) = ∫ ω, X v ω * ξ v ω ∂P := by
      simp_rw [mul_comm (ξ v _)]
    have hξsq : (∫ ω, ξ v ω * ξ v ω ∂P) = σξSq := by
      simpa [sq] using h.par.innov_iid.integral_sq_eq v
    have hzero : (∑ j ∈ Finset.Icc 1 p, φ j v * ∫ ω, X (v - (j : ℤ)) ω * ξ v ω ∂P) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hXξ v j (Finset.mem_Icc.mp hj).1, mul_zero]
    rw [hcomm, expectation_X_mul_eq h v (h.par.innov_iid.memLp v), hξsq, hzero, add_zero]
  rw [h0, hdot, expectation_X_mul_eq h v (h.par.memLp v), hξX]
  ring

/-- Empirical periodic autocovariance estimator
$\hat{\gamma}^Y(w, k) = \frac{1}{N} \sum_{n=l}^r y_{nT+w} y_{nT+w-k}$ for sample length $N T$. -/
noncomputable def empPeriodicAutocov (T N : ℕ) (y : ℤ → ℝ) (w k : ℤ) : ℝ :=
  let l : ℤ := max ⌈((1 - w : ℤ) : ℝ) / (T : ℝ)⌉ ⌈((1 - (w - k) : ℤ) : ℝ) / (T : ℝ)⌉
  let r : ℤ := min ⌊((((N * T : ℕ) : ℤ) - w : ℤ) : ℝ) / (T : ℝ)⌋
    ⌊((((N * T : ℕ) : ℤ) - (w - k) : ℤ) : ℝ) / (T : ℝ)⌋
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc l r, y (n * (T : ℤ) + w) * y (n * (T : ℤ) + w - k)

/-- Symmetry relation $\hat{\gamma}^Y(w, -k) = \hat{\gamma}^Y(w + k, k)$ for the empirical
periodic autocovariance estimator. -/
theorem empPeriodicAutocov_symm (T N : ℕ) (y : ℤ → ℝ) (w k : ℤ) :
    empPeriodicAutocov T N y w (-k) = empPeriodicAutocov T N y (w + k) k := by
  simp only [empPeriodicAutocov, show w - -k = w + k by ring, show w + k - k = w by ring,
    max_comm, min_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : n * (T : ℤ) + w - -k = n * (T : ℤ) + (w + k) := by ring
  have h2 : n * (T : ℤ) + (w + k) - k = n * (T : ℤ) + w := by ring
  rw [h1, h2, mul_comm]

/-- Empirical low-order Yule–Walker $p \times p$ matrix $\hat{\mathbf{\Gamma}}^Y_v$. -/
noncomputable def empLowOrderYWMatrix (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ empPeriodicAutocov T N y (v - ((i : ℤ) + 1)) ((j : ℤ) - (i : ℤ))

/-- Symmetry of the empirical low-order Yule–Walker matrix $\hat{\mathbf{\Gamma}}^Y_v$. -/
theorem empLowOrderYWMatrix_isSymm (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    (empLowOrderYWMatrix p T N y v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, empLowOrderYWMatrix, Matrix.of_apply]
  rw [show (i : ℤ) - (j : ℤ) = -((j : ℤ) - (i : ℤ)) by ring, empPeriodicAutocov_symm,
    show v - ((j : ℤ) + 1) + ((j : ℤ) - (i : ℤ)) = v - ((i : ℤ) + 1) by ring]

/-- Empirical low-order Yule–Walker right-hand side vector $\hat{\mathbf{\gamma}}^Y_v$. -/
noncomputable def empLowOrderYWVec (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) : Fin p → ℝ :=
  fun i ↦ empPeriodicAutocov T N y v ((i : ℤ) + 1)

/-- Empirical high-order Yule–Walker $s \times p$ matrix ${}_s\hat{\tilde{\mathbf{\Gamma}}}^Y_v$. -/
noncomputable def empHighOrderYWMatrix (p s T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    Matrix (Fin s) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    empPeriodicAutocov T N y (v - ((j : ℤ) + 1)) ((p : ℤ) + (i : ℤ) - (j : ℤ))

/-- Empirical high-order Yule–Walker right-hand side vector
${}_s\hat{\tilde{\mathbf{\gamma}}}^Y_v$. -/
noncomputable def empHighOrderYWVec (p s T N : ℕ) (y : ℤ → ℝ) (v : ℤ) : Fin s → ℝ :=
  fun i ↦ empPeriodicAutocov T N y v ((p : ℤ) + (i : ℤ) + 1)

/-- Augmented $(p + 1) \times (p + 1)$ empirical covariance matrix $\hat{\mathbf{G}}_v^Y$
used to bound the candidate additive noise variance $\sigma_Z^{2*}$. -/
noncomputable def empAugCovMatrix (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (empPeriodicAutocov T N y v 0) (fun j' ↦ empLowOrderYWVec p T N y v j') j)
      (fun i' ↦ Fin.cases (empLowOrderYWVec p T N y v i')
        (fun j' ↦ empLowOrderYWMatrix p T N y v i' j') j)
      i

/-- Symmetry of the augmented empirical covariance matrix $\hat{\mathbf{G}}_v^Y$. -/
theorem empAugCovMatrix_isSymm (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    (empAugCovMatrix p T N y v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, empAugCovMatrix, Matrix.of_apply]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'; simp only [Fin.cases_zero, Fin.cases_succ]
  · intro i'; simp only [Fin.cases_zero, Fin.cases_succ]
  · intro i' j'
    simp only [Fin.cases_succ]
    have hsym := congrFun (congrFun (empLowOrderYWMatrix_isSymm p T N y v) j') i'
    simpa only [Matrix.transpose_apply] using hsym

/-- Real Hermitian witness for the symmetric augmented empirical covariance matrix
$\hat{\mathbf{G}}_v^Y$. -/
theorem empAugCovMatrix_isHermitian (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) :
    (empAugCovMatrix p T N y v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact empAugCovMatrix_isSymm p T N y v

/-- Upper bound $\zeta = \min_{1 \le v \le T} \lambda_{\min}(\hat{\mathbf{G}}_v^Y)$ for the
candidate additive noise variance search interval $[0, \zeta]$. -/
noncomputable def augCovMinEigBound (p T N : ℕ) (y : ℤ → ℝ) : ℝ :=
  ⨅ v ∈ Finset.Icc 1 T,
    Finset.univ.inf' Finset.univ_nonempty
      (empAugCovMatrix_isHermitian p T N y (v : ℤ)).eigenvalues

/-- Candidate autoregressive coefficient estimator
$\hat{\mathbf{\Phi}}_v^*(\sigma_Z^{2*}) = (\hat{\mathbf{\Gamma}}_v^Y - \sigma_Z^{2*}
\mathbf{I}_p)^{-1} \hat{\mathbf{\gamma}}_v^Y$. -/
noncomputable def estPhiVec (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) (σZSq : ℝ) : Fin p → ℝ :=
  ((empLowOrderYWMatrix p T N y v - σZSq • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹) *ᵥ
    empLowOrderYWVec p T N y v

/-- High-order Yule–Walker stage cost
$J_v(\sigma_Z^{2*}) = \|{}_s\hat{\tilde{\mathbf{\Gamma}}}_v^Y
\hat{\mathbf{\Phi}}_v^*(\sigma_Z^{2*}) - {}_s\hat{\tilde{\mathbf{\gamma}}}_v^Y\|_2^2$ at phase
$v$. -/
noncomputable def hoywStageCost (p s T N : ℕ) (y : ℤ → ℝ) (v : ℤ) (σZSqStar : ℝ) : ℝ :=
  ∑ i : Fin s,
    ((empHighOrderYWMatrix p s T N y v *ᵥ estPhiVec p T N y v σZSqStar -
      empHighOrderYWVec p s T N y v) i) ^ 2

/-- Total high-order Yule–Walker cost
$J_{\mathrm{total}}(\sigma_Z^{2*}) = \sum_{v=1}^T J_v(\sigma_Z^{2*})$. -/
noncomputable def hoywTotalCost (p s T N : ℕ) (y : ℤ → ℝ) (σZSqStar : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc 1 T, hoywStageCost p s T N y (v : ℤ) σZSqStar

/-- Nonnegativity of the stage cost $J_v(\sigma_Z^{2*})$. -/
theorem hoywStageCost_nonneg (p s T N : ℕ) (y : ℤ → ℝ) (v : ℤ) (σZSqStar : ℝ) :
    0 ≤ hoywStageCost p s T N y v σZSqStar := by
  rw [hoywStageCost]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Nonnegativity of the total high-order Yule–Walker cost $J_{\mathrm{total}}(\sigma_Z^{2*})$. -/
theorem hoywTotalCost_nonneg (p s T N : ℕ) (y : ℤ → ℝ) (σZSqStar : ℝ) :
    0 ≤ hoywTotalCost p s T N y σZSqStar := by
  rw [hoywTotalCost]
  exact Finset.sum_nonneg fun v _ ↦ hoywStageCost_nonneg p s T N y (v : ℤ) σZSqStar

/-- Optimality predicate for the estimated noise variance $\hat{\sigma}_Z^2 \in [0, \zeta]$
minimizing $J_{\mathrm{total}}$ over $[0, \zeta]$. -/
def isOptimalNoiseVarEst (p s T N : ℕ) (y : ℤ → ℝ) (σZSqHat : ℝ) : Prop :=
  σZSqHat ∈ Set.Icc 0 (augCovMinEigBound p T N y) ∧
    ∀ σZSqStar ∈ Set.Icc 0 (augCovMinEigBound p T N y),
      hoywTotalCost p s T N y σZSqHat ≤ hoywTotalCost p s T N y σZSqStar

/-- Phase-specific innovation variance estimator
$\hat{\sigma}_\xi^2(v) = \hat{\gamma}^Y(v, 0) - \hat{\mathbf{\Phi}}_v' \hat{\mathbf{\gamma}}_v^Y
- \hat{\sigma}_Z^2$. -/
noncomputable def estInnovVarAt (p T N : ℕ) (y : ℤ → ℝ) (v : ℤ) (σZSqHat : ℝ) : ℝ :=
  empPeriodicAutocov T N y v 0 -
    dotProduct (estPhiVec p T N y v σZSqHat) (empLowOrderYWVec p T N y v) - σZSqHat

/-- Overall innovation variance estimator
$\hat{\sigma}_\xi^2 = \frac{1}{T} \sum_{v=1}^T \hat{\sigma}_\xi^2(v)$. -/
noncomputable def estInnovVar (p T N : ℕ) (y : ℤ → ℝ) (σZSqHat : ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ v ∈ Finset.Icc 1 T, estInnovVarAt p T N y (v : ℤ) σZSqHat

end YuleWalkerEstimation

end Papers.arxiv_2308_11265
