module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.CIRTransition
public import Papers.arxiv_2310_00599.RecursiveFiltering
public import Papers.arxiv_2310_00599.Smoothing

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Cox–Ingersoll–Ross Poisson–Gamma Filtering, Smoothing, Product Stability, and Soundness

Formalization of the Cox–Ingersoll–Ross (CIR) Poisson–Gamma observation model, Negative Binomial
component marginals, multi-sample i.i.d. Bayesian conjugacy (Assumption 2), multiplicative product
stability (Assumption 4), one-step Gamma mixture propagation, and unconditional end-to-end
recursive HMM filtering, marginal smoothing, and active-support algorithm soundness under standard
Lean axioms, from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero,
*Approximate filtering via discrete dual processes* (`arXiv:2310.00599`, Sections 3 and 4).

## Main declarations

* `cirInitParam`, `cirParamUpdate`, `cirObsRate`, `cirPoissonEmission`, `cirPoissonSampleEmission`:
  stationary initial rate $\gamma/\sigma^2$, deterministic rate update $\theta \mapsto \theta +
  \tau$, single-observation Poisson emission kernel, and $k$-sample i.i.d. Poisson emission kernel.
* `cirPoissonEmission_mul_gammaPDFReal`, `cir_componentMarginal_eq_negativeBinomial`,
  `cir_componentMarginal_pos`, `cir_isIntegrableConjugateDualityFamily`,
  `cir_sample_isIntegrableConjugateDualityFamily`, `cirDualityFun_bounded_of_strict`:
  Gamma–Poisson Bayesian conjugacy, strictly positive Negative Binomial component marginals,
  Assumption 2 (`IsIntegrableConjugateDualityFamily`) for single and $k$-sample observations, and
  uniform boundedness of `cirDualityFun` on `CIRStrictParam`.
* `cirProductConst`, `cir_isDualityProductStable`: Assumption 4 (`IsDualityProductStable`) for the
  CIR duality family.
* `cir_propOp_gammaPDFReal`: one-step forward propagation of $\mathrm{Ga}(\delta/2 + m,
  \gamma/\sigma^2 + k)$ into a countable Gamma mixture weighted by `cirBDTransitionProb`.
* `cir_marginalLikelihood_pred_pos`, `cir_hmmFilterDensity_eq_gamma_mixture`,
  `cir_filteringAlg_sound`, `cir_hmmSmoothDensity_eq_gamma_mixture`: unconditional positivity of
  predictive marginal likelihoods and unconditional exact Gamma-mixture recursive filtering,
  active-support algorithm soundness, and marginal smoothing.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Sections 3 and 4):
  - L527–533 (Assumption 4, `\label{hh_stab}` instantiated for CIR): `cirProductConst`,
    `cir_isDualityProductStable`.
  - L548–581 (Proposition `\ref{prop: smoothing}` instantiated for CIR):
    `cir_backwardPredParam_closedForm`, `cir_hmmSmoothDensity_eq_gamma_mixture`.
  - L676–686 and L699 (`\eqref{CIR propagation}` and Poisson–Gamma conjugacy): `cirInitParam`,
    `cirParamUpdate`, `cirPoissonEmission`, `cirPoissonSampleEmission`,
    `cir_componentMarginal_eq_negativeBinomial`, `cir_componentMarginal_pos`,
    `cir_isIntegrableConjugateDualityFamily`, `cir_sample_isIntegrableConjugateDualityFamily`,
    `cirDualityFun_bounded_of_strict`, `cir_propOp_gammaPDFReal`,
    `cir_marginalLikelihood_pred_pos`, `cir_hmmFilterDensity_eq_gamma_mixture`,
    `cir_filteringAlg_sound`.

## Formalization Notes

None in this module (the standing rate condition $\theta \ge \gamma/\sigma^2$ from
`CIRTransition` is encoded in `CIRParam γ σ` and preserved under all updates
$\theta \mapsto \theta + \tau$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_00599

/-! ### CIR Poisson emission, Negative Binomial marginals, and Bayesian conjugacy -/

section CIRPoissonConjugacy

/-- Stationary initial rate parameter $\theta_0 = \gamma / \sigma^2 \in \Theta_{\mathrm{CIR}}$. -/
def cirInitParam (γ σ : ℝ) : CIRParam γ σ := ⟨γ / σ ^ 2, le_rfl⟩

/-- Definitional equality for `cirInitParam`. -/
lemma cirInitParam_def (γ σ : ℝ) : cirInitParam γ σ = ⟨γ / σ ^ 2, le_rfl⟩ := by rfl

/-- Underlying real rate of `cirInitParam`. -/
@[simp, grind =] lemma cirInitParam_coe (γ σ : ℝ) : (cirInitParam γ σ).1 = γ / σ ^ 2 := by rfl

/-- Normalization $h(x, 0, \gamma/\sigma^2) = 1$ at the origin and stationary prior rate. -/
theorem cirDualityFun_zero_priorRate {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (x : ℝ) : cirDualityFun δ γ σ x 0 (γ / σ ^ 2) = 1 := by
  rw [cirDualityFun_apply]
  have hgam : Gamma (δ / 2) ≠ 0 := (Gamma_pos_of_pos (half_pos hδ)).ne'
  have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, sub_self, zero_mul, neg_zero, exp_zero,
    div_self hgam, one_mul]
  rw [← rpow_add hβ, neg_add_cancel, rpow_zero]

/-- Deterministic rate update $T(y, \theta) = \theta + \tau$ on `CIRParam γ σ` for $\tau \ge 0$. -/
def cirParamUpdate {γ σ τ : ℝ} (hτ : 0 ≤ τ) (_y : ℕ) (θ : CIRParam γ σ) : CIRParam γ σ :=
  ⟨θ.1 + τ, le_add_of_le_of_nonneg θ.2 hτ⟩

/-- Definitional equality for `cirParamUpdate`. -/
lemma cirParamUpdate_def {γ σ τ : ℝ} (hτ : 0 ≤ τ) :
    cirParamUpdate (γ := γ) (σ := σ) hτ =
      fun _ θ ↦ ⟨θ.1 + τ, le_add_of_le_of_nonneg θ.2 hτ⟩ := by rfl

/-- Underlying real rate of `cirParamUpdate`. -/
@[simp, grind =] lemma cirParamUpdate_val {γ σ τ : ℝ} (hτ : 0 ≤ τ) (y : ℕ)
    (θ : CIRParam γ σ) : (cirParamUpdate hτ y θ).1 = θ.1 + τ := by rfl

/-- Closed-form predictive and updated CIR parameters along constant dual parameter flow:
$\vartheta_{i|0:i-1} = \gamma/\sigma^2 + i\tau$ and $\vartheta_{i|0:i} = \gamma/\sigma^2 +
(i + 1)\tau$. -/
theorem cir_forwardParam_closedForm {γ σ τ : ℝ} (hτ : 0 ≤ τ) (Δ : ℝ) (y : ℕ → ℕ) (i : ℕ) :
    (forwardPredParam (cirParamUpdate hτ) (fun _ θ ↦ θ) Δ (cirInitParam γ σ) y i).1 =
      γ / σ ^ 2 + i * τ ∧
    (forwardParam (cirParamUpdate hτ) (fun _ θ ↦ θ) Δ (cirInitParam γ σ) y i).1 =
      γ / σ ^ 2 + (i + 1 : ℕ) * τ := by
  induction i with
  | zero =>
    rw [forwardPredParam_zero, forwardParam_apply, forwardPredParam_zero, cirParamUpdate_val,
      cirInitParam_coe]
    constructor <;> push_cast <;> ring
  | succ i ih =>
    rcases ih with ⟨_, hfilt⟩
    have hpred : (forwardPredParam (cirParamUpdate hτ) (fun _ θ ↦ θ) Δ
        (cirInitParam γ σ) y (i + 1)).1 = γ / σ ^ 2 + (i + 1 : ℕ) * τ := by
      rw [forwardPredParam_succ]; exact hfilt
    refine ⟨hpred, ?_⟩
    rw [forwardParam_apply, cirParamUpdate_val, hpred]; push_cast; ring

/-- Closed-form backward predictive CIR parameter along constant dual parameter flow:
$\overleftarrow{\vartheta}_{i|i+1:n} = \gamma/\sigma^2 + (n - i)\tau$ for $i \le n$. -/
theorem cir_backwardPredParam_closedForm {γ σ τ : ℝ} (hτ : 0 ≤ τ) (Δ : ℝ) (y : ℕ → ℕ)
    {n i : ℕ} (hi : i ≤ n) :
    (backwardPredParam (cirParamUpdate hτ) (fun _ θ ↦ θ) Δ (cirInitParam γ σ) y n i).1 =
      γ / σ ^ 2 + ((n - i : ℕ) : ℝ) * τ := by
  suffices h : ∀ k ≤ n, (backwardPredParam (cirParamUpdate hτ) (fun _ θ ↦ θ) Δ
      (cirInitParam γ σ) y n (n - k)).1 = γ / σ ^ 2 + (k : ℝ) * τ by
    simpa [Nat.sub_sub_self hi] using h (n - i) (Nat.sub_le n i)
  intro k hk
  induction k with
  | zero => simp [backwardPredParam_self, cirInitParam_coe]
  | succ k ih =>
    have hlt : n - (k + 1) < n := by omega
    have hsucc : n - k = (n - (k + 1)).succ := by omega
    rw [backwardPredParam_of_lt _ _ _ _ y hlt,
      backwardParam_apply _ _ _ _ y (Nat.succ_le_of_lt hlt), cirParamUpdate_val, ← hsucc,
      ih (Nat.lt_of_succ_le hk).le]
    push_cast; ring

/-- Nonnegative Poisson rate parameter $\max(0, \tau x) \in \mathbb{R}_{\ge 0}$ for CIR
emissions. -/
def cirObsRate (τ x : ℝ) : ℝ≥0 := ⟨max 0 (τ * x), le_max_left 0 (τ * x)⟩

/-- Definitional equality for `cirObsRate`. -/
lemma cirObsRate_def :
    cirObsRate = fun τ x ↦ (⟨max 0 (τ * x), le_max_left 0 (τ * x)⟩ : ℝ≥0) := by rfl

/-- Coercion of `cirObsRate` on $0 \le \tau$ and $0 \le x$. -/
lemma coe_cirObsRate_of_nonneg {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    (cirObsRate τ x : ℝ) = τ * x :=
  max_eq_right (mul_nonneg hτ hx)

/-- Poisson emission likelihood $f_x(y) = \mathrm{Po}(y; \tau x)$ for $\tau > 0$ and $x \ge 0$
(and $0$ outside that domain), expressed via `ProbabilityTheory.poissonMeasure`. -/
def cirPoissonEmission (τ x : ℝ) (y : ℕ) : ℝ :=
  if 0 < τ ∧ 0 ≤ x then (ProbabilityTheory.poissonMeasure (cirObsRate τ x)).real {y} else 0

/-- Definitional equality for `cirPoissonEmission`. -/
lemma cirPoissonEmission_def (τ : ℝ) : cirPoissonEmission τ = fun x y ↦
    if 0 < τ ∧ 0 ≤ x then (ProbabilityTheory.poissonMeasure (cirObsRate τ x)).real {y}
    else 0 := by rfl

/-- Pointwise evaluation of `cirPoissonEmission`. -/
@[simp, grind =] lemma cirPoissonEmission_apply (τ x : ℝ) (y : ℕ) :
    cirPoissonEmission τ x y =
      if 0 < τ ∧ 0 ≤ x then (ProbabilityTheory.poissonMeasure (cirObsRate τ x)).real {y}
      else 0 := by rfl

/-- Evaluation of `cirPoissonEmission` on $0 < \tau$ and $0 \le x$ via
`ProbabilityTheory.poissonMeasure ⟨τ * x, ...⟩`. -/
lemma cirPoissonEmission_of_nonneg {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (y : ℕ) :
    cirPoissonEmission τ x y =
      (ProbabilityTheory.poissonMeasure ⟨τ * x, mul_nonneg hτ.le hx⟩).real {y} := by
  have hrate : cirObsRate τ x = ⟨τ * x, mul_nonneg hτ.le hx⟩ :=
    Subtype.ext (coe_cirObsRate_of_nonneg hτ.le hx)
  simp only [cirPoissonEmission_apply, hτ, hx, and_self, ↓reduceIte, hrate]

/-- Nonnegativity of `cirPoissonEmission`. -/
lemma cirPoissonEmission_nonneg (τ x : ℝ) (y : ℕ) : 0 ≤ cirPoissonEmission τ x y := by
  rw [cirPoissonEmission_apply]; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Upper bound `cirPoissonEmission τ x y ≤ 1` for all parameters and observations. -/
lemma cirPoissonEmission_le_one (τ x : ℝ) (y : ℕ) : cirPoissonEmission τ x y ≤ 1 := by
  rw [cirPoissonEmission_apply]; split_ifs
  · rw [poissonMeasure_real_singleton]
    have hpo := hasSum_one_poissonMeasure (cirObsRate τ x)
    exact hpo.tsum_eq ▸ hpo.summable.le_tsum y fun k _ ↦ by positivity
  · norm_num

/-- Measurability of $x \mapsto \mathrm{cirPoissonEmission}\,\tau\,x\,y$. -/
lemma measurable_cirPoissonEmission (τ : ℝ) (y : ℕ) :
    Measurable (fun x ↦ cirPoissonEmission τ x y) := by
  by_cases hτ : 0 < τ
  · have heq : (fun x ↦ cirPoissonEmission τ x y) = fun x ↦
        if 0 ≤ x then Real.exp (-(τ * x)) * (τ * x) ^ y / (y.factorial : ℝ) else 0 := by
      ext x; by_cases hx : 0 ≤ x
      · simp only [cirPoissonEmission_apply, hτ, hx, and_self, ↓reduceIte,
          poissonMeasure_real_singleton, coe_cirObsRate_of_nonneg hτ.le hx]
      · simp [cirPoissonEmission_apply, hx]
    rw [heq]
    have hm : Measurable (fun x : ℝ ↦ τ * x) := measurable_id.const_mul τ
    exact Measurable.ite measurableSet_Ici
      ((hm.neg.exp.mul (hm.pow_const y)).div_const (y.factorial : ℝ)) measurable_const
  · have heq : (fun x ↦ cirPoissonEmission τ x y) = fun _ ↦ 0 := by
      ext x; simp [cirPoissonEmission_apply, hτ]
    rw [heq]; exact measurable_const

/-- Multi-sample i.i.d. Poisson emission likelihood
$f_x(y_1, \dots, y_k) = \prod_{j=1}^k \mathrm{Po}(y_j; \tau x)$. -/
def cirPoissonSampleEmission {k : ℕ} (τ x : ℝ) (y : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k, cirPoissonEmission τ x (y j)

/-- Definitional equality for `cirPoissonSampleEmission`. -/
lemma cirPoissonSampleEmission_def {k : ℕ} (τ : ℝ) :
    cirPoissonSampleEmission (k := k) τ =
      fun x y ↦ ∏ j : Fin k, cirPoissonEmission τ x (y j) := by rfl

/-- Pointwise evaluation of `cirPoissonSampleEmission`. -/
@[simp, grind =] lemma cirPoissonSampleEmission_apply {k : ℕ} (τ x : ℝ) (y : Fin k → ℕ) :
    cirPoissonSampleEmission τ x y = ∏ j : Fin k, cirPoissonEmission τ x (y j) := by rfl

private lemma gammaPDFReal_of_neg' {a r x : ℝ} (hx : x < 0) :
    gammaPDFReal a r x = 0 := by
  simp only [gammaPDFReal, not_le.mpr hx, ↓reduceIte]

private lemma integral_gammaPDFReal_eq_one' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have heq := TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at heq
  exact heq.symm

private lemma pow_mul_rpow_sub_one' {x α : ℝ} (hx : 0 ≤ x) (_hα : 0 < α) (y : ℕ) :
    x ^ y * x ^ (α - 1) = x ^ (α + y - 1) := by
  cases y with
  | zero => simp
  | succ y =>
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hexp_ne : α + ((y + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (y + 1 : ℕ) := by exact_mod_cast Nat.succ_pos y
        linarith
      rw [zero_pow (Nat.succ_ne_zero y), zero_mul, zero_rpow hexp_ne]
    · rw [← rpow_natCast x (y + 1), ← rpow_add hx_pos]; congr 1; ring

/-- Exact pointwise Gamma–Poisson conjugacy identity:
$\mathrm{Po}(y; \tau x)\,\mathrm{Ga}(x; \delta/2 + m, \theta) =
\mathrm{NBin}(y; \delta/2 + m, \theta/(\theta + \tau))\,\mathrm{Ga}(x; \delta/2 + m + y,
\theta + \tau)$. -/
theorem cirPoissonEmission_mul_gammaPDFReal {δ τ θ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hθ : 0 < θ) (m y : ℕ) (x : ℝ) :
    cirPoissonEmission τ x y * ProbabilityTheory.gammaPDFReal (δ / 2 + m) θ x =
      (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + m) (θ / (θ + τ))).real {y} *
        ProbabilityTheory.gammaPDFReal (δ / 2 + (m + y : ℕ)) (θ + τ) x := by
  by_cases hx : 0 ≤ x
  · have hθτ : 0 < θ + τ := by linarith
    have hp_pos : 0 < θ / (θ + τ) := div_pos hθ hθτ
    have hp_lt : θ / (θ + τ) < 1 := (div_lt_one hθτ).mpr (by linarith)
    have hr_nn : 0 ≤ δ / 2 + (m : ℝ) := by positivity
    have hr_ne : δ / 2 + (m : ℝ) ≠ 0 := (by positivity : 0 < δ / 2 + (m : ℝ)).ne'
    simp only [cirPoissonEmission_apply, hτ, hx, and_self, ↓reduceIte,
      poissonMeasure_real_singleton, coe_cirObsRate_of_nonneg hτ.le hx]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_nn hp_pos hp_lt.le,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_ne, Real.rpow_eq_pow]
    have h1p : 1 - θ / (θ + τ) = τ / (θ + τ) := by field_simp [hθτ.ne']; ring
    have hrpow_div : (θ / (θ + τ)) ^ (δ / 2 + (m : ℝ)) =
        θ ^ (δ / 2 + (m : ℝ)) / (θ + τ) ^ (δ / 2 + (m : ℝ)) := div_rpow hθ.le hθτ.le _
    have hrpow_sum : (θ + τ) ^ (δ / 2 + ((m + y : ℕ) : ℝ)) =
        (θ + τ) ^ (δ / 2 + (m : ℝ)) * (θ + τ) ^ y := by
      rw [show δ / 2 + ((m + y : ℕ) : ℝ) = (δ / 2 + m) + y by push_cast; ring,
        rpow_add hθτ, rpow_natCast]
    have hx_pow : x ^ y * x ^ (δ / 2 + (m : ℝ) - 1) = x ^ (δ / 2 + ((m + y : ℕ) : ℝ) - 1) := by
      rw [pow_mul_rpow_sub_one' hx (by positivity) y]; congr 1; push_cast; ring
    have hexp : exp (-(τ * x)) * exp (-(θ * x)) = exp (-((θ + τ) * x)) := by
      rw [← exp_add]; congr 1; ring
    have hgam_eq : Gamma ((y : ℝ) + (δ / 2 + m)) = Gamma (δ / 2 + ((m + y : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    have hgam_m : Gamma (δ / 2 + m) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hgam_my : Gamma (δ / 2 + ((m + y : ℕ) : ℝ)) ≠ 0 :=
      (Gamma_pos_of_pos (by positivity)).ne'
    have hy_ne : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
    have hD1 : (θ + τ) ^ (δ / 2 + (m : ℝ)) ≠ 0 := (rpow_pos_of_pos hθτ _).ne'
    have hD2 : (θ + τ) ^ y ≠ 0 := pow_ne_zero y hθτ.ne'
    rw [h1p, div_pow, mul_pow τ x y, hrpow_div, hrpow_sum, hgam_eq]
    calc exp (-(τ * x)) * (τ ^ y * x ^ y) / (y.factorial : ℝ) *
          (θ ^ (δ / 2 + (m : ℝ)) / Gamma (δ / 2 + (m : ℝ)) * x ^ (δ / 2 + (m : ℝ) - 1) *
            exp (-(θ * x)))
        = (τ ^ y / (y.factorial : ℝ)) * (θ ^ (δ / 2 + (m : ℝ)) / Gamma (δ / 2 + (m : ℝ))) *
            (x ^ y * x ^ (δ / 2 + (m : ℝ) - 1)) * (exp (-(τ * x)) * exp (-(θ * x))) := by ring
      _ = _ := by rw [hx_pow, hexp]; field_simp [hgam_m, hgam_my, hy_ne, hD1, hD2]
  · rw [gammaPDFReal_of_neg' (not_le.mp hx), gammaPDFReal_of_neg' (not_le.mp hx),
      mul_zero, mul_zero]

/-- Exact Negative Binomial formula for the CIR Poisson component marginal likelihood:
$\mu_{m, \theta}(y) = \mathrm{NBin}(y; \delta/2 + m, \theta / (\theta + \tau))$. -/
theorem cir_componentMarginal_eq_negativeBinomial {δ γ σ τ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : 0 < τ) (m : ℕ) (θ : CIRParam γ σ) (y : ℕ) :
    componentMarginal volume (cirPoissonEmission τ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) (cirPriorDensity δ γ σ) m θ y =
      (TauCeti.Probability.negativeBinomialMeasure
        (δ / 2 + m) (θ.1 / (θ.1 + τ))).real {y} := by
  have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
  rw [componentMarginal_apply]
  simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m,
    cirPoissonEmission_mul_gammaPDFReal hδ hτ hθ_pos m y]
  rw [integral_const_mul, integral_gammaPDFReal_eq_one' (by positivity) (by linarith), mul_one]

/-- Strict positivity $\mu_{m, \theta}(y) > 0$ of every CIR Poisson component marginal. -/
theorem cir_componentMarginal_pos {δ γ σ τ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : 0 < τ) (m : ℕ) (θ : CIRParam γ σ) (y : ℕ) :
    0 < componentMarginal volume (cirPoissonEmission τ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1)
      (cirPriorDensity δ γ σ) m θ y := by
  have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
  have hθτ : 0 < θ.1 + τ := by linarith
  have hp_pos : 0 < θ.1 / (θ.1 + τ) := div_pos hθ_pos hθτ
  have hp_lt : θ.1 / (θ.1 + τ) < 1 := (div_lt_one hθτ).mpr (by linarith)
  have hr_pos : 0 < δ / 2 + (m : ℝ) := by positivity
  rw [cir_componentMarginal_eq_negativeBinomial hδ hγ hσ hτ m θ y,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_pos.le hp_pos hp_lt.le,
    TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr_pos.le hp_pos hp_lt.le]
  exact Or.inr ⟨hr_pos, hp_lt⟩

/-- Uniform boundedness of `cirDualityFun δ γ σ · m θ.1` on `cirDomain = [0, ∞)` for every
strictly post-prior parameter $\theta \in \Theta_{\mathrm{CIR}}^\circ$
($\theta > \gamma/\sigma^2$). -/
theorem cirDualityFun_bounded_of_strict {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (m : ℕ) (θ : CIRStrictParam γ σ) :
    ∃ C : ℝ, ∀ x ∈ cirDomain, cirDualityFun δ γ σ x m θ.1 ≤ C := by
  let c : ℝ := θ.1 - γ / σ ^ 2
  have hc : 0 < c := sub_pos.mpr θ.2
  have hθ_pos : 0 < θ.1 := lt_trans (div_pos hγ (pow_pos hσ 2)) θ.2
  let coeff : ℝ := (Gamma (δ / 2) / Gamma (δ / 2 + m)) * (γ / σ ^ 2) ^ (-(δ / 2)) *
    θ.1 ^ (δ / 2 + m)
  have hcoeff_nn : 0 ≤ coeff := by
    have := Gamma_pos_of_pos (half_pos hδ)
    have := Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m : ℝ))
    have := rpow_pos_of_pos (div_pos hγ (pow_pos hσ 2)) (-(δ / 2))
    have := rpow_pos_of_pos hθ_pos (δ / 2 + m)
    dsimp [coeff]; positivity
  refine ⟨coeff * ((m.factorial : ℝ) / c ^ m), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (mem_cirDomain x).mp hx
  have hterm_le : (c * x) ^ m / (m.factorial : ℝ) ≤ exp (c * x) := by
    have hsum := Real.summable_pow_div_factorial (c * x)
    have htsum : exp (c * x) = ∑' k : ℕ, (c * x) ^ k / (k.factorial : ℝ) :=
      congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (c * x)
    rw [htsum]
    exact hsum.le_tsum m fun k _ ↦ by positivity
  have hxm_le : x ^ m * exp (-(c * x)) ≤ (m.factorial : ℝ) / c ^ m := by
    have hcm : 0 < c ^ m := pow_pos hc m
    have hmfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hprod : ((c * x) ^ m / (m.factorial : ℝ)) * exp (-(c * x)) ≤ 1 := by
      calc ((c * x) ^ m / (m.factorial : ℝ)) * exp (-(c * x))
          ≤ exp (c * x) * exp (-(c * x)) :=
            mul_le_mul_of_nonneg_right hterm_le (exp_nonneg _)
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hid : x ^ m * exp (-(c * x)) =
        (((c * x) ^ m / (m.factorial : ℝ)) * exp (-(c * x))) * ((m.factorial : ℝ) / c ^ m) := by
      rw [mul_pow]; field_simp [hcm.ne', hmfac.ne']
    rw [hid]
    exact mul_le_of_le_one_left (div_nonneg hmfac.le hcm.le) hprod
  have hval : cirDualityFun δ γ σ x m θ.1 = coeff * (x ^ m * exp (-(c * x))) := by
    rw [cirDualityFun_apply]; dsimp [coeff, c]; ring
  rw [hval]
  exact mul_le_mul_of_nonneg_left hxm_le hcoeff_nn

/-- Integrable conjugate duality family (`IsIntegrableConjugateDualityFamily`) for the CIR
diffusion and single-observation Poisson emission `cirPoissonEmission τ` on `CIRParam γ σ`. -/
theorem cir_isIntegrableConjugateDualityFamily {δ γ σ τ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    IsIntegrableConjugateDualityFamily volume cirDomain (cirPriorDensity δ γ σ)
      (cirPoissonEmission τ) (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) 0
      (fun y m ↦ m + y) (cirParamUpdate hτ.le) where
  measurable_h m θ := by
    simp_rw [cirDualityFun_apply]
    exact ((measurable_const.mul (measurable_id.pow_const m)).mul
      ((measurable_id.const_mul (θ.1 - γ / σ ^ 2)).neg.exp))
  nonneg_h x hx m θ := by
    have hx0 : 0 ≤ x := (mem_cirDomain x).mp hx
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    have := Gamma_pos_of_pos (half_pos hδ)
    have := Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m : ℝ))
    have := rpow_pos_of_pos (div_pos hγ (pow_pos hσ 2)) (-(δ / 2))
    have := rpow_pos_of_pos hθ_pos (δ / 2 + m)
    rw [cirDualityFun_apply]; positivity
  integrable_g m θ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m]
    exact TauCeti.Probability.integrable_gammaPDFReal (by positivity) hθ_pos
  exists_origin_eq_one := ⟨cirInitParam γ σ, fun x _ ↦ cirDualityFun_zero_priorRate hδ hγ hσ x⟩
  integral_g m θ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m]
    exact integral_gammaPDFReal_eq_one' (by positivity) hθ_pos
  nonneg_f x _ y := cirPoissonEmission_nonneg τ x y
  measurable_f y := measurable_cirPoissonEmission τ y
  integrable_f_mul_g y m θ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m,
      cirPoissonEmission_mul_gammaPDFReal hδ hτ hθ_pos m y]
    exact (TauCeti.Probability.integrable_gammaPDFReal (by positivity) (by linarith)).const_mul _
  conjugate y m θ x _ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    have hcm := cir_componentMarginal_eq_negativeBinomial hδ hγ hσ hτ m θ y
    rw [componentMarginal_apply] at hcm
    rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m x,
      cirPoissonEmission_mul_gammaPDFReal hδ hτ hθ_pos m y x, ← hcm, cirParamUpdate_val,
      cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ (θ.1 + τ) (m + y) x]

private lemma cirPoissonSampleEmission_mul_gammaPDFReal {k : ℕ} {δ τ θ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) (hθ : 0 < θ) (m : ℕ) (y : Fin k → ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      cirPoissonSampleEmission τ x y * gammaPDFReal (δ / 2 + m) θ x =
        C * gammaPDFReal (δ / 2 + (m + ∑ j, y j : ℕ)) (θ + k * τ) x := by
  induction k generalizing m θ with
  | zero => exact ⟨1, fun x ↦ by simp [cirPoissonSampleEmission_apply]⟩
  | succ k ih =>
    obtain ⟨C₀, hC₀⟩ := ih hθ m (fun j : Fin k ↦ y j.castSucc)
    let m' : ℕ := m + ∑ j : Fin k, y j.castSucc
    let θ' : ℝ := θ + k * τ
    have hθ' : 0 < θ' := by dsimp [θ']; positivity
    let C₁ : ℝ := (TauCeti.Probability.negativeBinomialMeasure (δ / 2 + m')
      (θ' / (θ' + τ))).real {y (Fin.last k)}
    refine ⟨C₀ * C₁, fun x ↦ ?_⟩
    rw [cirPoissonSampleEmission_apply, Fin.prod_univ_castSucc, ← cirPoissonSampleEmission_apply,
      Fin.sum_univ_castSucc]
    calc (cirPoissonSampleEmission τ x (fun j : Fin k ↦ y j.castSucc) *
            cirPoissonEmission τ x (y (Fin.last k))) * gammaPDFReal (δ / 2 + m) θ x
        = cirPoissonEmission τ x (y (Fin.last k)) *
            (cirPoissonSampleEmission τ x (fun j : Fin k ↦ y j.castSucc) *
              gammaPDFReal (δ / 2 + m) θ x) := by ring
      _ = C₀ * (cirPoissonEmission τ x (y (Fin.last k)) * gammaPDFReal (δ / 2 + m') θ' x) := by
            rw [hC₀ x]; dsimp [m', θ']; ring
      _ = C₀ * (C₁ * gammaPDFReal (δ / 2 + (m' + y (Fin.last k) : ℕ)) (θ' + τ) x) := by
            rw [cirPoissonEmission_mul_gammaPDFReal hδ hτ hθ' m' (y (Fin.last k)) x]
      _ = _ := by
        have hm_eq : m' + y (Fin.last k) = m + (∑ j : Fin k, y j.castSucc + y (Fin.last k)) := by
          dsimp [m']; omega
        have hθ_eq : θ' + τ = θ + ((k + 1 : ℕ) : ℝ) * τ := by dsimp [θ']; push_cast; ring
        rw [hm_eq, hθ_eq]; ring

/-- Integrable conjugate duality family (`IsIntegrableConjugateDualityFamily`) for $k$ i.i.d.
Poisson observations `cirPoissonSampleEmission τ` collected simultaneously, updating
$m \mapsto m + \sum_{j=1}^k y_j$ and $\theta \mapsto \theta + k\tau$. -/
theorem cir_sample_isIntegrableConjugateDualityFamily (k : ℕ) {δ γ σ τ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hτ : 0 < τ) :
    IsIntegrableConjugateDualityFamily volume cirDomain (cirPriorDensity δ γ σ)
      (cirPoissonSampleEmission (k := k) τ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) 0
      (fun y m ↦ m + ∑ j, y j)
      (fun _ θ ↦ ⟨θ.1 + k * τ, le_add_of_le_of_nonneg θ.2 (mul_nonneg (Nat.cast_nonneg k) hτ.le)⟩)
      where
  measurable_h := (cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ).measurable_h
  nonneg_h := (cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ).nonneg_h
  integrable_g := (cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ).integrable_g
  exists_origin_eq_one :=
    (cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ).exists_origin_eq_one
  integral_g := (cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ).integral_g
  nonneg_f x _ y := Finset.prod_nonneg fun j _ ↦ cirPoissonEmission_nonneg τ x (y j)
  measurable_f y := Finset.measurable_prod Finset.univ fun j _ ↦
    measurable_cirPoissonEmission τ (y j)
  integrable_f_mul_g y m θ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    obtain ⟨C, hC⟩ := cirPoissonSampleEmission_mul_gammaPDFReal hδ hτ hθ_pos m y
    simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m, hC]
    exact (TauCeti.Probability.integrable_gammaPDFReal (by positivity)
      (by positivity : 0 < θ.1 + k * τ)).const_mul C
  conjugate y m θ x _ := by
    have hθ_pos : 0 < θ.1 := lt_of_lt_of_le (div_pos hγ (pow_pos hσ 2)) θ.2
    have hθk : 0 < θ.1 + k * τ := by positivity
    obtain ⟨C, hC⟩ := cirPoissonSampleEmission_mul_gammaPDFReal hδ hτ hθ_pos m y
    have hint : (∫ x', cirPoissonSampleEmission τ x' y *
        (cirDualityFun δ γ σ x' m θ.1 * cirPriorDensity δ γ σ x')) = C := by
      simp_rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m, hC]
      rw [integral_const_mul, integral_gammaPDFReal_eq_one' (by positivity) hθk, mul_one]
    rw [cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ θ.1 m x, hC x, hint,
      cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ (θ.1 + k * τ) (m + ∑ j, y j) x]

end CIRPoissonConjugacy

/-! ### Multiplicative product stability of CIR duality functions -/

section CIRProductStability

/-- Multiplicative closure factor $C_{m, m', \theta, \theta'}$ for products of CIR duality
functions $h(x, m, \theta) h(x, m', \theta')$. -/
def cirProductConst (δ γ σ : ℝ) (m m' : ℕ) (θ θ' : CIRParam γ σ) : ℝ :=
  (Real.Gamma (δ / 2) * Real.Gamma (δ / 2 + (m + m' : ℕ)) /
      (Real.Gamma (δ / 2 + m) * Real.Gamma (δ / 2 + m'))) *
    (γ / σ ^ 2) ^ (-(δ / 2)) *
    (θ.1 ^ (δ / 2 + m) * θ'.1 ^ (δ / 2 + m') /
      (θ.1 + θ'.1 - γ / σ ^ 2) ^ (δ / 2 + (m + m' : ℕ)))

/-- Definitional equality for `cirProductConst`. -/
lemma cirProductConst_def (δ γ σ : ℝ) : cirProductConst δ γ σ = fun m m' θ θ' ↦
    (Real.Gamma (δ / 2) * Real.Gamma (δ / 2 + (m + m' : ℕ)) /
        (Real.Gamma (δ / 2 + m) * Real.Gamma (δ / 2 + m'))) *
      (γ / σ ^ 2) ^ (-(δ / 2)) *
      (θ.1 ^ (δ / 2 + m) * θ'.1 ^ (δ / 2 + m') /
        (θ.1 + θ'.1 - γ / σ ^ 2) ^ (δ / 2 + (m + m' : ℕ))) := by rfl

/-- Pointwise evaluation of `cirProductConst`. -/
@[simp, grind =] lemma cirProductConst_apply (δ γ σ : ℝ) (m m' : ℕ) (θ θ' : CIRParam γ σ) :
    cirProductConst δ γ σ m m' θ θ' =
      (Real.Gamma (δ / 2) * Real.Gamma (δ / 2 + (m + m' : ℕ)) /
          (Real.Gamma (δ / 2 + m) * Real.Gamma (δ / 2 + m'))) *
        (γ / σ ^ 2) ^ (-(δ / 2)) *
        (θ.1 ^ (δ / 2 + m) * θ'.1 ^ (δ / 2 + m') /
          (θ.1 + θ'.1 - γ / σ ^ 2) ^ (δ / 2 + (m + m' : ℕ))) := by rfl

/-- Multiplicative product stability (`IsDualityProductStable`) of the CIR duality family on
`CIRParam γ σ`, combining counts additively $(m, m') \mapsto m + m'$ and shifted rates via
$(\theta, \theta') \mapsto \theta + \theta' - \gamma/\sigma^2$. -/
theorem cir_isDualityProductStable {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ) :
    IsDualityProductStable cirDomain
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1)
      (· + ·) (fun θ θ' ↦ ⟨θ.1 + θ'.1 - γ / σ ^ 2, by linarith [θ.2, θ'.2]⟩)
      (cirProductConst δ γ σ) where
  nonneg_C m m' θ θ' := by
    have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
    have hθ : 0 < θ.1 := lt_of_lt_of_le hβ θ.2
    have hθ' : 0 < θ'.1 := lt_of_lt_of_le hβ θ'.2
    have hsum : 0 < θ.1 + θ'.1 - γ / σ ^ 2 := by linarith [θ.2, θ'.2]
    have := Gamma_pos_of_pos (half_pos hδ)
    have := Gamma_pos_of_pos (by positivity : 0 < δ / 2 + ((m + m' : ℕ) : ℝ))
    have := Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m : ℝ))
    have := Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m' : ℝ))
    have := rpow_pos_of_pos hβ (-(δ / 2))
    have := rpow_pos_of_pos hθ (δ / 2 + m)
    have := rpow_pos_of_pos hθ' (δ / 2 + m')
    have := rpow_pos_of_pos hsum (δ / 2 + (m + m' : ℕ))
    rw [cirProductConst_apply]; positivity
  prod_eq x _ m m' θ θ' := by
    have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
    have hsum : 0 < θ.1 + θ'.1 - γ / σ ^ 2 := by linarith [θ.2, θ'.2]
    have hexp : exp (-((θ.1 - γ / σ ^ 2) * x)) * exp (-((θ'.1 - γ / σ ^ 2) * x)) =
        exp (-((θ.1 + θ'.1 - γ / σ ^ 2 - γ / σ ^ 2) * x)) := by
      rw [← exp_add]; congr 1; ring
    rw [cirDualityFun_apply, cirDualityFun_apply, cirDualityFun_apply, cirProductConst_apply]
    have hgm : Gamma (δ / 2 + m) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hgm' : Gamma (δ / 2 + m') ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hgmm' : Gamma (δ / 2 + (m + m' : ℕ)) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hS : (θ.1 + θ'.1 - γ / σ ^ 2) ^ (δ / 2 + (m + m' : ℕ)) ≠ 0 :=
      (rpow_pos_of_pos hsum _).ne'
    calc Gamma (δ / 2) / Gamma (δ / 2 + m) * (γ / σ ^ 2) ^ (-(δ / 2)) * θ.1 ^ (δ / 2 + m) *
          x ^ m * exp (-((θ.1 - γ / σ ^ 2) * x)) *
          (Gamma (δ / 2) / Gamma (δ / 2 + m') * (γ / σ ^ 2) ^ (-(δ / 2)) *
            θ'.1 ^ (δ / 2 + m') * x ^ m' * exp (-((θ'.1 - γ / σ ^ 2) * x)))
        = (Gamma (δ / 2) * Gamma (δ / 2) / (Gamma (δ / 2 + m) * Gamma (δ / 2 + m'))) *
            ((γ / σ ^ 2) ^ (-(δ / 2)) * (γ / σ ^ 2) ^ (-(δ / 2))) *
            (θ.1 ^ (δ / 2 + m) * θ'.1 ^ (δ / 2 + m')) * (x ^ m * x ^ m') *
            (exp (-((θ.1 - γ / σ ^ 2) * x)) * exp (-((θ'.1 - γ / σ ^ 2) * x))) := by ring
      _ = _ := by
        rw [← pow_add x m m', hexp]
        set S := (θ.1 + θ'.1 - γ / σ ^ 2) ^ (δ / 2 + (m + m' : ℕ))
        set Gm := Gamma (δ / 2 + m)
        set Gm' := Gamma (δ / 2 + m')
        set Gmm' := Gamma (δ / 2 + (m + m' : ℕ))
        field_simp [hgm, hgm', hgmm', hS]

end CIRProductStability

/-! ### One-step CIR Gamma mixture propagation -/

section CIRPropagation

/-- Forward propagation of $\mathrm{Ga}(\delta/2 + m, \gamma/\sigma^2 + k)$ over horizon
$\Delta > 0$ under `cirTransitionDensity` yields the countable Gamma mixture weighted by
`cirBDTransitionProb`. -/
theorem cir_propOp_gammaPDFReal {δ γ σ Δ k : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hΔ : 0 < Δ) (hk : 0 ≤ k) (m : ℕ) (x' : ℝ) :
    propOp volume (cirTransitionDensity δ γ σ) Δ
      (ProbabilityTheory.gammaPDFReal (δ / 2 + m) (γ / σ ^ 2 + k)) x' =
      ∑' n : ℕ, cirBDTransitionProb δ γ σ Δ (γ / σ ^ 2 + k) m n *
        ProbabilityTheory.gammaPDFReal (δ / 2 + n) (γ / σ ^ 2 + k) x' := by
  let θ : CIRParam γ σ := ⟨γ / σ ^ 2 + k, by linarith⟩
  have hfam : ∀ j : ℕ, (fun x ↦ dualityFamilyDensity
        (fun x n (ϑ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x n ϑ.1)
        (cirPriorDensity δ γ σ) x j θ) =
      ProbabilityTheory.gammaPDFReal (δ / 2 + j) (γ / σ ^ 2 + k) := fun j ↦ by
    ext x; rw [dualityFamilyDensity_apply]
    exact cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ (γ / σ ^ 2 + k) j x
  rw [← hfam m, propOp_dualityFamilyDensity (cir_isReversibleSignalDensity hδ hγ hσ)
    (cir_isDiscreteDualProcess hδ hγ hσ) hΔ m θ x']
  exact tsum_congr fun n ↦ by rw [congrFun (hfam n) x']

end CIRPropagation

/-! ### Unconditional end-to-end CIR HMM recursive filtering and algorithm soundness -/

section CIRUnconditionalFiltering

private lemma cir_marginalLikelihood_dualityMixture_pos {δ γ σ τ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hτ : 0 < τ) {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (hw_one : ∑' m, w m = 1) (θ : CIRParam γ σ) (y₀ : ℕ) :
    0 < marginalLikelihood volume (cirPoissonEmission τ)
      (dualityMixture (fun x m (ϑ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m ϑ.1)
        (cirPriorDensity δ γ σ) w θ) y₀ := by
  have h1 := cir_isReversibleSignalDensity hδ hγ hσ
  have h2 := cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ
  let h : ℝ → ℕ → CIRParam γ σ → ℝ := fun x m ϑ ↦ cirDualityFun δ γ σ x m ϑ.1
  have hex_pos : ∃ m₀ : ℕ, 0 < w m₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ m, w m = 0 := fun m ↦ le_antisymm (hnone m) (hw_nn m)
    simp [hzero] at hw_one
  obtain ⟨m₀, hm₀⟩ := hex_pos
  let mix := dualityMixture h (cirPriorDensity δ γ σ) w θ
  have hmix_int : Integrable mix := integrable_dualityMixture_of_integrable h1 h2 hw_nn hw_sum θ
  have hprod_int : Integrable (fun x ↦ cirPoissonEmission τ x y₀ * mix x) := by
    refine hmix_int.mono'
      ((measurable_cirPoissonEmission τ y₀).aestronglyMeasurable.mul
        hmix_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cirPoissonEmission_nonneg τ x y₀),
      abs_of_nonneg (dualityMixture_nonneg_of_integrable h1 h2 hw_nn θ x)]
    exact mul_le_of_le_one_left (dualityMixture_nonneg_of_integrable h1 h2 hw_nn θ x)
      (cirPoissonEmission_le_one τ x y₀)
  have hterm_int : Integrable (fun x ↦ w m₀ * (cirPoissonEmission τ x y₀ *
      (h x m₀ θ * cirPriorDensity δ γ σ x))) :=
    (h2.integrable_f_mul_g y₀ m₀ θ).const_mul (w m₀)
  have hae_le : ∀ᵐ x ∂volume, w m₀ * (cirPoissonEmission τ x y₀ *
      (h x m₀ θ * cirPriorDensity δ γ σ x)) ≤ cirPoissonEmission τ x y₀ * mix x := by
    filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hw_nn hw_sum θ] with x hx
    have hle_mix : w m₀ * (h x m₀ θ * cirPriorDensity δ γ σ x) ≤ mix x := by
      dsimp [mix]
      rw [dualityMixture_apply]
      have hterm : w m₀ * (h x m₀ θ * cirPriorDensity δ γ σ x) =
          w m₀ * dualityFamilyDensity h (cirPriorDensity δ γ σ) x m₀ θ := by
        rw [dualityFamilyDensity_apply]
      rw [hterm]
      exact hx.le_tsum m₀ fun m _ ↦ mul_nonneg (hw_nn m)
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)
    calc w m₀ * (cirPoissonEmission τ x y₀ * (h x m₀ θ * cirPriorDensity δ γ σ x))
        = cirPoissonEmission τ x y₀ * (w m₀ * (h x m₀ θ * cirPriorDensity δ γ σ x)) := by ring
      _ ≤ cirPoissonEmission τ x y₀ * mix x :=
            mul_le_mul_of_nonneg_left hle_mix (cirPoissonEmission_nonneg τ x y₀)
  have hint_le := integral_mono_ae hterm_int hprod_int hae_le
  rw [integral_const_mul, ← componentMarginal_apply (h := h), ← marginalLikelihood_apply] at hint_le
  exact lt_of_lt_of_le (mul_pos hm₀ (cir_componentMarginal_pos hδ hγ hσ hτ m₀ θ y₀)) hint_le

/-- Unconditional strict positivity $\mu_{\nu_{k|0:k-1}}(y_k) > 0$ of every predictive marginal
likelihood in the CIR Poisson–Gamma hidden Markov model for any observation sequence $y$ and step
$k \in \mathbb{N}$. -/
theorem cir_marginalLikelihood_pred_pos {δ γ σ τ Δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : 0 < τ) (hΔ : 0 < Δ) (y : ℕ → ℕ) (k : ℕ) :
    0 < marginalLikelihood volume (cirPoissonEmission τ)
      (hmmPredDensity volume (cirTransitionDensity δ γ σ) (cirPoissonEmission τ) Δ
        (cirPriorDensity δ γ σ) y k) (y k) := by
  refine Nat.strong_induction_on k fun j ih ↦ ?_
  rcases j with _ | i
  · rw [hmmPredDensity_zero]
    let h : ℝ → ℕ → CIRParam γ σ → ℝ := fun x m ϑ ↦ cirDualityFun δ γ σ x m ϑ.1
    have heq : cirPriorDensity δ γ σ =
        fun x ↦ h x 0 (cirInitParam γ σ) * cirPriorDensity δ γ σ x := by
      ext x; dsimp [h]; rw [cirInitParam_coe, cirDualityFun_zero_priorRate hδ hγ hσ x, one_mul]
    rw [heq, marginalLikelihood_apply, ← componentMarginal_apply (h := h)]
    exact cir_componentMarginal_pos hδ hγ hσ hτ 0 (cirInitParam γ σ) (y 0)
  · have h1 := cir_isReversibleSignalDensity hδ hγ hσ
    have h2 := cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ
    have h3 := cir_isDiscreteDualProcess hδ hγ hσ
    have hθ₀ : ∀ x ∈ cirDomain, cirDualityFun δ γ σ x 0 (cirInitParam γ σ).1 = 1 :=
      fun x _ ↦ cirDualityFun_zero_priorRate hδ hγ hσ x
    obtain ⟨_, _, _, _, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ :=
      hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i
        (fun l hl ↦ ih l (Nat.lt_succ_of_le hl))
    obtain ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, _⟩ :=
      cor_recursive_filtering_of_integrable h1 h2 h3 hΔ (cirPriorDensity δ γ σ)
        (cirInitParam γ σ) y i hwF_nn hwF_sum hwF_one (Eventually.of_forall hF_eq)
    rw [funext hP_eq]
    exact cir_marginalLikelihood_dualityMixture_pos hδ hγ hσ hτ hwP_nn hwP_sum hwP_one _ _

/-- **Unconditional CIR Exact Gamma-Mixture Recursive Filtering**: for all $\delta, \gamma,
\sigma, \tau, \Delta > 0$, every observation sequence $y : \mathbb{N} \to \mathbb{N}$, and every
step $i \in \mathbb{N}$ (with zero auxiliary marginal-likelihood hypotheses), the predictive
density $\nu_{i|0:i-1}$ and filtering density $\nu_{i|0:i}$ are exact normalized countable Gamma
mixtures at rates $\gamma/\sigma^2 + i\tau$ and $\gamma/\sigma^2 + (i + 1)\tau$. -/
theorem cir_hmmFilterDensity_eq_gamma_mixture {δ γ σ τ Δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hΔ : 0 < Δ) (y : ℕ → ℕ) (i : ℕ) :
    let h := fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1
    let pDual := fun t (θ : CIRParam γ σ) m n ↦ cirBDTransitionProb δ γ σ t θ.1 m n
    let wPred := forwardPredWeights volume (cirPoissonEmission τ) h (cirPriorDensity δ γ σ) 0
      (fun y₀ m ↦ m + y₀) (cirParamUpdate hτ.le) (fun _ θ ↦ θ) pDual Δ (cirInitParam γ σ) y i
    let wFilt := forwardWeights volume (cirPoissonEmission τ) h (cirPriorDensity δ γ σ) 0
      (fun y₀ m ↦ m + y₀) (cirParamUpdate hτ.le) (fun _ θ ↦ θ) pDual Δ (cirInitParam γ σ) y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x : ℝ, hmmPredDensity volume (cirTransitionDensity δ γ σ) (cirPoissonEmission τ) Δ
        (cirPriorDensity δ γ σ) y i x =
      ∑' m : ℕ, wPred m * ProbabilityTheory.gammaPDFReal (δ / 2 + m) (γ / σ ^ 2 + i * τ) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x : ℝ, hmmFilterDensity volume (cirTransitionDensity δ γ σ) (cirPoissonEmission τ) Δ
        (cirPriorDensity δ γ σ) y i x =
      ∑' m : ℕ, wFilt m *
        ProbabilityTheory.gammaPDFReal (δ / 2 + m) (γ / σ ^ 2 + (i + 1 : ℕ) * τ) x := by
  dsimp only
  have h1 := cir_isReversibleSignalDensity hδ hγ hσ
  have h2 := cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ
  have h3 := cir_isDiscreteDualProcess hδ hγ hσ
  have hθ₀ : ∀ x ∈ cirDomain, cirDualityFun δ γ σ x 0 (cirInitParam γ σ).1 = 1 :=
    fun x _ ↦ cirDualityFun_zero_priorRate hδ hγ hσ x
  obtain ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ :=
    hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i
      (fun k _ ↦ cir_marginalLikelihood_pred_pos hδ hγ hσ hτ hΔ y k)
  obtain ⟨hθP, hθF⟩ := cir_forwardParam_closedForm (γ := γ) (σ := σ) hτ.le Δ y i
  refine ⟨hwP_nn, hwP_sum, hwP_one, fun x ↦ ?_, hwF_nn, hwF_sum, hwF_one, fun x ↦ ?_⟩
  · rw [hP_eq x, dualityMixture_apply]
    refine tsum_congr fun m ↦ congrArg (_ * ·) ?_
    rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ _ m x, hθP]
  · rw [hF_eq x, dualityMixture_apply]
    refine tsum_congr fun m ↦ congrArg (_ * ·) ?_
    rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ _ m x, hθF]

/-- **Unconditional Soundness of the CIR Active-Support Filtering Algorithm**: for all
$\delta, \gamma, \sigma, \tau, \Delta > 0$, every observation stream $y : \mathbb{N} \to
\mathbb{N}$, and every step $i \in \mathbb{N}$, `filteringAlg` computes the exact rate parameter
$\gamma/\sigma^2 + (i + 1)\tau$, exact mixture weights, exact positive support, and exact
filtering density as a sum over active Gamma components. -/
theorem cir_filteringAlg_sound {δ γ σ τ Δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hτ : 0 < τ) (hΔ : 0 < Δ) (y : ℕ → ℕ) (i : ℕ) :
    let h := fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1
    let pDual := fun t (θ : CIRParam γ σ) m n ↦ cirBDTransitionProb δ γ σ t θ.1 m n
    let st := filteringAlg volume (cirPoissonEmission τ) h (cirPriorDensity δ γ σ) 0
      (fun y₀ m ↦ m + y₀) (cirParamUpdate hτ.le) (fun _ θ ↦ θ) pDual Δ (cirInitParam γ σ) y i
    let wFilt := forwardWeights volume (cirPoissonEmission τ) h (cirPriorDensity δ γ σ) 0
      (fun y₀ m ↦ m + y₀) (cirParamUpdate hτ.le) (fun _ θ ↦ θ) pDual Δ (cirInitParam γ σ) y i
    st.param.1 = γ / σ ^ 2 + (i + 1 : ℕ) * τ ∧
    st.weights = wFilt ∧
    st.support = activeSupport wFilt ∧
    ∀ x : ℝ, hmmFilterDensity volume (cirTransitionDensity δ γ σ) (cirPoissonEmission τ) Δ
        (cirPriorDensity δ γ σ) y i x =
      ∑' m : st.support, st.weights m *
        ProbabilityTheory.gammaPDFReal (δ / 2 + m.1) st.param.1 x := by
  dsimp only
  have h1 := cir_isReversibleSignalDensity hδ hγ hσ
  have h2 := cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ
  have h3 := cir_isDiscreteDualProcess hδ hγ hσ
  have hθ₀ : ∀ x ∈ cirDomain, cirDualityFun δ γ σ x 0 (cirInitParam γ σ).1 = 1 :=
    fun x _ ↦ cirDualityFun_zero_priorRate hδ hγ hσ x
  obtain ⟨hparam, hweights, hsupp, hdens⟩ :=
    filteringAlg_sound_of_integrable h1 h2 h3 hΔ hθ₀ y i
      (fun k _ ↦ cir_marginalLikelihood_pred_pos hδ hγ hσ hτ hΔ y k)
  obtain ⟨_, hθF⟩ := cir_forwardParam_closedForm (γ := γ) (σ := σ) hτ.le Δ y i
  refine ⟨by rw [hparam, hθF], hweights, hsupp, fun x ↦ ?_⟩
  rw [hdens x]
  refine tsum_congr fun m ↦ congrArg (_ * ·) ?_
  rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ _ m.1 x]

/-- **Unconditional CIR Exact Gamma-Mixture Marginal Smoothing**: for all $\delta, \gamma, \sigma,
\tau, \Delta > 0$, every observation stream $y : \mathbb{N} \to \mathbb{N}$, and every $i < n$,
`hmmSmoothDensity` on `cirTransitionDensity δ γ σ` and `cirPoissonEmission τ` is an exact
normalized countable mixture of $\mathrm{Ga}(\delta/2 + m_1 + m_2, \gamma/\sigma^2 + (n + 1)\tau)$
over $(m_1, m_2) \in \mathbb{N} \times \mathbb{N}$. -/
theorem cir_hmmSmoothDensity_eq_gamma_mixture {δ γ σ τ Δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hΔ : 0 < Δ) (y : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    let wSmooth := smoothingWeights volume (cirPoissonEmission τ)
      (fun x m (θ : CIRParam γ σ) ↦ cirDualityFun δ γ σ x m θ.1) (cirPriorDensity δ γ σ) 0
      (fun y₀ m ↦ m + y₀) (cirParamUpdate hτ.le) (fun _ θ ↦ θ)
      (fun t (θ : CIRParam γ σ) m k ↦ cirBDTransitionProb δ γ σ t θ.1 m k)
      (cirProductConst δ γ σ) Δ (cirInitParam γ σ) y n i
    (∀ p : ℕ × ℕ, 0 ≤ wSmooth p) ∧ Summable wSmooth ∧ (∑' p : ℕ × ℕ, wSmooth p = 1) ∧
    ∀ x : ℝ, hmmSmoothDensity volume (cirTransitionDensity δ γ σ) (cirPoissonEmission τ) Δ
        (cirPriorDensity δ γ σ) y n i x =
      ∑' p : ℕ × ℕ, wSmooth p *
        ProbabilityTheory.gammaPDFReal (δ / 2 + (p.1 + p.2 : ℕ))
          (γ / σ ^ 2 + (n + 1 : ℕ) * τ) x := by
  dsimp only
  have h1 := cir_isReversibleSignalDensity hδ hγ hσ
  have h2 := cir_isIntegrableConjugateDualityFamily hδ hγ hσ hτ
  have h3 := cir_isDiscreteDualProcess hδ hγ hσ
  have h4 := cir_isDualityProductStable hδ hγ hσ
  have hθ₀ : ∀ x ∈ cirDomain, cirDualityFun δ γ σ x 0 (cirInitParam γ σ).1 = 1 :=
    fun x _ ↦ cirDualityFun_zero_priorRate hδ hγ hσ x
  obtain ⟨hw_nn, hw_sum, hw_one, hsm⟩ := prop_smoothing_of_integrable h1 h2 h3 h4 hΔ hθ₀ y hi
    (fun k _ ↦ cir_marginalLikelihood_pred_pos hδ hγ hσ hτ hΔ y k)
  have hθB := cir_backwardPredParam_closedForm (γ := γ) (σ := σ) hτ.le Δ y hi.le
  obtain ⟨_, hθF⟩ := cir_forwardParam_closedForm (γ := γ) (σ := σ) hτ.le Δ y i
  have hrate : (backwardPredParam (cirParamUpdate hτ.le) (fun _ θ ↦ θ) Δ (cirInitParam γ σ) y n i).1
      + (forwardParam (cirParamUpdate hτ.le) (fun _ θ ↦ θ) Δ (cirInitParam γ σ) y i).1
      - γ / σ ^ 2 = γ / σ ^ 2 + (n + 1 : ℕ) * τ := by
    rw [hθB, hθF, Nat.cast_sub hi.le]; push_cast; ring
  refine ⟨hw_nn, hw_sum, hw_one, fun x ↦ ?_⟩
  rw [hsm x]; refine tsum_congr fun p ↦ congrArg (_ * ·) ?_
  rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal hδ hγ hσ _ (p.1 + p.2) x]
  dsimp only; rw [hrate]

end CIRUnconditionalFiltering

end Papers.arxiv_2310_00599

end
