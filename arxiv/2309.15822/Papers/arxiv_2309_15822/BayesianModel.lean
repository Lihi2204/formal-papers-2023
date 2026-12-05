module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Sewell, "Methods of self-assessment
   of confidence for secondary school maths students, and the benefits or otherwise of using
   such methods", arXiv:2309.15822 (v1), https://arxiv.org/abs/2309.15822. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2309_15822.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Hierarchical Bayesian Generative Model for Foster's SAC Experiment

Formalizes Sections 3.1–3.4 and 3.6.1 of `arXiv:2309.15822v1`, including:
* the resistive ammeter radiated-power measurement sensitivity $dW/dI = 2 I R$ and induced
  Jeffreys prior density proportional to $|I|$ (`ms.tex:441-455`);
* the hierarchical generative model (`ms.tex:552-604`) consisting of Binomial test-mark
  likelihoods, Beta student-ability mixtures, categorical component indicators, symmetric
  Dirichlet mixing-weight densities with $\gamma_k = \mu / K$, the conjugate `proBeta` prior
  density on $(\alpha, \beta)$ and its joint log-concavity (`ms.tex:638`), and the normalized
  geometric prior on the component count $K \ge 1$;
* student log-odds, inter-test log-odds gain, class mean log-odds gain (`ms.tex:651-653`,
  `ms.tex:743-744`), and the validity of the paper's hyperparameter choice (`ms.tex:603-604`).

All results are proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2309_15822.ammeterRadiatedPower`,
  `Papers.arxiv_2309_15822.hasDerivAt_ammeterRadiatedPower`,
  `Papers.arxiv_2309_15822.ammeterJeffreysDensity`,
  `Papers.arxiv_2309_15822.ammeterJeffreysDensity_eq`: resistive ammeter power law and
  Jeffreys prior density.
* `Papers.arxiv_2309_15822.binomialMarkPMF`,
  `Papers.arxiv_2309_15822.sum_binomialMarkPMF_eq_one`: Binomial test-score probability mass
  function and normalization.
* `Papers.arxiv_2309_15822.betaAbilityPDF`,
  `Papers.arxiv_2309_15822.betaAbilityPDF_of_mem_unitIoo`,
  `Papers.arxiv_2309_15822.lintegral_betaAbilityPDF_eq_one`: Beta prior density on student
  ability $p \in (0, 1)$ and unit-integral normalization.
* `Papers.arxiv_2309_15822.categoricalComponentPMF`,
  `Papers.arxiv_2309_15822.symmetricDirichletSimplexDensity`: categorical component PMF and
  symmetric Dirichlet density on the $K$-simplex.
* `Papers.arxiv_2309_15822.proBetaUnnormDensity`,
  `Papers.arxiv_2309_15822.proBetaUnnormDensity_pos`,
  `Papers.arxiv_2309_15822.concaveOn_log_proBetaUnnormDensity`: conjugate `proBeta` density
  and joint log-concavity on $(0, \infty)^2$.
* `Papers.arxiv_2309_15822.geometricComponentCountPMF`,
  `Papers.arxiv_2309_15822.hasSum_geometricComponentCountPMF`: normalized geometric prior on
  component count $K \ge 1$.
* `Papers.arxiv_2309_15822.studentLogOdds`, `Papers.arxiv_2309_15822.studentLogOddsGain`,
  `Papers.arxiv_2309_15822.classMeanLogOddsGain`,
  `Papers.arxiv_2309_15822.ValidModelHyperparams`,
  `Papers.arxiv_2309_15822.paperDefaultHyperparams_valid`: log-odds gain statistics and
  hyperparameter validity.

## Source correspondence
* `ms.tex`: Section 3.1 (`ms.tex:441-455`), Section 3.2
  (`ms.tex:552-599`), Section 3.3 (`ms.tex:603-604`), Section 3.4 (`ms.tex:638`,
  `ms.tex:651-653`), Section 3.6.1 (`ms.tex:743-744`).
-/

@[expose] public section

namespace Papers.arxiv_2309_15822

open scoped ENNReal Topology
open MeasureTheory Set

/-! ### Section 3.1: Resistive Ammeter Power Sensitivity and Jeffreys Prior -/

/-- Steady-state radiated heat power $W(I) = I^2 R$ of a resistive wire of constant resistance
$R$ carrying current $I$ (`ms.tex:446-450`). -/
def ammeterRadiatedPower (R I : ℝ) : ℝ :=
  I ^ 2 * R

/-- Unfolding lemma for `ammeterRadiatedPower`. -/
lemma ammeterRadiatedPower_def (R I : ℝ) :
    ammeterRadiatedPower R I = I ^ 2 * R :=
  rfl

/-- Evaluation lemma for `ammeterRadiatedPower`. -/
@[simp] lemma ammeterRadiatedPower_apply (R I : ℝ) :
    ammeterRadiatedPower R I = I ^ 2 * R :=
  rfl

/-- Measurement sensitivity $dW/dI = 2 I R$ of radiated heat power with respect to current
(`ms.tex:449`). -/
lemma hasDerivAt_ammeterRadiatedPower (R I : ℝ) :
    HasDerivAt (ammeterRadiatedPower R) (2 * I * R) I := by
  have hfun : (fun y : ℝ ↦ y ^ 2 * R) = ammeterRadiatedPower R := by
    ext y
    simp [ammeterRadiatedPower_apply]
  rw [← hfun]
  convert ((hasDerivAt_pow 2 I).mul_const R) using 1
  ring

/-- Induced Jeffreys prior density $|dW/dI| / \sigma = |2 I R| / \sigma$ for a Gaussian power
measurement with constant standard deviation $\sigma > 0$ (`ms.tex:444-453`). -/
noncomputable def ammeterJeffreysDensity (R σ I : ℝ) : ℝ :=
  |2 * I * R| / σ

/-- Unfolding lemma for `ammeterJeffreysDensity`. -/
lemma ammeterJeffreysDensity_def (R σ I : ℝ) :
    ammeterJeffreysDensity R σ I = |2 * I * R| / σ :=
  rfl

/-- Evaluation lemma for `ammeterJeffreysDensity`. -/
@[simp] lemma ammeterJeffreysDensity_apply (R σ I : ℝ) :
    ammeterJeffreysDensity R σ I = |2 * I * R| / σ :=
  rfl

/-- For $R > 0$ and $\sigma > 0$, the induced Jeffreys prior density is proportional to $|I|$,
with proportionality constant $2 R / \sigma$ (`ms.tex:451-452`). -/
lemma ammeterJeffreysDensity_eq {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (I : ℝ) :
    ammeterJeffreysDensity R σ I = (2 * R / σ) * |I| := by
  have h2R : 0 < 2 * R := mul_pos two_pos hR
  calc
    ammeterJeffreysDensity R σ I = |2 * R * I| / σ := by
      rw [ammeterJeffreysDensity_apply]
      ring_nf
    _ = (2 * R * |I|) / σ := by
      rw [abs_mul, abs_of_pos h2R]
    _ = (2 * R / σ) * |I| := by
      field_simp [hσ.ne']

/-! ### Section 3.2: Hierarchical Generative Model Components -/

/-- Binomial test-mark probability mass function $P(n \mid N, p) = \binom{N}{n} p^n (1 - p)^{N - n}$
(`ms.tex:552-553`, `ms.tex:597-599`). -/
def binomialMarkPMF (N n : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose N n : ℝ) * p ^ n * (1 - p) ^ (N - n)

/-- Unfolding lemma for `binomialMarkPMF`. -/
lemma binomialMarkPMF_def (N n : ℕ) (p : ℝ) :
    binomialMarkPMF N n p = (Nat.choose N n : ℝ) * p ^ n * (1 - p) ^ (N - n) :=
  rfl

/-- Evaluation lemma for `binomialMarkPMF`. -/
@[simp] lemma binomialMarkPMF_apply (N n : ℕ) (p : ℝ) :
    binomialMarkPMF N n p = (Nat.choose N n : ℝ) * p ^ n * (1 - p) ^ (N - n) :=
  rfl

/-- Nonnegativity of `binomialMarkPMF` for $p \in [0, 1]$. -/
lemma binomialMarkPMF_nonneg {N n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialMarkPMF N n p := by
  rw [binomialMarkPMF_apply]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 n))
    (pow_nonneg (sub_nonneg.mpr hp1) (N - n))

/-- Normalization $\sum_{n = 0}^N P(n \mid N, p) = 1$ of the Binomial test-mark PMF
(`ms.tex:597-599`). -/
lemma sum_binomialMarkPMF_eq_one (N : ℕ) (p : ℝ) :
    ∑ n ∈ Finset.range (N + 1), binomialMarkPMF N n p = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  simpa [binomialMarkPMF_apply, mul_comm, mul_left_comm, mul_assoc] using h.symm

/-- Beta prior probability density function $P(p \mid \alpha, \beta)$ on student ability
$p \in (0, 1)$ (`ms.tex:593-596`). -/
noncomputable def betaAbilityPDF (α β p : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal α β p

/-- Unfolding lemma for `betaAbilityPDF`. -/
lemma betaAbilityPDF_def (α β p : ℝ) :
    betaAbilityPDF α β p = ProbabilityTheory.betaPDFReal α β p :=
  rfl

/-- Evaluation lemma for `betaAbilityPDF`. -/
@[simp] lemma betaAbilityPDF_apply (α β p : ℝ) :
    betaAbilityPDF α β p = ProbabilityTheory.betaPDFReal α β p :=
  rfl

/-- Explicit Gamma-function formula for `betaAbilityPDF` on $p \in (0, 1)$ (`ms.tex:595-596`). -/
lemma betaAbilityPDF_of_mem_unitIoo {α β p : ℝ} (hp : p ∈ unitIoo) :
    betaAbilityPDF α β p =
      (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
        p ^ (α - 1) * (1 - p) ^ (β - 1) := by
  have hp' : 0 < p ∧ p < 1 := hp
  rw [betaAbilityPDF_apply, ProbabilityTheory.betaPDFReal, ite_eq_left hp',
    ProbabilityTheory.beta, one_div_div]

/-- Unit Lebesgue integral normalization of `betaAbilityPDF` for $\alpha, \beta > 0$. -/
lemma lintegral_betaAbilityPDF_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ p, ENNReal.ofReal (betaAbilityPDF α β p) = 1 :=
  ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ

/-- Categorical mixture-component PMF $P(k \mid q) = q_k$ (`ms.tex:591-592`). -/
def categoricalComponentPMF {K : ℕ} (q : Fin K → ℝ) (k : Fin K) : ℝ :=
  q k

/-- Unfolding lemma for `categoricalComponentPMF`. -/
lemma categoricalComponentPMF_def {K : ℕ} (q : Fin K → ℝ) (k : Fin K) :
    categoricalComponentPMF q k = q k :=
  rfl

/-- Evaluation lemma for `categoricalComponentPMF`. -/
@[simp] lemma categoricalComponentPMF_apply {K : ℕ} (q : Fin K → ℝ) (k : Fin K) :
    categoricalComponentPMF q k = q k :=
  rfl

/-- Normalization of `categoricalComponentPMF` when mixing weights sum to $1$. -/
lemma sum_categoricalComponentPMF_eq_one {K : ℕ} {q : Fin K → ℝ} (hq : ∑ k, q k = 1) :
    ∑ k, categoricalComponentPMF q k = 1 :=
  hq

/-- Symmetric Dirichlet simplex density with concentration vector $\gamma_k = \mu / K$
(`ms.tex:567-572`, `ms.tex:587-590`). -/
noncomputable def symmetricDirichletSimplexDensity {K : ℕ} (μ : ℝ) (q : Fin K → ℝ) : ℝ :=
  (1 / Real.sqrt K) * (Real.Gamma μ / (Real.Gamma (μ / K)) ^ K) *
    ∏ k : Fin K, q k ^ (μ / K - 1)

/-- Unfolding lemma for `symmetricDirichletSimplexDensity`. -/
lemma symmetricDirichletSimplexDensity_def {K : ℕ} (μ : ℝ) (q : Fin K → ℝ) :
    symmetricDirichletSimplexDensity μ q =
      (1 / Real.sqrt K) * (Real.Gamma μ / (Real.Gamma (μ / K)) ^ K) *
        ∏ k : Fin K, q k ^ (μ / K - 1) :=
  rfl

/-- Evaluation lemma for `symmetricDirichletSimplexDensity`. -/
@[simp] lemma symmetricDirichletSimplexDensity_apply {K : ℕ} (μ : ℝ) (q : Fin K → ℝ) :
    symmetricDirichletSimplexDensity μ q =
      (1 / Real.sqrt K) * (Real.Gamma μ / (Real.Gamma (μ / K)) ^ K) *
        ∏ k : Fin K, q k ^ (μ / K - 1) :=
  rfl

/-- Positivity of `symmetricDirichletSimplexDensity` on the interior of the $K$-simplex for
$K \ge 1$ and $\mu > 0$. -/
lemma symmetricDirichletSimplexDensity_pos {K : ℕ} (hK : 0 < K) {μ : ℝ} (hμ : 0 < μ)
    {q : Fin K → ℝ} (hq : ∀ k, 0 < q k) :
    0 < symmetricDirichletSimplexDensity μ q := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [symmetricDirichletSimplexDensity_apply]
  refine mul_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hK')) ?_) ?_
  · exact div_pos (Real.Gamma_pos_of_pos hμ)
      (pow_pos (Real.Gamma_pos_of_pos (div_pos hμ hK')) K)
  · exact Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hq k) _

/-! ### Conjugate `proBeta` Prior and Joint Log-Concavity (`ms.tex:561-564`, `638`) -/

/-- Unnormalized density of the conjugate `proBeta` prior on Beta shape parameters
$(\alpha, \beta) \in (0, \infty)^2$ (`ms.tex:561-564`, `ms.tex:584-586`). -/
noncomputable def proBetaUnnormDensity (κ a b α β : ℝ) : ℝ :=
  (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) ^ κ *
    a ^ (κ * (α - 1)) * b ^ (κ * (β - 1))

/-- Unfolding lemma for `proBetaUnnormDensity`. -/
lemma proBetaUnnormDensity_def (κ a b α β : ℝ) :
    proBetaUnnormDensity κ a b α β =
      (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) ^ κ *
        a ^ (κ * (α - 1)) * b ^ (κ * (β - 1)) :=
  rfl

/-- Evaluation lemma for `proBetaUnnormDensity`. -/
@[simp] lemma proBetaUnnormDensity_apply (κ a b α β : ℝ) :
    proBetaUnnormDensity κ a b α β =
      (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) ^ κ *
        a ^ (κ * (α - 1)) * b ^ (κ * (β - 1)) :=
  rfl

/-- Positivity of `proBetaUnnormDensity` on $(0, \infty)^2$ for $a, b > 0$. -/
lemma proBetaUnnormDensity_pos {κ a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) :
    0 < proBetaUnnormDensity κ a b α β := by
  rw [proBetaUnnormDensity_apply]
  have hGamma : 0 < Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β) :=
    div_pos (Real.Gamma_pos_of_pos (add_pos hα hβ))
      (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hGamma κ) (Real.rpow_pos_of_pos ha _))
    (Real.rpow_pos_of_pos hb _)

private noncomputable def betaKernel (α β x : ℝ) : ℝ :=
  x ^ (α - 1) * (1 - x) ^ (β - 1)

private lemma betaKernel_nonneg {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ betaKernel α β x :=
  mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

private lemma continuousOn_betaKernel (α β : ℝ) :
    ContinuousOn (betaKernel α β) (Ioo (0 : ℝ) 1) := by
  unfold betaKernel
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne'

private lemma integrableOn_betaKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (betaKernel α β) (Ioo (0 : ℝ) 1) := by
  have hint := (Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
    (by simpa using hα) (by simpa using hβ)).1
  have hre : IntegrableOn (fun x : ℝ ↦ ((x : ℂ) ^ ((α : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((β : ℂ) - 1)).re) (Ioo 0 1) :=
    hint.re.mono_set Ioo_subset_Ioc_self
  refine hre.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  have hx1 : (0 : ℝ) < x := hx.1
  have hx2 : (0 : ℝ) < 1 - x := sub_pos.mpr hx.2
  have hc1 : (x : ℂ) ^ ((α : ℂ) - 1) = ((x ^ (α - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1.le]
  have hc2 : (1 - (x : ℂ)) ^ ((β : ℂ) - 1) = (((1 - x) ^ (β - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.ofReal_cpow hx2.le]
  simp [betaKernel, hc1, hc2, ← Complex.ofReal_mul]

private lemma beta_eq_integral_betaKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β = ∫ x in Ioo (0 : ℝ) 1, betaKernel α β x := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx1 : (0 : ℝ) ≤ x := hx.1.le
    have hx2 : (0 : ℝ) ≤ 1 - x := sub_nonneg.mpr hx.2
    have hc1 : (x : ℂ) ^ ((α : ℂ) - 1) = ((x ^ (α - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
    have hc2 : (1 - (x : ℂ)) ^ ((β : ℂ) - 1) = (((1 - x) ^ (β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow hx2]
    simp [betaKernel, hc1, hc2, ← Complex.ofReal_mul]
  · exact (Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
      (by simpa using hα) (by simpa using hβ)).1

private lemma beta_rpow_convex_step {α₁ β₁ α₂ β₂ t₁ t₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : t₁ + t₂ = 1) :
    ProbabilityTheory.beta (t₁ * α₁ + t₂ * α₂) (t₁ * β₁ + t₂ * β₂) ≤
      (ProbabilityTheory.beta α₁ β₁) ^ t₁ * (ProbabilityTheory.beta α₂ β₂) ^ t₂ := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hα : 0 < t₁ * α₁ + t₂ * α₂ := add_pos (mul_pos ht₁ hα₁) (mul_pos ht₂ hα₂)
  have hβ : 0 < t₁ * β₁ + t₂ * β₂ := add_pos (mul_pos ht₁ hβ₁) (mul_pos ht₂ hβ₂)
  set p : ℝ := 1 / t₁
  set q : ℝ := 1 / t₂
  have hp1 : 1 < p := by
    rw [one_lt_div ht₁]
    linarith
  have hq1 : 1 < q := by
    rw [one_lt_div ht₂]
    linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    simp [p, q, ht]
  set f : ℝ → ℝ := fun x ↦ (betaKernel α₁ β₁ x) ^ t₁
  set g : ℝ → ℝ := fun x ↦ (betaKernel α₂ β₂ x) ^ t₂
  have hf_meas : AEStronglyMeasurable f μ :=
    ((continuousOn_betaKernel α₁ β₁).rpow_const fun _ _ ↦ Or.inr ht₁.le).aestronglyMeasurable
      measurableSet_Ioo
  have hg_meas : AEStronglyMeasurable g μ :=
    ((continuousOn_betaKernel α₂ β₂).rpow_const fun _ _ ↦ Or.inr ht₂.le).aestronglyMeasurable
      measurableSet_Ioo
  have hf_nonneg : 0 ≤ᵐ[μ] f := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    exact Real.rpow_nonneg (betaKernel_nonneg hx) t₁
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    exact Real.rpow_nonneg (betaKernel_nonneg hx) t₂
  have hfp_eq : ∀ᵐ x ∂μ, f x ^ p = betaKernel α₁ β₁ x := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    dsimp [f, p]
    rw [← Real.rpow_mul (betaKernel_nonneg hx), mul_one_div_cancel ht₁.ne', Real.rpow_one]
  have hgq_eq : ∀ᵐ x ∂μ, g x ^ q = betaKernel α₂ β₂ x := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    dsimp [g, q]
    rw [← Real.rpow_mul (betaKernel_nonneg hx), mul_one_div_cancel ht₂.ne', Real.rpow_one]
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ := by
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    rw [← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    refine (integrableOn_betaKernel hα₁ hβ₁).congr_fun_ae ?_
    filter_upwards [hf_nonneg, hfp_eq] with x hxf hx_eq
    rw [Real.norm_of_nonneg hxf, hx_eq]
  have hg_memLp : MemLp g (ENNReal.ofReal q) μ := by
    have hq_pos : 0 < q := zero_lt_one.trans hq1
    rw [← integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    refine (integrableOn_betaKernel hα₂ hβ₂).congr_fun_ae ?_
    filter_upwards [hg_nonneg, hgq_eq] with x hxg hx_eq
    rw [Real.norm_of_nonneg hxg, hx_eq]
  have hfg_eq : ∀ᵐ x ∂μ, betaKernel (t₁ * α₁ + t₂ * α₂) (t₁ * β₁ + t₂ * β₂) x = f x * g x := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    have hx1 : 0 < x := hx.1
    have hx2 : 0 < 1 - x := sub_pos.mpr hx.2
    have hα_exp : t₁ * α₁ + t₂ * α₂ - 1 = (α₁ - 1) * t₁ + (α₂ - 1) * t₂ := by
      calc
        t₁ * α₁ + t₂ * α₂ - 1 = t₁ * α₁ + t₂ * α₂ - (t₁ + t₂) := by rw [ht]
        _ = (α₁ - 1) * t₁ + (α₂ - 1) * t₂ := by ring
    have hβ_exp : t₁ * β₁ + t₂ * β₂ - 1 = (β₁ - 1) * t₁ + (β₂ - 1) * t₂ := by
      calc
        t₁ * β₁ + t₂ * β₂ - 1 = t₁ * β₁ + t₂ * β₂ - (t₁ + t₂) := by rw [ht]
        _ = (β₁ - 1) * t₁ + (β₂ - 1) * t₂ := by ring
    dsimp [betaKernel, f, g]
    rw [hα_exp, hβ_exp, Real.rpow_add hx1, Real.rpow_add hx2,
      Real.rpow_mul hx1.le, Real.rpow_mul hx1.le,
      Real.rpow_mul hx2.le, Real.rpow_mul hx2.le,
      Real.mul_rpow (Real.rpow_nonneg hx1.le _) (Real.rpow_nonneg hx2.le _),
      Real.mul_rpow (Real.rpow_nonneg hx1.le _) (Real.rpow_nonneg hx2.le _)]
    ring
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nonneg hg_nonneg
    hf_memLp hg_memLp
  have hint_f : ∫ x, f x ^ p ∂μ = ProbabilityTheory.beta α₁ β₁ := by
    rw [integral_congr_ae hfp_eq, beta_eq_integral_betaKernel hα₁ hβ₁]
  have hint_g : ∫ x, g x ^ q ∂μ = ProbabilityTheory.beta α₂ β₂ := by
    rw [integral_congr_ae hgq_eq, beta_eq_integral_betaKernel hα₂ hβ₂]
  rw [beta_eq_integral_betaKernel hα hβ, integral_congr_ae hfg_eq]
  calc
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) := hholder
    _ = (ProbabilityTheory.beta α₁ β₁) ^ t₁ * (ProbabilityTheory.beta α₂ β₂) ^ t₂ := by
      rw [hint_f, hint_g]
      simp [p, q]

private lemma convexOn_log_beta :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.log (ProbabilityTheory.beta p.1 p.2)) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), ?_⟩
  rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 t₁ t₂ ht₁ ht₂ ht
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
  · have ht₂' : t₂ = 1 := by linarith
    subst ht₂'
    simp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂'
  · have ht₁'' : t₁ = 1 := by linarith
    subst ht₁''
    simp
  have hα : 0 < t₁ * α₁ + t₂ * α₂ := add_pos (mul_pos ht₁' h1.1) (mul_pos ht₂' h2.1)
  have hβ : 0 < t₁ * β₁ + t₂ * β₂ := add_pos (mul_pos ht₁' h1.2) (mul_pos ht₂' h2.2)
  have hstep := beta_rpow_convex_step h1.1 h1.2 h2.1 h2.2 ht₁' ht₂' ht
  have hb1 := ProbabilityTheory.beta_pos h1.1 h1.2
  have hb2 := ProbabilityTheory.beta_pos h2.1 h2.2
  have hlog := Real.log_le_log (ProbabilityTheory.beta_pos hα hβ) hstep
  rw [Real.log_mul (Real.rpow_pos_of_pos hb1 t₁).ne' (Real.rpow_pos_of_pos hb2 t₂).ne',
    Real.log_rpow hb1, Real.log_rpow hb2] at hlog
  simpa [smul_eq_mul] using hlog

private lemma log_proBetaUnnormDensity_eq {κ a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Real.log (proBetaUnnormDensity κ a b α β) =
      κ * (-Real.log (ProbabilityTheory.beta α β) +
        (α - 1) * Real.log a + (β - 1) * Real.log b) := by
  have hbeta := ProbabilityTheory.beta_pos hα hβ
  have hinv : Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β) =
      (ProbabilityTheory.beta α β)⁻¹ := by
    rw [ProbabilityTheory.beta, inv_div]
  rw [proBetaUnnormDensity_apply, hinv,
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hbeta) κ)
      (Real.rpow_pos_of_pos ha _)).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (inv_pos.mpr hbeta) κ).ne'
      (Real.rpow_pos_of_pos ha _).ne',
    Real.log_rpow (inv_pos.mpr hbeta), Real.log_inv,
    Real.log_rpow ha, Real.log_rpow hb]
  ring

/-- Joint log-concavity of the `proBeta` density $(\alpha, \beta) \mapsto \log P(\alpha, \beta
\mid \kappa, a, b)$ on $(0, \infty)^2$ for $\kappa > 0$ and $a, b > 0$, used in `ms.tex:638` to
justify adaptive rejection sampling along orthogonal directions. -/
theorem concaveOn_log_proBetaUnnormDensity {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.log (proBetaUnnormDensity κ a b p.1 p.2)) := by
  set S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hS : Convex ℝ S := (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))
  have h1 : ConcaveOn ℝ S (fun p : ℝ × ℝ ↦ -Real.log (ProbabilityTheory.beta p.1 p.2)) :=
    convexOn_log_beta.neg
  have h2 : ConcaveOn ℝ S (fun p : ℝ × ℝ ↦ (p.1 - 1) * Real.log a) := by
    refine ⟨hS, fun x _ y _ t₁ t₂ _ _ ht ↦ ?_⟩
    simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    have hlin : t₁ * ((x.1 - 1) * Real.log a) + t₂ * ((y.1 - 1) * Real.log a) =
        (t₁ * x.1 + t₂ * y.1 - (t₁ + t₂)) * Real.log a := by
      ring
    rw [hlin, ht]
  have h3 : ConcaveOn ℝ S (fun p : ℝ × ℝ ↦ (p.2 - 1) * Real.log b) := by
    refine ⟨hS, fun x _ y _ t₁ t₂ _ _ ht ↦ ?_⟩
    simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    have hlin : t₁ * ((x.2 - 1) * Real.log b) + t₂ * ((y.2 - 1) * Real.log b) =
        (t₁ * x.2 + t₂ * y.2 - (t₁ + t₂)) * Real.log b := by
      ring
    rw [hlin, ht]
  have hsum : ConcaveOn ℝ S (fun p : ℝ × ℝ ↦
      κ * (-Real.log (ProbabilityTheory.beta p.1 p.2) +
        (p.1 - 1) * Real.log a + (p.2 - 1) * Real.log b)) :=
    ((h1.add h2).add h3).smul hκ.le
  refine ⟨hS, fun x hx y hy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hxy : t₁ • x + t₂ • y ∈ S := hS hx hy ht₁ ht₂ ht
  have heq1 := log_proBetaUnnormDensity_eq (κ := κ) ha hb hx.1 hx.2
  have heq2 := log_proBetaUnnormDensity_eq (κ := κ) ha hb hy.1 hy.2
  have heq12 := log_proBetaUnnormDensity_eq (κ := κ) ha hb hxy.1 hxy.2
  have hmain := hsum.2 hx hy ht₁ ht₂ ht
  dsimp only at heq1 heq2 heq12 hmain ⊢
  rw [heq1, heq2, heq12]
  simpa only [smul_eq_mul] using hmain

/-! ### Geometric Prior on Component Count and Log-Odds Gain Statistics -/

/-- Properly normalized geometric prior PMF $P(K \mid \lambda) = (1 - \lambda) \lambda^{K - 1}$
for $K \ge 1$ and $0$ for $K = 0$ (repairing the sign typo $\lambda^{-(K - 1)}$ in
`ms.tex:575-576`, `ms.tex:583`; see `Errata.lean`). -/
def geometricComponentCountPMF (lam : ℝ) (K : ℕ) : ℝ :=
  if K = 0 then 0 else (1 - lam) * lam ^ (K - 1)

/-- Unfolding lemma for `geometricComponentCountPMF`. -/
lemma geometricComponentCountPMF_def (lam : ℝ) (K : ℕ) :
    geometricComponentCountPMF lam K = if K = 0 then 0 else (1 - lam) * lam ^ (K - 1) :=
  rfl

/-- Evaluation lemma for `geometricComponentCountPMF`. -/
@[simp] lemma geometricComponentCountPMF_apply (lam : ℝ) (K : ℕ) :
    geometricComponentCountPMF lam K = if K = 0 then 0 else (1 - lam) * lam ^ (K - 1) :=
  rfl

/-- `geometricComponentCountPMF` assigns zero mass to $K = 0$. -/
lemma geometricComponentCountPMF_zero (lam : ℝ) :
    geometricComponentCountPMF lam 0 = 0 := by
  simp [geometricComponentCountPMF_apply]

/-- `geometricComponentCountPMF` at $K + 1$ equals $(1 - \lambda) \lambda^K$. -/
lemma geometricComponentCountPMF_succ (lam : ℝ) (K : ℕ) :
    geometricComponentCountPMF lam (K + 1) = (1 - lam) * lam ^ K := by
  simp [geometricComponentCountPMF_apply]

/-- For $\lambda \in [0, 1)$, `geometricComponentCountPMF lam` sums to $1$ over
$K \in \mathbb{N}$. -/
theorem hasSum_geometricComponentCountPMF {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    HasSum (geometricComponentCountPMF lam) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, geometricComponentCountPMF_zero, sub_zero,
    geometricComponentCountPMF_succ]
  have hgeom := (hasSum_geometric_of_lt_one hlam0 hlam1).mul_left (1 - lam)
  rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hlam1.ne')] at hgeom

/-- Student log-odds $\log(p / (1 - p))$ of answering a question correctly (`ms.tex:651`). -/
noncomputable def studentLogOdds (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Unfolding lemma for `studentLogOdds`. -/
lemma studentLogOdds_def (p : ℝ) :
    studentLogOdds p = Real.log (p / (1 - p)) :=
  rfl

/-- Evaluation lemma for `studentLogOdds`. -/
@[simp] lemma studentLogOdds_apply (p : ℝ) :
    studentLogOdds p = Real.log (p / (1 - p)) :=
  rfl

/-- Strict monotonicity of `studentLogOdds` on $p \in (0, 1)$. -/
lemma strictMonoOn_studentLogOdds : StrictMonoOn studentLogOdds unitIoo := by
  intro p hp q hq hpq
  rw [studentLogOdds_apply, studentLogOdds_apply]
  refine Real.log_lt_log (div_pos hp.1 (sub_pos.mpr hp.2)) ?_
  rw [div_lt_div_iff₀ (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)]
  nlinarith [hp.1, hp.2, hq.1, hq.2]

/-- Inter-test increase in log-odds $\log(p_{\mathrm{post}} / (1 - p_{\mathrm{post}})) -
\log(p_{\mathrm{pre}} / (1 - p_{\mathrm{pre}}))$ for an individual student (`ms.tex:651-652`). -/
noncomputable def studentLogOddsGain (pPre pPost : ℝ) : ℝ :=
  studentLogOdds pPost - studentLogOdds pPre

/-- Unfolding lemma for `studentLogOddsGain`. -/
lemma studentLogOddsGain_def (pPre pPost : ℝ) :
    studentLogOddsGain pPre pPost = studentLogOdds pPost - studentLogOdds pPre :=
  rfl

/-- Evaluation lemma for `studentLogOddsGain`. -/
@[simp] lemma studentLogOddsGain_apply (pPre pPost : ℝ) :
    studentLogOddsGain pPre pPost = studentLogOdds pPost - studentLogOdds pPre :=
  rfl

/-- Mean inter-test log-odds gain across a class of $U$ students (`ms.tex:652-653`,
`ms.tex:743-744`). -/
noncomputable def classMeanLogOddsGain {U : ℕ} (pPre pPost : Fin U → ℝ) : ℝ :=
  (∑ u, studentLogOddsGain (pPre u) (pPost u)) / U

/-- Unfolding lemma for `classMeanLogOddsGain`. -/
lemma classMeanLogOddsGain_def {U : ℕ} (pPre pPost : Fin U → ℝ) :
    classMeanLogOddsGain pPre pPost = (∑ u, studentLogOddsGain (pPre u) (pPost u)) / U :=
  rfl

/-- Evaluation lemma for `classMeanLogOddsGain`. -/
@[simp] lemma classMeanLogOddsGain_apply {U : ℕ} (pPre pPost : Fin U → ℝ) :
    classMeanLogOddsGain pPre pPost = (∑ u, studentLogOddsGain (pPre u) (pPost u)) / U :=
  rfl

/-- Validity predicate for the top-level hyperparameters $(\kappa, a, b, \lambda, \mu)$ of the
hierarchical generative model (`ms.tex:563-564`, `ms.tex:576`). -/
def ValidModelHyperparams (κ a b lam μ : ℝ) : Prop :=
  0 < κ ∧ 0 < a ∧ 0 < b ∧ a + b < 1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < μ

/-- Unfolding lemma for `ValidModelHyperparams`. -/
lemma validModelHyperparams_def (κ a b lam μ : ℝ) :
    ValidModelHyperparams κ a b lam μ ↔
      0 < κ ∧ 0 < a ∧ 0 < b ∧ a + b < 1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < μ :=
  Iff.rfl

/-- Simplification lemma for `ValidModelHyperparams`. -/
@[simp] lemma validModelHyperparams_iff (κ a b lam μ : ℝ) :
    ValidModelHyperparams κ a b lam μ ↔
      0 < κ ∧ 0 < a ∧ 0 < b ∧ a + b < 1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < μ :=
  Iff.rfl

/-- The paper's top-level hyperparameter choice $\kappa = 0.01$, $a = b = 0.4525$,
$\lambda = 0.5$, $\mu = 1$ satisfies `ValidModelHyperparams` (`ms.tex:603-604`). -/
theorem paperDefaultHyperparams_valid :
    ValidModelHyperparams (1 / 100) (4525 / 10000) (4525 / 10000) (1 / 2) 1 := by
  simp only [validModelHyperparams_iff]
  norm_num

end Papers.arxiv_2309_15822

end
