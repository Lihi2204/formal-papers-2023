module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2308_11461.Distributions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Processing Time Distributions and $\alpha$-Separated Priorities

This module formalizes Subsection 5.4 and Appendix A of Puck te Rietmole and Marc Uetz,
*Sequencing Stochastic Jobs with a Single Sample* (`arXiv:2308.11461v1`), inside
`namespace Papers.«arxiv-2308.11461»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».mkExponentialInstance`,
  `Papers.«arxiv-2308.11461».IsExponentialInstance`,
  `Papers.«arxiv-2308.11461».hasDensity_of_isExponentialInstance`,
  `Papers.«arxiv-2308.11461».isShapeUniform_of_isExponentialInstance`: stochastic scheduling
  instances backed by Mathlib's canonical `ProbabilityTheory.expMeasure` with density
  `ProbabilityTheory.exponentialPDFReal`, together with the reduction to Section 5.2 shape-uniform
  distributions.
* `Papers.«arxiv-2308.11461».Instance.priority`,
  `Papers.«arxiv-2308.11461».priority_eq_mul_of_isExponentialInstance`: job priority
  $\pi_j = w_j / \mathbb{E}[P_j]$, which equals $w_j \lambda_j$ for exponential processing times.
* `Papers.«arxiv-2308.11461».probOrder_SAM_eq_of_isExponentialInstance`,
  `Papers.«arxiv-2308.11461».rog_SAM_le_one_half_of_isExponentialInstance`,
  `Papers.«arxiv-2308.11461».algLe_SAM_RND_of_isExponentialInstance`: exact pairwise ordering
  probability $\mathbb{P}[\mathrm{SAM} : j \to k] = \pi_j / (\pi_j + \pi_k)$ for distinct jobs
  $j \neq k$ (Lemma 5.9 & Appendix A), and baseline $1/2$ relative optimality gap bound.
* `Papers.«arxiv-2308.11461».IsAlphaSeparated`,
  `Papers.«arxiv-2308.11461».rog_SAM_le_of_isExponentialInstance_of_isAlphaSeparated`,
  `Papers.«arxiv-2308.11461».rogSet_SAM_le_of_isExponentialInstance_of_isAlphaSeparated`:
  $\alpha$-separated priority condition and Theorem 5.10 bound
  $\mathrm{rog}_{\mathcal{I}}(\mathrm{SAM}) \le 1 / (1 + \alpha)$ for $\alpha \ge 1$.
* `Papers.«arxiv-2308.11461».rog_SAM_two_eq_of_isExponentialInstance`,
  `Papers.«arxiv-2308.11461».tendsto_rog_twoJobExponential_one_half`,
  `Papers.«arxiv-2308.11461».exponentialAlphaSeparatedWitness`: two-job tightness as
  $\pi_0 \to \pi_1$ and concrete non-vacuity witness achieving
  $\mathrm{rog}_I(\mathrm{SAM}) = 1 / (1 + \alpha) = 1 / 5$ at $\alpha = 4$.

## Source correspondence

* Section 5.4 (`OneSample.tex`, lines 510–517): exponential processing time density
  $f_j(x) = \lambda_j e^{-\lambda_j x}$, job priorities $\pi_j = w_j \lambda_j =
  w_j / \mathbb{E}[P_j]$, and baseline relative optimality gap bound $1/2$ via Section 5.2.
* Section 5.4, Lemma 5.9 & Appendix A (`OneSample.tex`, `\label{lem:P-j-k-exponential}`,
  lines 518–524 and 565–589): closed-form pairwise ordering probability
  $\mathbb{P}[\mathrm{SAM} : j \to k] = \pi_j / (\pi_j + \pi_k)$ for distinct jobs $j \neq k$.
* Section 5.4, Theorem 5.10 (`OneSample.tex`, `\label{thm:a-separated}`, lines 525–534):
  $\alpha$-separated priorities and relative optimality gap bound
  $\mathrm{rog}_{\mathcal{I}}(\mathrm{SAM}) \le 1 / (1 + \alpha)$ for $\alpha \ge 1$.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Canonical Exponential Measures, Densities, and Shape-Uniformity -/

private theorem exponentialPDFReal_of_neg (r : ℝ) {x : ℝ} (hx : x < 0) :
    ProbabilityTheory.exponentialPDFReal r x = 0 := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
    ite_eq_right (not_le.mpr hx)]

private theorem exponentialPDFReal_of_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal r x = r * Real.exp (-r * x) := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, ite_eq_left hx]
  simp [neg_mul]

private theorem integrable_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (ProbabilityTheory.exponentialPDFReal r) volume := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure r) :=
    integrable_const (1 : ℝ)
  simpa using (TauCeti.Probability.integrable_expMeasure_iff hr).mp h1

private theorem integral_exponentialPDFReal_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal r x = 1 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hfull : ∫ x : ℝ, ProbabilityTheory.exponentialPDFReal r x = 1 := by
    have h1 := TauCeti.Probability.integral_expMeasure_eq hr (fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h1
    exact h1.symm
  rw [setIntegral_Ioi_zero_eq_full (fun x hx ↦ exponentialPDFReal_of_neg r hx), hfull]

private theorem integrable_mul_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x * ProbabilityTheory.exponentialPDFReal r x) volume := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 1) (ProbabilityTheory.expMeasure r) :=
    TauCeti.Probability.integrable_pow_expMeasure hr 1
  have h2 := (TauCeti.Probability.integrable_expMeasure_iff hr).mp h1
  simpa [mul_comm] using h2

private theorem integral_mul_exponentialPDFReal_one_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), x * ProbabilityTheory.exponentialPDFReal 1 x = 1 := by
  have h1 := TauCeti.Probability.integral_expMeasure_eq zero_lt_one (fun x : ℝ ↦ x)
  have h2 := TauCeti.Probability.integral_id_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hfull : ∫ x : ℝ, x * ProbabilityTheory.exponentialPDFReal 1 x = 1 := by
    calc
      ∫ x : ℝ, x * ProbabilityTheory.exponentialPDFReal 1 x
          = ∫ x : ℝ, ProbabilityTheory.exponentialPDFReal 1 x • x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [mul_comm]
      _ = ∫ x : ℝ, x ∂ProbabilityTheory.expMeasure 1 := h1.symm
      _ = 1 := by rw [h2, inv_one]
  rw [setIntegral_Ioi_zero_eq_full (fun x hx ↦ by simp [exponentialPDFReal_of_neg 1 hx]), hfull]

/-- Construct an $n$-job stochastic scheduling instance with positive job weights $w_j > 0$ and
independent exponentially distributed processing times `ProbabilityTheory.expMeasure (lam j)`
with rates $\lambda_j > 0$. -/
noncomputable def mkExponentialInstance {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) : Instance n where
  w := w
  P j := ProbabilityTheory.expMeasure (lam j)
  w_pos := hw
  isProb j := ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam j)
  P_nonneg j := by
    have hae := TauCeti.Probability.ae_pos_expMeasure (lam j)
    exact measure_mono_null (fun x hx ↦ (Set.mem_Iio.mp hx).not_gt) (ae_iff.mp hae)
  mean_integrable j := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hlam j) 1
  mean_pos j := by
    rw [TauCeti.Probability.integral_id_expMeasure (hlam j)]
    exact inv_pos.mpr (hlam j)

@[simp]
theorem mkExponentialInstance_w {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) :
    (mkExponentialInstance w lam hw hlam).w = w := by
  rfl

theorem mkExponentialInstance_P {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) (j : Fin n) :
    (mkExponentialInstance w lam hw hlam).P j = ProbabilityTheory.expMeasure (lam j) := by
  rfl

theorem expectedProcTime_mkExponentialInstance {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) (j : Fin n) :
    (mkExponentialInstance w lam hw hlam).expectedProcTime j = 1 / lam j := by
  rw [Instance.expectedProcTime_apply, mkExponentialInstance_P,
    TauCeti.Probability.integral_id_expMeasure (hlam j), one_div]

/-- Predicate stating that an instance $I$ has exponentially distributed processing times with rate
vector $\lambda > 0$, i.e., $P_j = \mathrm{Exp}(\lambda_j)$ (`ProbabilityTheory.expMeasure`) for
every job $j$. -/
def IsExponentialInstance {n : ℕ} (I : Instance n) (lam : Fin n → ℝ) : Prop :=
  (∀ j, 0 < lam j) ∧ ∀ j, I.P j = ProbabilityTheory.expMeasure (lam j)

theorem isExponentialInstance_def {n : ℕ} (I : Instance n) (lam : Fin n → ℝ) :
    IsExponentialInstance I lam =
      ((∀ j, 0 < lam j) ∧ ∀ j, I.P j = ProbabilityTheory.expMeasure (lam j)) := by
  rfl

@[simp, grind =]
theorem isExponentialInstance_iff {n : ℕ} (I : Instance n) (lam : Fin n → ℝ) :
    IsExponentialInstance I lam ↔
      (∀ j, 0 < lam j) ∧ ∀ j, I.P j = ProbabilityTheory.expMeasure (lam j) := by
  rfl

/-- Every instance constructed by `mkExponentialInstance` satisfies `IsExponentialInstance`. -/
theorem isExponentialInstance_mkExponentialInstance {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) :
    IsExponentialInstance (mkExponentialInstance w lam hw hlam) lam :=
  ⟨hlam, fun _ ↦ rfl⟩

/-- Any exponential instance admits Lebesgue densities `ProbabilityTheory.exponentialPDFReal`. -/
theorem hasDensity_of_isExponentialInstance {n : ℕ} {I : Instance n} {lam : Fin n → ℝ}
    (hI : IsExponentialInstance I lam) :
    HasDensity I (fun j ↦ ProbabilityTheory.exponentialPDFReal (lam j)) where
  nonneg j x := ProbabilityTheory.exponentialPDFReal_nonneg (hI.1 j) x
  neg j x hx := exponentialPDFReal_of_neg (lam j) hx
  aemeasurable j := (ProbabilityTheory.measurable_exponentialPDFReal (lam j)).aemeasurable
  eq_withDensity j := by
    rw [hI.2 j, TauCeti.Probability.expMeasure_eq_withDensity]
    rfl

/-- In any exponential instance with rate vector $\lambda$, the expected processing time of job $j$
is $\mathbb{E}[P_j] = 1 / \lambda_j$. -/
theorem expectedProcTime_eq_inv_of_isExponentialInstance {n : ℕ} {I : Instance n}
    {lam : Fin n → ℝ} (hI : IsExponentialInstance I lam) (j : Fin n) :
    I.expectedProcTime j = 1 / lam j := by
  rw [Instance.expectedProcTime_apply, hI.2 j,
    TauCeti.Probability.integral_id_expMeasure (hI.1 j), one_div]

/-- The unit-rate exponential density `ProbabilityTheory.exponentialPDFReal 1` is a unit-mean
base density on $\mathbb{R}_{\ge 0}$. -/
theorem isUnitMeanBaseDensity_exponentialPDFReal_one :
    IsUnitMeanBaseDensity (ProbabilityTheory.exponentialPDFReal 1) where
  nonneg x := ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one x
  neg _ hx := exponentialPDFReal_of_neg 1 hx
  integrable := integrable_exponentialPDFReal zero_lt_one
  integral_one := integral_exponentialPDFReal_Ioi zero_lt_one
  mean_integrable := integrable_mul_exponentialPDFReal zero_lt_one
  mean_one := integral_mul_exponentialPDFReal_one_Ioi

private theorem mul_exponentialPDFReal_one_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    r * ProbabilityTheory.exponentialPDFReal 1 (r * x) =
      ProbabilityTheory.exponentialPDFReal r x := by
  by_cases hx : 0 ≤ x
  · have hrx : 0 ≤ r * x := mul_nonneg hr.le hx
    rw [exponentialPDFReal_of_nonneg 1 hrx, exponentialPDFReal_of_nonneg r hx]
    ring_nf
  · have hlt : x < 0 := not_le.mp hx
    have hrx : r * x < 0 := mul_neg_of_pos_of_neg hr hlt
    rw [exponentialPDFReal_of_neg 1 hrx, exponentialPDFReal_of_neg r hlt, mul_zero]

/-- Every exponential instance is shape-uniform (Section 5.2) with unit-rate base density
`ProbabilityTheory.exponentialPDFReal 1` and scale parameters $\lambda_j$. -/
theorem isShapeUniform_of_isExponentialInstance {n : ℕ} {I : Instance n} {lam : Fin n → ℝ}
    (hI : IsExponentialInstance I lam) :
    IsShapeUniform I (ProbabilityTheory.exponentialPDFReal 1) lam := by
  rw [isShapeUniform_iff]
  refine ⟨isUnitMeanBaseDensity_exponentialPDFReal_one, hI.1, ?_⟩
  have hf := hasDensity_of_isExponentialInstance hI
  refine ⟨fun j x ↦ ?_, fun j x hx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [mul_exponentialPDFReal_one_eq (hI.1 j) x]
    exact hf.nonneg j x
  · rw [mul_exponentialPDFReal_one_eq (hI.1 j) x]
    exact hf.neg j x hx
  · have heq : (fun x : ℝ ↦ lam j * ProbabilityTheory.exponentialPDFReal 1 (lam j * x)) =
        ProbabilityTheory.exponentialPDFReal (lam j) :=
      funext fun x ↦ mul_exponentialPDFReal_one_eq (hI.1 j) x
    rw [heq]
    exact hf.aemeasurable j
  · have heq : (fun x : ℝ ↦ ENNReal.ofReal
          (lam j * ProbabilityTheory.exponentialPDFReal 1 (lam j * x))) =
        fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal (lam j) x) :=
      funext fun x ↦ congrArg ENNReal.ofReal (mul_exponentialPDFReal_one_eq (hI.1 j) x)
    rw [heq]
    exact hf.eq_withDensity j

/-! ### Part 2: Job Priorities $\pi_j$ and Pairwise Ordering Probabilities (Lemma 5.9) -/

/-- Priority $\pi_j := w_j / \mathbb{E}[P_j]$ of job $j$ in instance $I$. -/
noncomputable def Instance.priority {n : ℕ} (I : Instance n) (j : Fin n) : ℝ :=
  I.w j / I.expectedProcTime j

theorem Instance.priority_def {n : ℕ} (I : Instance n) (j : Fin n) :
    I.priority j = I.w j / I.expectedProcTime j := by
  rfl

@[simp, grind =]
theorem Instance.priority_apply {n : ℕ} (I : Instance n) (j : Fin n) :
    I.priority j = I.w j / I.expectedProcTime j := by
  rfl

/-- Every job has strictly positive priority $\pi_j > 0$. -/
theorem Instance.priority_pos {n : ℕ} (I : Instance n) (j : Fin n) :
    0 < I.priority j :=
  div_pos (I.w_pos j) (I.expectedProcTime_pos j)

/-- For an exponential instance with rates $\lambda_j$, the priority of job $j$ equals
$\pi_j = w_j \lambda_j$. -/
theorem priority_eq_mul_of_isExponentialInstance {n : ℕ} {I : Instance n} {lam : Fin n → ℝ}
    (hI : IsExponentialInstance I lam) (j : Fin n) :
    I.priority j = I.w j * lam j := by
  rw [Instance.priority_def, expectedProcTime_eq_inv_of_isExponentialInstance hI j,
    one_div, div_inv_eq_mul]

theorem priority_mkExponentialInstance {n : ℕ} (w lam : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j) (j : Fin n) :
    (mkExponentialInstance w lam hw hlam).priority j = w j * lam j :=
  priority_eq_mul_of_isExponentialInstance
    (isExponentialInstance_mkExponentialInstance w lam hw hlam) j

/-- **Lemma 5.9** (and Appendix A): if processing times are exponentially distributed, then for
any pair of distinct jobs $j \neq k$, the single-sample algorithm $\mathrm{SAM}$ schedules $j$
before $k$ with probability $\mathbb{P}[\mathrm{SAM} : j \to k] = \pi_j / (\pi_j + \pi_k)$. -/
theorem probOrder_SAM_eq_of_isExponentialInstance {n : ℕ} {I : Instance n} {lam : Fin n → ℝ}
    (hI : IsExponentialInstance I lam) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = I.priority j / (I.priority j + I.priority k) := by
  rw [probOrder_SAM_observation (hasDensity_of_isExponentialInstance hI) hjk]
  let μ : ℝ := lam k + lam j * (I.w j / I.w k)
  have hlamj : 0 < lam j := hI.1 j
  have hlamk : 0 < lam k := hI.1 k
  have hwj : 0 < I.w j := I.w_pos j
  have hwk : 0 < I.w k := I.w_pos k
  have hμ : 0 < μ := by
    dsimp [μ]
    positivity
  have hcongr :
      (∫ y in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal (lam k) y *
        ∫ x in Set.Ioc (0 : ℝ) ((I.w j / I.w k) * y),
          ProbabilityTheory.exponentialPDFReal (lam j) x) =
      ∫ y in Set.Ioi (0 : ℝ),
        (lam k * Real.exp (-lam k * y) - lam k * Real.exp (-μ * y)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hb : 0 ≤ (I.w j / I.w k) * y := mul_nonneg (div_nonneg hwj.le hwk.le) hy0.le
    have hinner :
        (∫ x in Set.Ioc (0 : ℝ) ((I.w j / I.w k) * y),
          ProbabilityTheory.exponentialPDFReal (lam j) x) =
          1 - Real.exp (-(lam j * ((I.w j / I.w k) * y))) := by
      rw [setIntegral_Ioc_zero_eq_setIntegral_Iic
          (fun _ hx ↦ exponentialPDFReal_of_neg (lam j) hx),
        ← ProbabilityTheory.cdf_expMeasure_eq_integral hlamj,
        ProbabilityTheory.cdf_expMeasure_eq hlamj, ite_eq_left hb]
    rw [hinner, exponentialPDFReal_of_nonneg (lam k) hy0.le, mul_sub, mul_one]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [μ]
    ring
  have hint_k : IntegrableOn (fun y : ℝ ↦ lam k * Real.exp (-lam k * y)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlamk) 0).const_mul (lam k)
  have hint_μ : IntegrableOn (fun y : ℝ ↦ lam k * Real.exp (-μ * y)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul (lam k)
  rw [hcongr, MeasureTheory.integral_sub hint_k hint_μ, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlamk) 0,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0,
    priority_eq_mul_of_isExponentialInstance hI j,
    priority_eq_mul_of_isExponentialInstance hI k]
  simp only [mul_zero, Real.exp_zero, div_neg]
  have hlamk_ne : lam k ≠ 0 := hlamk.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hwk_ne : I.w k ≠ 0 := hwk.ne'
  have hsum_pos : 0 < I.w j * lam j + I.w k * lam k := by positivity
  have hsum_ne : I.w j * lam j + I.w k * lam k ≠ 0 := hsum_pos.ne'
  dsimp [μ] at hμ_ne ⊢
  field_simp
  ring

/-- In an exponential instance, whenever $j \neq k$ and $\pi_k \le \pi_j$, algorithm $\mathrm{SAM}$
schedules job $j$ before job $k$ with probability at least $1/2$. -/
theorem one_half_le_probOrder_SAM_of_isExponentialInstance {n : ℕ} {I : Instance n}
    {lam : Fin n → ℝ} (hI : IsExponentialInstance I lam) {j k : Fin n} (hjk : j ≠ k)
    (hprio : I.priority k ≤ I.priority j) :
    1 / 2 ≤ SAM.probOrder I j k := by
  rw [probOrder_SAM_eq_of_isExponentialInstance hI hjk]
  have hj : 0 < I.priority j := I.priority_pos j
  have hk : 0 < I.priority k := I.priority_pos k
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- For any instance $I$ with exponentially distributed processing times,
$\mathrm{rog}_I(\mathrm{SAM}) \le 1/2$ (derived via Section 5.2 shape-uniformity). -/
theorem rog_SAM_le_one_half_of_isExponentialInstance {n : ℕ} {I : Instance n} {lam : Fin n → ℝ}
    (hI : IsExponentialInstance I lam) :
    rog I SAM ≤ 1 / 2 :=
  rog_SAM_le_one_half_of_isShapeUniform (isShapeUniform_of_isExponentialInstance hI)

/-- Over any family $\mathcal{I}$ of instances with exponentially distributed processing times,
$\mathrm{rog}_{\mathcal{I}}(\mathrm{SAM}) \le 1/2$. -/
theorem rogSet_SAM_le_one_half_of_isExponentialInstance {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, ∃ lam : Fin n → ℝ, IsExponentialInstance I lam) :
    rogSet ℐ SAM ≤ 1 / 2 := by
  rw [rogSet_le_iff SAM (by norm_num)]
  intro I hI
  rcases hℐ I hI with ⟨lam, hlam⟩
  exact rog_SAM_le_one_half_of_isExponentialInstance hlam

/-- Over any family $\mathcal{I}$ of instances with exponentially distributed processing times, the
single-sample algorithm $\mathrm{SAM}$ dominates $\mathrm{RND}$
($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$). -/
theorem algLe_SAM_RND_of_isExponentialInstance {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, ∃ lam : Fin n → ℝ, IsExponentialInstance I lam) :
    AlgLe ℐ SAM RND :=
  (algLe_RND_iff_rogSet_le_one_half ℐ SAM).mpr
    (rogSet_SAM_le_one_half_of_isExponentialInstance hℐ)

/-! ### Part 3: $\alpha$-Separated Priorities and Theorem 5.10 -/

/-- The priorities $\pi_1, \dots, \pi_n$ of an instance $I$ are $\alpha$-separated if for every
pair of jobs $j, k$, either $\pi_j = \pi_k$ or $\max\{\pi_j / \pi_k, \pi_k / \pi_j\} \ge \alpha$. -/
def IsAlphaSeparated {n : ℕ} (I : Instance n) (α : ℝ) : Prop :=
  ∀ j k : Fin n,
    I.priority j = I.priority k ∨
      α ≤ max (I.priority j / I.priority k) (I.priority k / I.priority j)

theorem isAlphaSeparated_def {n : ℕ} (I : Instance n) (α : ℝ) :
    IsAlphaSeparated I α =
      (∀ j k : Fin n,
        I.priority j = I.priority k ∨
          α ≤ max (I.priority j / I.priority k) (I.priority k / I.priority j)) := by
  rfl

@[simp, grind =]
theorem isAlphaSeparated_iff {n : ℕ} (I : Instance n) (α : ℝ) :
    IsAlphaSeparated I α ↔
      ∀ j k : Fin n,
        I.priority j = I.priority k ∨
          α ≤ max (I.priority j / I.priority k) (I.priority k / I.priority j) := by
  rfl

/-- Every scheduling instance is $\alpha$-separated for any $\alpha \le 1$. -/
theorem isAlphaSeparated_of_le_one {n : ℕ} (I : Instance n) {α : ℝ} (hα : α ≤ 1) :
    IsAlphaSeparated I α := by
  intro j k
  right
  rcases le_total (I.priority k) (I.priority j) with hle | hle
  · exact le_max_of_le_left (hα.trans ((one_le_div (I.priority_pos k)).mpr hle))
  · exact le_max_of_le_right (hα.trans ((one_le_div (I.priority_pos j)).mpr hle))

/-- If the priorities of $I$ are $\alpha$-separated with $\alpha \ge 1$ and $\pi_k < \pi_j$, then
$\alpha \pi_k \le \pi_j$. -/
theorem mul_priority_le_of_isAlphaSeparated {n : ℕ} {I : Instance n} {α : ℝ}
    (hα : 1 ≤ α) (hsep : IsAlphaSeparated I α) {j k : Fin n}
    (hjk : I.priority k < I.priority j) :
    α * I.priority k ≤ I.priority j := by
  rcases hsep j k with heq | hmax
  · exact absurd heq hjk.ne'
  · rcases le_max_iff.mp hmax with h1 | h2
    · exact (le_div_iff₀ (I.priority_pos k)).mp h1
    · have hlt1 : I.priority k / I.priority j < 1 :=
        (div_lt_one (I.priority_pos j)).mpr hjk
      linarith

/-- In an exponential instance with $\alpha$-separated priorities ($\alpha \ge 1$), every pair of
jobs $j, k$ with $\pi_k < \pi_j$ is ordered $j \to k$ by $\mathrm{SAM}$ with probability at least
$\alpha / (1 + \alpha)$. -/
theorem probOrder_SAM_ge_of_isExponentialInstance_of_isAlphaSeparated {n : ℕ} {I : Instance n}
    {lam : Fin n → ℝ} {α : ℝ} (hα : 1 ≤ α) (hexp : IsExponentialInstance I lam)
    (hsep : IsAlphaSeparated I α) {j k : Fin n} (hprio : I.priority k < I.priority j) :
    α / (1 + α) ≤ SAM.probOrder I j k := by
  have hjk : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hprio
  rw [probOrder_SAM_eq_of_isExponentialInstance hexp hjk]
  have hmul : α * I.priority k ≤ I.priority j :=
    mul_priority_le_of_isAlphaSeparated hα hsep hprio
  have hj : 0 < I.priority j := I.priority_pos j
  have hk : 0 < I.priority k := I.priority_pos k
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- **Theorem 5.10** (per instance): for any exponential instance $I$ with $\alpha$-separated
priorities and $\alpha \ge 1$, $\mathrm{rog}_I(\mathrm{SAM}) \le 1 / (1 + \alpha)$. -/
theorem rog_SAM_le_of_isExponentialInstance_of_isAlphaSeparated {n : ℕ} {I : Instance n}
    {lam : Fin n → ℝ} {α : ℝ} (hα : 1 ≤ α) (hexp : IsExponentialInstance I lam)
    (hsep : IsAlphaSeparated I α) :
    rog I SAM ≤ 1 / (1 + α) := by
  have hκ : α / (1 + α) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hle := rog_le_one_sub_of_probOrder_ge I SAM hκ fun j k hlt ↦
    probOrder_SAM_ge_of_isExponentialInstance_of_isAlphaSeparated hα hexp hsep hlt
  have hsub : 1 - α / (1 + α) = 1 / (1 + α) := by
    have hpos : (1 + α) ≠ 0 := by linarith
    field_simp
    ring
  rwa [hsub] at hle

/-- **Theorem 5.10**: over any family $\mathcal{I}$ of exponential instances with $\alpha$-separated
priorities ($\alpha \ge 1$), $\mathrm{rog}_{\mathcal{I}}(\mathrm{SAM}) \le 1 / (1 + \alpha)$. -/
theorem rogSet_SAM_le_of_isExponentialInstance_of_isAlphaSeparated {n : ℕ}
    {ℐ : Set (Instance n)} {α : ℝ} (hα : 1 ≤ α)
    (hℐ : ∀ I ∈ ℐ, (∃ lam : Fin n → ℝ, IsExponentialInstance I lam) ∧ IsAlphaSeparated I α) :
    rogSet ℐ SAM ≤ 1 / (1 + α) := by
  have hpos : 0 ≤ 1 / (1 + α) := by positivity
  rw [rogSet_le_iff SAM hpos]
  intro I hI
  rcases hℐ I hI with ⟨⟨lam, hexp⟩, hsep⟩
  exact rog_SAM_le_of_isExponentialInstance_of_isAlphaSeparated hα hexp hsep

/-- For $\alpha > 1$, the $\alpha$-separated relative optimality gap bound $1 / (1 + \alpha)$ is
strictly smaller than the unseparated random-schedule benchmark $1 / 2$. -/
theorem one_div_one_add_lt_one_half {α : ℝ} (hα : 1 < α) :
    1 / (1 + α) < 1 / 2 :=
  one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- On any two-job exponential instance $I$ with $\pi_0 > \pi_1$, the relative optimality gap of
$\mathrm{SAM}$ is given by $\mathrm{rog}_I(\mathrm{SAM}) = \pi_1 / (\pi_0 + \pi_1)$. -/
theorem rog_SAM_two_eq_of_isExponentialInstance {I : Instance 2} {lam : Fin 2 → ℝ}
    (hexp : IsExponentialInstance I lam) (hprio : I.priority 1 < I.priority 0) :
    rog I SAM = I.priority 1 / (I.priority 0 + I.priority 1) := by
  have hanti : Antitone (fun j : Fin 2 ↦ I.w j / I.expectedProcTime j) := by
    intro i j hij
    dsimp only
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hprio.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hswap_pos : 0 < I.w 0 * I.expectedProcTime 1 - I.w 1 * I.expectedProcTime 0 := by
    simpa only [pairwiseSwapCost_apply] using pairwiseSwapCost_pos_of_ratio_gt I hprio
  have hmax : maxCost I - optCost I =
      I.w 0 * I.expectedProcTime 1 - I.w 1 * I.expectedProcTime 0 := by
    rw [maxCost_sub_optCost_of_antitone_ratio I hanti, Fin.sum_univ_two]
    simp_rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false,
      Nat.not_lt_zero, ↓reduceIte, zero_lt_one, add_zero, zero_add]
  have hcost : cost I SAM - optCost I =
      SAM.probOrder I 1 0 * (I.w 0 * I.expectedProcTime 1 - I.w 1 * I.expectedProcTime 0) := by
    rw [cost_sub_optCost_of_antitone_ratio I SAM hanti, Fin.sum_univ_two]
    simp_rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false,
      Nat.not_lt_zero, ↓reduceIte, zero_lt_one, add_zero, zero_add]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [rog_def, hcost, hmax, mul_div_cancel_right₀ _ hswap_pos.ne',
    probOrder_SAM_eq_of_isExponentialInstance hexp h10, add_comm (I.priority 1) (I.priority 0)]

/-- As the higher priority $\pi_0$ approaches $\pi_1 > 0$, the two-job exponential relative
optimality gap $\pi_1 / (\pi_0 + \pi_1)$ converges to $1 / 2$. -/
theorem tendsto_twoJobExponentialRog_one_half {π₁ : ℝ} (hπ₁ : 0 < π₁) :
    Tendsto (fun π₀ : ℝ ↦ π₁ / (π₀ + π₁)) (𝓝 π₁) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun π₀ : ℝ ↦ π₁ / (π₀ + π₁)) π₁ :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
  convert hcont.tendsto using 2
  have hne : π₁ ≠ 0 := hπ₁.ne'
  field_simp
  ring

/-- Concrete two-job exponential family approaching the baseline bound $1/2$: taking weights
$w = (r, 1)$ with $r > 1$ and unit rates $\lambda = (1, 1)$ gives $\pi_0 = r > 1 = \pi_1$ and
$\mathrm{rog}_I(\mathrm{SAM}) = 1 / (r + 1) \to 1 / 2$ as $r \to 1^+$. -/
theorem tendsto_rog_twoJobExponential_one_half :
    Tendsto (fun r : ℝ ↦
        if hr : 1 < r then
          rog (mkExponentialInstance ![r, 1] ![1, 1]
            (fun j ↦ by
              fin_cases j
              · exact zero_lt_one.trans hr
              · exact zero_lt_one)
            (fun j ↦ by fin_cases j <;> exact zero_lt_one)) SAM
        else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun r : ℝ ↦ (1 : ℝ) / (r + 1)) (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 : ℝ) / (r + 1)) 1 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr1 : 1 < r := hr
  let I := mkExponentialInstance ![r, 1] ![1, 1]
    (fun j ↦ by
      fin_cases j
      · exact zero_lt_one.trans hr
      · exact zero_lt_one)
    (fun j ↦ by fin_cases j <;> exact zero_lt_one)
  have hexp : IsExponentialInstance I ![1, 1] :=
    isExponentialInstance_mkExponentialInstance ![r, 1] ![1, 1] _ _
  have hp0 : I.priority 0 = r := by
    rw [priority_mkExponentialInstance]
    simp
  have hp1 : I.priority 1 = 1 := by
    rw [priority_mkExponentialInstance]
    simp
  have hprio : I.priority 1 < I.priority 0 := by rw [hp0, hp1]; exact hr1
  rw [dite_eq_left hr1]
  change (1 : ℝ) / (r + 1) = rog I SAM
  rw [rog_SAM_two_eq_of_isExponentialInstance hexp hprio, hp0, hp1]

/-! ### Part 4: Concrete Non-Vacuity Witness -/

/-- Concrete two-job exponential scheduling instance with weights $w = (2, 1)$ and rates
$\lambda = (2, 1)$, so that $\pi_0 = 4$ and $\pi_1 = 1$ are $\alpha$-separated with $\alpha = 4$. -/
noncomputable def exponentialAlphaSeparatedWitness : Instance 2 :=
  mkExponentialInstance ![2, 1] ![2, 1]
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num)

/-- `exponentialAlphaSeparatedWitness` has exponentially distributed processing times with rates
$(2, 1)$. -/
theorem isExponentialInstance_exponentialAlphaSeparatedWitness :
    IsExponentialInstance exponentialAlphaSeparatedWitness ![2, 1] :=
  isExponentialInstance_mkExponentialInstance ![2, 1] ![2, 1] _ _

theorem priority_exponentialAlphaSeparatedWitness_zero :
    exponentialAlphaSeparatedWitness.priority 0 = 4 := by
  change (mkExponentialInstance ![2, 1] ![2, 1] _ _).priority 0 = 4
  rw [priority_mkExponentialInstance]
  norm_num

theorem priority_exponentialAlphaSeparatedWitness_one :
    exponentialAlphaSeparatedWitness.priority 1 = 1 := by
  change (mkExponentialInstance ![2, 1] ![2, 1] _ _).priority 1 = 1
  rw [priority_mkExponentialInstance]
  norm_num

/-- The priorities $(4, 1)$ of `exponentialAlphaSeparatedWitness` are $4$-separated. -/
theorem isAlphaSeparated_exponentialAlphaSeparatedWitness :
    IsAlphaSeparated exponentialAlphaSeparatedWitness 4 := by
  intro j k
  fin_cases j <;> fin_cases k <;> dsimp
  · left; rfl
  · right
    rw [priority_exponentialAlphaSeparatedWitness_zero,
      priority_exponentialAlphaSeparatedWitness_one]
    norm_num
  · right
    rw [priority_exponentialAlphaSeparatedWitness_zero,
      priority_exponentialAlphaSeparatedWitness_one]
    norm_num
  · left; rfl

/-- `exponentialAlphaSeparatedWitness` is non-degenerate ($L_I < H_I$). -/
theorem optCost_lt_maxCost_exponentialAlphaSeparatedWitness :
    optCost exponentialAlphaSeparatedWitness < maxCost exponentialAlphaSeparatedWitness := by
  have hw0 : exponentialAlphaSeparatedWitness.w 0 = 2 := rfl
  have hw1 : exponentialAlphaSeparatedWitness.w 1 = 1 := rfl
  have hE0 : exponentialAlphaSeparatedWitness.expectedProcTime 0 = 1 / 2 := by
    change (mkExponentialInstance ![2, 1] ![2, 1] _ _).expectedProcTime 0 = 1 / 2
    rw [expectedProcTime_mkExponentialInstance]
    norm_num
  have hE1 : exponentialAlphaSeparatedWitness.expectedProcTime 1 = 1 := by
    change (mkExponentialInstance ![2, 1] ![2, 1] _ _).expectedProcTime 1 = 1
    rw [expectedProcTime_mkExponentialInstance]
    norm_num
  have hanti : Antitone (fun j : Fin 2 ↦
      exponentialAlphaSeparatedWitness.w j /
        exponentialAlphaSeparatedWitness.expectedProcTime j) := by
    intro i j hij
    dsimp only
    fin_cases i <;> fin_cases j <;> dsimp
    · exact le_rfl
    · rw [hw0, hw1, hE0, hE1]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [← sub_pos, maxCost_sub_optCost_of_antitone_ratio _ hanti, Fin.sum_univ_two]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false,
    Nat.not_lt_zero, ↓reduceIte, zero_lt_one, add_zero, zero_add, hw0, hw1, hE0, hE1]
  norm_num

/-- On `exponentialAlphaSeparatedWitness`, algorithm $\mathrm{SAM}$ achieves relative optimality gap
$\mathrm{rog}_I(\mathrm{SAM}) = 1 / 5 = 1 / (1 + 4)$, attaining the upper bound of Theorem 5.10 with
equality for $\alpha = 4$. -/
theorem rog_exponentialAlphaSeparatedWitness_SAM :
    rog exponentialAlphaSeparatedWitness SAM = 1 / 5 := by
  rw [rog_SAM_two_eq_of_isExponentialInstance
    isExponentialInstance_exponentialAlphaSeparatedWitness]
  · rw [priority_exponentialAlphaSeparatedWitness_zero,
      priority_exponentialAlphaSeparatedWitness_one]
    norm_num
  · rw [priority_exponentialAlphaSeparatedWitness_zero,
      priority_exponentialAlphaSeparatedWitness_one]
    norm_num

end Papers.arxiv_2308_11461
