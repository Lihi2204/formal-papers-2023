module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta Random Walk in Random Medium and Dynamic Programming

This module formalizes the discrete Beta random walk in a random environment on `ℤ × ℕ`, its
quenched Markov chain law, the exact transfer-matrix recursion, the right-tail observable
`Z_ξ(T)` and its logarithm `H = log Z_ξ(T)`, and the quenched and sample-averaged first and
second moments from `arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».Env` and `Papers.«arxiv-2307.15041».betaEnvMeasure`: space-time
  disorder configurations `ℤ × ℕ → ℝ` and the i.i.d. product Beta measure.
* `Papers.«arxiv-2307.15041».quenchedStepKernel`, `Papers.«arxiv-2307.15041».quenchedWalkLaw`,
  and `Papers.«arxiv-2307.15041».quenchedProb`: quenched transition kernel, trajectory law from
  `(0, 0)`, and dynamic-programming occupation probability `Q(X | t)` with bridge theorem
  `quenchedWalkLaw_eval_eq_quenchedProb`.
* `Papers.«arxiv-2307.15041».quenchedRightTail`, `Papers.«arxiv-2307.15041».quenchedZ`, and
  `Papers.«arxiv-2307.15041».quenchedH`: cumulative right tail `R(X | T)`, rescaled tail
  probability `Z_ξ(T)`, and logarithmic observable `H = log Z_ξ(T)`.
* `Papers.«arxiv-2307.15041».sampleBias`, `Papers.«arxiv-2307.15041».sampleDiffusion`,
  `Papers.«arxiv-2307.15041».quenchedMean`, `Papers.«arxiv-2307.15041».quenchedSqMean`, and
  `Papers.«arxiv-2307.15041».quenchedVar`: bias, diffusion coefficient, and moment identities
  `sample_avg_quenchedMean` and `annealed_variance_eq_sampleDiffusion_mul_time`.

## Source correspondence

* Section II, L156–162 (`\eqref{eq:beta:distr}`): `betaPDFReal_eq_of_mem_Ioo`,
  `integral_betaMeasure_eq_gamma_div`, `betaEnvMeasure`, `ae_forall_mem_Ioo_betaEnvMeasure`.
* Section II, L171–181 (`\eqref{eq:move:probs}`) and Section IV.A, L601–610:
  `quenchedStepKernel`, `quenchedWalkLaw`, `quenchedProb`,
  `quenchedWalkLaw_eval_eq_quenchedProb`.
* Section II, L183–194 (Eq. (5)): `sampleBias`, `sampleDiffusion`, `sample_avg_quenchedMean`,
  `annealed_variance_eq_sampleDiffusion_mul_time`.
* Section II, L198–206 (`\eqref{defZxi}`) and Section IV.A, L614–630 (`\eqref{eq:Z}`):
  `quenchedRightTail`, `quenchedZ`, `quenchedH`, `quenchedZ_eq_quenchedRightTail`.

## Formalization notes

* Section II, L186–190 (Eq. (5)): the formula `\bar D t` with
  `\bar D = 4 α β / (α + β)^2` equals the annealed variance
  `\overline{⟨X(t)^2⟩_w} - (\overline{⟨X(t)⟩_w})^2`
  (`annealed_variance_eq_sampleDiffusion_mul_time`), whereas at `t = 1` the sample average of
  the quenched cumulant `⟨X(1)^2⟩_w - ⟨X(1)⟩_w^2` equals
  `4 α β / ((α + β)(α + β + 1)) < \bar D` (`sample_avg_quenchedVar_one`).
* Section IV.A, L620 (`\eqref{eq:Z}`): the printed equation writes `Z = Q(⌊√(T/2) ξ⌋ | T)`
  instead of the cumulative right tail `R(⌊√(T/2) ξ⌋ | T)` (`quenchedZ_eq_quenchedRightTail`);
  explicit counterexamples at `T = 1` and `T = 2` are proved in
  `quenchedZ_zero_one_ne_quenchedProb` and `quenchedZ_zero_two_const_ne_quenchedProb`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2307_15041

/-! ### 1. Beta disorder environment on `ℤ × ℕ` -/

/-- Space-time disorder environment assigning a real weight to each lattice site and time step. -/
abbrev Env : Type := ℤ × ℕ → ℝ

/-- Unfolding identity for the space-time disorder type `Env`. -/
theorem Env_def : Env = (ℤ × ℕ → ℝ) := rfl

/-- On `(0, 1)`, the canonical Beta density equals the Gamma-normalized power density. -/
theorem betaPDFReal_eq_of_mem_Ioo (α β : ℝ) {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ProbabilityTheory.betaPDFReal α β w =
      (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
        w ^ (α - 1) * (1 - w) ^ (β - 1) := by
  rw [ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hw.1, hw.2⟩).elim),
    ProbabilityTheory.beta, one_div_div]

/-- Integration against `betaMeasure α β` for positive parameters is integration against the
Gamma-normalized Beta density on `(0, 1)`. -/
theorem integral_betaMeasure_eq_gamma_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ w, f w ∂ProbabilityTheory.betaMeasure α β =
      ∫ w in Set.Ioo (0 : ℝ) 1,
        ((Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
          w ^ (α - 1) * (1 - w) ^ (β - 1)) * f w := by
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ f,
    ProbabilityTheory.beta, one_div_div, smul_eq_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Product probability law of i.i.d. Beta disorder variables indexed by `ℤ × ℕ`. -/
noncomputable def betaEnvMeasure (α β : ℝ) : Measure Env :=
  Measure.infinitePi (fun _ : ℤ × ℕ ↦ ProbabilityTheory.betaMeasure α β)

/-- Unfolding identity for `betaEnvMeasure`. -/
theorem betaEnvMeasure_def (α β : ℝ) :
    betaEnvMeasure α β =
      Measure.infinitePi (fun _ : ℤ × ℕ ↦ ProbabilityTheory.betaMeasure α β) := rfl

/-- For positive shape parameters, `betaEnvMeasure α β` is a probability measure on `Env`. -/
theorem isProbabilityMeasure_betaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaEnvMeasure α β) := by
  rw [betaEnvMeasure_def]
  let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  infer_instance

/-- Coordinate marginal of `betaEnvMeasure α β` at any space-time site `p : ℤ × ℕ`. -/
theorem betaEnvMeasure_map_eval {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℤ × ℕ) :
    (betaEnvMeasure α β).map (fun ω ↦ ω p) = ProbabilityTheory.betaMeasure α β := by
  rw [betaEnvMeasure_def]
  let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  exact Measure.infinitePi_map_eval (μ := fun _ : ℤ × ℕ ↦ ProbabilityTheory.betaMeasure α β) p

/-- Almost every disorder sample under `betaEnvMeasure α β` takes values strictly in `(0, 1)` at
every space-time site. -/
theorem ae_forall_mem_Ioo_betaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ ω ∂(betaEnvMeasure α β), ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1 := by
  rw [ae_all_iff]
  intro p
  have hmap := betaEnvMeasure_map_eval hα hβ p
  have hae : ∀ᵐ w ∂((betaEnvMeasure α β).map (fun ω ↦ ω p)), w ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hmap]
    exact TauCeti.Probability.ae_mem_Ioo_betaMeasure α β
  exact ae_of_ae_map (measurable_pi_apply p).aemeasurable hae

/-- Almost every disorder sample under `betaEnvMeasure α β` takes values in `[0, 1]` at every
space-time site. -/
theorem ae_forall_mem_Icc_betaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ ω ∂(betaEnvMeasure α β), ∀ p : ℤ × ℕ, ω p ∈ Set.Icc 0 1 :=
  (ae_forall_mem_Ioo_betaEnvMeasure hα hβ).mono fun _ hω p ↦ Set.Ioo_subset_Icc_self (hω p)

/-! ### 2. Quenched Markov chain on `ℤ × ℕ` and dynamic programming -/

/-- Clamped right-jump probability at site `x` and time `t` in disorder sample `ω`. -/
def jumpProb (ω : Env) (x : ℤ) (t : ℕ) : ℝ :=
  max 0 (min 1 (ω (x, t)))

/-- Unfolding identity for `jumpProb`. -/
theorem jumpProb_def : jumpProb = fun (ω : Env) (x : ℤ) (t : ℕ) ↦ max 0 (min 1 (ω (x, t))) :=
  rfl

/-- Evaluation formula for `jumpProb`. -/
theorem jumpProb_apply (ω : Env) (x : ℤ) (t : ℕ) :
    jumpProb ω x t = max 0 (min 1 (ω (x, t))) := rfl

/-- The clamped jump probability is nonnegative for every environment and site. -/
@[simp]
theorem jumpProb_nonneg (ω : Env) (x : ℤ) (t : ℕ) : 0 ≤ jumpProb ω x t :=
  le_max_left 0 _

/-- The clamped jump probability is at most `1` for every environment and site. -/
@[simp]
theorem jumpProb_le_one (ω : Env) (x : ℤ) (t : ℕ) : jumpProb ω x t ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

/-- Complementary left-jump probability `1 - jumpProb ω x t` is nonnegative. -/
theorem one_sub_jumpProb_nonneg (ω : Env) (x : ℤ) (t : ℕ) : 0 ≤ 1 - jumpProb ω x t :=
  sub_nonneg.mpr (jumpProb_le_one ω x t)

/-- Whenever `ω (x, t) ∈ [0, 1]`, `jumpProb ω x t` equals the raw weight `ω (x, t)`. -/
@[simp]
theorem jumpProb_of_mem_Icc {ω : Env} {x : ℤ} {t : ℕ} (h : ω (x, t) ∈ Set.Icc 0 1) :
    jumpProb ω x t = ω (x, t) := by
  rw [jumpProb_apply, min_eq_right h.2, max_eq_right h.1]

/-- Quenched one-step space-time transition kernel advancing `(x, t)` to `(x ± 1, t + 1)`. -/
noncomputable def quenchedStepKernel (ω : Env) : Kernel (ℤ × ℕ) (ℤ × ℕ) where
  toFun p :=
    ENNReal.ofReal (jumpProb ω p.1 p.2) • Measure.dirac (p.1 + 1, p.2 + 1) +
      ENNReal.ofReal (1 - jumpProb ω p.1 p.2) • Measure.dirac (p.1 - 1, p.2 + 1)
  measurable' := measurable_of_countable _

/-- Unfolding identity for `quenchedStepKernel`. -/
theorem quenchedStepKernel_def (ω : Env) :
    quenchedStepKernel ω =
      Kernel.mk
        (fun p : ℤ × ℕ ↦
          ENNReal.ofReal (jumpProb ω p.1 p.2) • Measure.dirac (p.1 + 1, p.2 + 1) +
            ENNReal.ofReal (1 - jumpProb ω p.1 p.2) • Measure.dirac (p.1 - 1, p.2 + 1))
        (measurable_of_countable _) := rfl

/-- Evaluation of `quenchedStepKernel ω` at a space-time state `p`. -/
@[simp]
theorem quenchedStepKernel_apply (ω : Env) (p : ℤ × ℕ) :
    quenchedStepKernel ω p =
      ENNReal.ofReal (jumpProb ω p.1 p.2) • Measure.dirac (p.1 + 1, p.2 + 1) +
        ENNReal.ofReal (1 - jumpProb ω p.1 p.2) • Measure.dirac (p.1 - 1, p.2 + 1) := rfl

/-- The quenched space-time transition kernel is a Markov kernel for every environment `ω`. -/
instance instIsMarkovKernelQuenchedStep (ω : Env) : IsMarkovKernel (quenchedStepKernel ω) where
  isProbabilityMeasure p := ⟨by
    simp only [quenchedStepKernel_apply, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (jumpProb_nonneg ω p.1 p.2) (one_sub_jumpProb_nonneg ω p.1 p.2),
      add_sub_cancel, ENNReal.ofReal_one]⟩

/-- One-step probability of jumping right `(x, t) ↦ (x + 1, t + 1)` when `ω (x, t) ∈ [0, 1]`. -/
theorem quenchedStepKernel_real_right {ω : Env} {x : ℤ} {t : ℕ} (h : ω (x, t) ∈ Set.Icc 0 1) :
    (quenchedStepKernel ω (x, t)).real {(x + 1, t + 1)} = ω (x, t) := by
  have hne : (x + 1, t + 1) ≠ (x - 1, t + 1) := by
    intro heq
    have := Prod.mk.inj heq
    omega
  simp [Measure.real, quenchedStepKernel_apply, add_apply, smul_apply, hne, h.1, h.2]

/-- One-step probability of jumping left `(x, t) ↦ (x - 1, t + 1)` when `ω (x, t) ∈ [0, 1]`. -/
theorem quenchedStepKernel_real_left {ω : Env} {x : ℤ} {t : ℕ} (h : ω (x, t) ∈ Set.Icc 0 1) :
    (quenchedStepKernel ω (x, t)).real {(x - 1, t + 1)} = 1 - ω (x, t) := by
  have hne : (x - 1, t + 1) ≠ (x + 1, t + 1) := by
    intro heq
    have := Prod.mk.inj heq
    omega
  simp [Measure.real, quenchedStepKernel_apply, add_apply, smul_apply, hne, h.1, h.2]

/-- Quenched trajectory law on `ℕ → ℤ × ℕ` started deterministically at `(0, 0)`. -/
noncomputable def quenchedWalkLaw (ω : Env) : Measure (ℕ → ℤ × ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0, 0)) (quenchedStepKernel ω)

/-- Unfolding identity for `quenchedWalkLaw`. -/
theorem quenchedWalkLaw_def (ω : Env) :
    quenchedWalkLaw ω =
      TauCeti.Probability.markovChainLaw (Measure.dirac (0, 0)) (quenchedStepKernel ω) := rfl

/-- The quenched trajectory law is a probability measure for every environment `ω`. -/
instance instIsProbabilityMeasureQuenchedWalkLaw (ω : Env) :
    IsProbabilityMeasure (quenchedWalkLaw ω) := by
  rw [quenchedWalkLaw_def]
  infer_instance

/-- Dynamic-programming quenched occupation probability at time `t` and site `x`. -/
def quenchedProb (ω : Env) : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | t + 1, x =>
      jumpProb ω (x - 1) t * quenchedProb ω t (x - 1) +
        (1 - jumpProb ω (x + 1) t) * quenchedProb ω t (x + 1)

/-- Initial condition of `quenchedProb` at time `0`. -/
@[simp]
theorem quenchedProb_zero (ω : Env) (x : ℤ) :
    quenchedProb ω 0 x = if x = 0 then 1 else 0 := rfl

/-- Forward transfer-matrix recursion for `quenchedProb` at step `t + 1`. -/
@[simp]
theorem quenchedProb_succ (ω : Env) (t : ℕ) (x : ℤ) :
    quenchedProb ω (t + 1) x =
      jumpProb ω (x - 1) t * quenchedProb ω t (x - 1) +
        (1 - jumpProb ω (x + 1) t) * quenchedProb ω t (x + 1) := rfl

/-- Outside the light-cone `[-t, t]`, the quenched occupation probability vanishes. -/
theorem quenchedProb_eq_zero_of_abs_gt {ω : Env} {t : ℕ} {x : ℤ} (hx : (t : ℤ) < |x|) :
    quenchedProb ω t x = 0 := by
  induction t generalizing x with
  | zero =>
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      simp at hx
    simp [hx0]
  | succ t ih =>
    rw [quenchedProb_succ]
    have h1 : (t : ℤ) < |x - 1| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        have : (t : ℤ) < x - 1 := by omega
        exact this.trans_le (le_abs_self _)
      · rw [abs_of_neg hx0] at hx
        have : (t : ℤ) < -(x - 1) := by omega
        exact this.trans_le (neg_le_abs _)
    have h2 : (t : ℤ) < |x + 1| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        have : (t : ℤ) < x + 1 := by omega
        exact this.trans_le (le_abs_self _)
      · rw [abs_of_neg hx0] at hx
        have : (t : ℤ) < -(x + 1) := by omega
        exact this.trans_le (neg_le_abs _)
    rw [ih h1, ih h2]
    ring

private theorem quenchedProb_eq_zero_of_notMem_Icc {ω : Env} {t : ℕ} {x : ℤ}
    (hx : x ∉ Finset.Icc (-(t : ℤ)) t) : quenchedProb ω t x = 0 := by
  apply quenchedProb_eq_zero_of_abs_gt
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · exact (lt_of_lt_of_le (by omega : (t : ℤ) < -x) (neg_le_abs x))
  · exact hx.trans_le (le_abs_self x)

/-- The quenched occupation probability is nonnegative everywhere. -/
theorem quenchedProb_nonneg (ω : Env) (t : ℕ) (x : ℤ) : 0 ≤ quenchedProb ω t x := by
  induction t generalizing x with
  | zero =>
    rw [quenchedProb_zero]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [quenchedProb_succ]
    exact add_nonneg
      (mul_nonneg (jumpProb_nonneg ω (x - 1) t) (ih (x - 1)))
      (mul_nonneg (one_sub_jumpProb_nonneg ω (x + 1) t) (ih (x + 1)))

private theorem sum_mul_quenchedProb_succ (ω : Env) (t : ℕ) (f : ℤ → ℝ) :
    ∑ y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
        f y * quenchedProb ω (t + 1) y =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
        (f (x + 1) * jumpProb ω x t + f (x - 1) * (1 - jumpProb ω x t)) *
          quenchedProb ω t x := by
  simp_rw [quenchedProb_succ, mul_add, Finset.sum_add_distrib]
  have hleft :
      ∑ y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
          f y * (jumpProb ω (y - 1) t * quenchedProb ω t (y - 1)) =
        ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
          f (x + 1) * jumpProb ω x t * quenchedProb ω t x := by
    have hbij :
        ∑ y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
            f y * (jumpProb ω (y - 1) t * quenchedProb ω t (y - 1)) =
          ∑ x ∈ Finset.Icc (-(t : ℤ) - 2) t,
            f (x + 1) * jumpProb ω x t * quenchedProb ω t x := by
      refine Finset.sum_bij (fun y _ ↦ y - 1) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_Icc] at hy ⊢
        push_cast at hy
        omega
      · intro y₁ _ y₂ _ h
        omega
      · intro x hx
        refine ⟨x + 1, ?_, by ring⟩
        rw [Finset.mem_Icc] at hx ⊢
        push_cast
        omega
      · intro y _
        have hy : y - 1 + 1 = y := by ring
        rw [hy]
        ring
    rw [hbij]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _ hxnot
      rw [quenchedProb_eq_zero_of_notMem_Icc hxnot, mul_zero]
  have hright :
      ∑ y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
          f y * ((1 - jumpProb ω (y + 1) t) * quenchedProb ω t (y + 1)) =
        ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
          f (x - 1) * (1 - jumpProb ω x t) * quenchedProb ω t x := by
    have hbij :
        ∑ y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
            f y * ((1 - jumpProb ω (y + 1) t) * quenchedProb ω t (y + 1)) =
          ∑ x ∈ Finset.Icc (-(t : ℤ)) ((t : ℤ) + 2),
            f (x - 1) * (1 - jumpProb ω x t) * quenchedProb ω t x := by
      refine Finset.sum_bij (fun y _ ↦ y + 1) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_Icc] at hy ⊢
        push_cast at hy
        omega
      · intro y₁ _ y₂ _ h
        omega
      · intro x hx
        refine ⟨x - 1, ?_, by ring⟩
        rw [Finset.mem_Icc] at hx ⊢
        push_cast
        omega
      · intro y _
        have hy : y + 1 - 1 = y := by ring
        rw [hy]
        ring
    rw [hbij]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _ hxnot
      rw [quenchedProb_eq_zero_of_notMem_Icc hxnot, mul_zero]
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Total quenched probability mass on `[-t, t]` is conserved and equal to `1`. -/
theorem sum_quenchedProb_Icc (ω : Env) (t : ℕ) :
    ∑ x ∈ Finset.Icc (-(t : ℤ)) t, quenchedProb ω t x = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := sum_mul_quenchedProb_succ ω t (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [h]
    have h1 : ∀ x : ℤ,
        (jumpProb ω x t + (1 - jumpProb ω x t)) * quenchedProb ω t x =
          quenchedProb ω t x := fun x ↦ by ring
    simp_rw [h1]
    exact ih

/-- Every single-site quenched probability is at most `1`. -/
theorem quenchedProb_le_one (ω : Env) (t : ℕ) (x : ℤ) : quenchedProb ω t x ≤ 1 := by
  by_cases hx : x ∈ Finset.Icc (-(t : ℤ)) t
  · calc
      quenchedProb ω t x ≤ ∑ y ∈ Finset.Icc (-(t : ℤ)) t, quenchedProb ω t y :=
        Finset.single_le_sum (fun y _ ↦ quenchedProb_nonneg ω t y) hx
      _ = 1 := sum_quenchedProb_Icc ω t
  · rw [quenchedProb_eq_zero_of_notMem_Icc hx]
    norm_num

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem lintegral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ≥0∞) (a : ι → α) (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂(∑ i ∈ s, w i • Measure.dirac (a i)) = ∑ i ∈ s, w i * g (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul, ih]

/-- Marginal law of the quenched space-time trajectory at step `t` as a finite linear
combination of point masses on `[-t, t] × {t}`. -/
theorem quenchedWalkLaw_map_eval (ω : Env) (t : ℕ) :
    (quenchedWalkLaw ω).map (fun γ ↦ γ t) =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
        ENNReal.ofReal (quenchedProb ω t x) • Measure.dirac (x, t) := by
  induction t with
  | zero =>
    rw [quenchedWalkLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
    simp
  | succ t ih =>
    rw [quenchedWalkLaw_def,
      TauCeti.Probability.markovChainLaw_map_eval_succ (Measure.dirac (0, 0))
        (quenchedStepKernel ω) t,
      ← quenchedWalkLaw_def, ih]
    refine Measure.ext_of_singleton fun q ↦ ?_
    rcases q with ⟨y, s⟩
    rw [Measure.bind_apply (measurableSet_singleton (y, s)) (Kernel.aemeasurable _),
      lintegral_finset_sum_dirac _ _ _ _ (measurable_of_countable _)]
    simp only [quenchedStepKernel_apply, add_apply,
      smul_apply, finset_sum_measure_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    by_cases hs : s = t + 1
    · subst hs
      have hterm : ∀ x ∈ Finset.Icc (-(t : ℤ)) t,
          ENNReal.ofReal (quenchedProb ω t x) *
              (ENNReal.ofReal (jumpProb ω x t) *
                  (if (x + 1, t + 1) = (y, t + 1) then (1 : ℝ≥0∞) else 0) +
                ENNReal.ofReal (1 - jumpProb ω x t) *
                  (if (x - 1, t + 1) = (y, t + 1) then (1 : ℝ≥0∞) else 0)) =
            (if x = y - 1 then
              ENNReal.ofReal (jumpProb ω (y - 1) t * quenchedProb ω t (y - 1)) else 0) +
            (if x = y + 1 then
              ENNReal.ofReal ((1 - jumpProb ω (y + 1) t) * quenchedProb ω t (y + 1)) else 0) := by
        intro x _
        have heq1 : ((x + 1, t + 1) = (y, t + 1)) ↔ x = y - 1 := by
          simp only [Prod.mk.injEq, and_true]
          omega
        have heq2 : ((x - 1, t + 1) = (y, t + 1)) ↔ x = y + 1 := by
          simp only [Prod.mk.injEq, and_true]
          omega
        rw [if_congr heq1 rfl rfl, if_congr heq2 rfl rfl, mul_add]
        congr 1
        · split_ifs with h1
          · subst h1
            rw [mul_one, ← ENNReal.ofReal_mul (quenchedProb_nonneg ω t _), mul_comm]
          · simp
        · split_ifs with h2
          · subst h2
            rw [mul_one, ← ENNReal.ofReal_mul (quenchedProb_nonneg ω t _), mul_comm]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      have hl :
          (if y - 1 ∈ Finset.Icc (-(t : ℤ)) t then
              ENNReal.ofReal (jumpProb ω (y - 1) t * quenchedProb ω t (y - 1)) else 0) =
            ENNReal.ofReal (jumpProb ω (y - 1) t * quenchedProb ω t (y - 1)) := by
        split_ifs with hmem
        · rfl
        · rw [quenchedProb_eq_zero_of_notMem_Icc hmem, mul_zero, ENNReal.ofReal_zero]
      have hr :
          (if y + 1 ∈ Finset.Icc (-(t : ℤ)) t then
              ENNReal.ofReal ((1 - jumpProb ω (y + 1) t) * quenchedProb ω t (y + 1)) else 0) =
            ENNReal.ofReal ((1 - jumpProb ω (y + 1) t) * quenchedProb ω t (y + 1)) := by
        split_ifs with hmem
        · rfl
        · rw [quenchedProb_eq_zero_of_notMem_Icc hmem, mul_zero, ENNReal.ofReal_zero]
      rw [hl, hr, ← ENNReal.ofReal_add
        (mul_nonneg (jumpProb_nonneg ω (y - 1) t) (quenchedProb_nonneg ω t (y - 1)))
        (mul_nonneg (one_sub_jumpProb_nonneg ω (y + 1) t) (quenchedProb_nonneg ω t (y + 1))),
        ← quenchedProb_succ]
      have hrhs :
          ∑ x ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
              ENNReal.ofReal (quenchedProb ω (t + 1) x) *
                (if (x, t + 1) = (y, t + 1) then (1 : ℝ≥0∞) else 0) =
            if y ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ) then
              ENNReal.ofReal (quenchedProb ω (t + 1) y) else 0 := by
        have hcongr : ∀ x ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
            ENNReal.ofReal (quenchedProb ω (t + 1) x) *
                (if (x, t + 1) = (y, t + 1) then (1 : ℝ≥0∞) else 0) =
              if x = y then ENNReal.ofReal (quenchedProb ω (t + 1) y) else 0 := by
          intro x _
          simp only [Prod.mk.injEq, and_true]
          split_ifs with hxy
          · subst hxy
            simp
          · simp
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      rw [hrhs]
      split_ifs with hy
      · rfl
      · rw [quenchedProb_eq_zero_of_notMem_Icc hy, ENNReal.ofReal_zero]
    · have hl0 : ∀ x ∈ Finset.Icc (-(t : ℤ)) t,
          ENNReal.ofReal (quenchedProb ω t x) *
            (ENNReal.ofReal (jumpProb ω x t) *
                (if (x + 1, t + 1) = (y, s) then (1 : ℝ≥0∞) else 0) +
              ENNReal.ofReal (1 - jumpProb ω x t) *
                (if (x - 1, t + 1) = (y, s) then (1 : ℝ≥0∞) else 0)) = 0 := by
        intro x _
        simp [Prod.mk.injEq, Ne.symm hs]
      have hr0 : ∀ x ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ),
          ENNReal.ofReal (quenchedProb ω (t + 1) x) *
            (if (x, t + 1) = (y, s) then (1 : ℝ≥0∞) else 0) = 0 := by
        intro x _
        simp [Prod.mk.injEq, Ne.symm hs]
      rw [Finset.sum_eq_zero hl0, Finset.sum_eq_zero hr0]

/-- Spatial marginal of the quenched trajectory at step `t`. -/
theorem quenchedWalkLaw_map_fst_eval (ω : Env) (t : ℕ) :
    (quenchedWalkLaw ω).map (fun γ ↦ (γ t).1) =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
        ENNReal.ofReal (quenchedProb ω t x) • Measure.dirac x := by
  have hcomp : (fun γ : ℕ → ℤ × ℕ ↦ (γ t).1) = Prod.fst ∘ (fun γ ↦ γ t) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply t),
    quenchedWalkLaw_map_eval]
  induction (Finset.Icc (-(t : ℤ)) t) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Measure.map_add _ _ measurable_fst, Measure.map_smul,
      Measure.map_dirac' measurable_fst (a, t), ih]
    exact measurable_fst.aemeasurable

/-- Bridge theorem identifying the space-time occupation probability of `quenchedWalkLaw` at
`(x, t)` with the dynamic-programming value `quenchedProb ω t x`. -/
theorem quenchedWalkLaw_eval_eq_quenchedProb (ω : Env) (t : ℕ) (x : ℤ) :
    (quenchedWalkLaw ω).real {γ | γ t = (x, t)} = quenchedProb ω t x := by
  have hset : {γ : ℕ → ℤ × ℕ | γ t = (x, t)} = (fun γ ↦ γ t) ⁻¹' {(x, t)} := rfl
  rw [Measure.real, hset,
    ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton (x, t)),
    quenchedWalkLaw_map_eval]
  simp only [finset_sum_measure_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, Prod.mk.injEq, and_true]
  have hc : ∀ y ∈ Finset.Icc (-(t : ℤ)) t,
      ENNReal.ofReal (quenchedProb ω t y) * (if y = x then (1 : ℝ≥0∞) else 0) =
        if y = x then ENNReal.ofReal (quenchedProb ω t x) else 0 := by
    intro y _
    split_ifs with h1
    · subst h1
      ring
    · simp
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
  split_ifs with hx
  · exact ENNReal.toReal_ofReal (quenchedProb_nonneg ω t x)
  · rw [ENNReal.toReal_zero, quenchedProb_eq_zero_of_notMem_Icc hx]

/-- Bridge theorem identifying the spatial marginal probability `(quenchedWalkLaw ω).real` of
`X(t) = x` with `quenchedProb ω t x`. -/
theorem quenchedWalkLaw_fst_eval_eq_quenchedProb (ω : Env) (t : ℕ) (x : ℤ) :
    (quenchedWalkLaw ω).real {γ | (γ t).1 = x} = quenchedProb ω t x := by
  have hset : {γ : ℕ → ℤ × ℕ | (γ t).1 = x} = (fun γ ↦ (γ t).1) ⁻¹' {x} := rfl
  have hmap : (quenchedWalkLaw ω) ((fun γ : ℕ → ℤ × ℕ ↦ (γ t).1) ⁻¹' {x}) =
      ((quenchedWalkLaw ω).map (fun γ ↦ (γ t).1)) {x} :=
    (Measure.map_apply (measurable_fst.comp (measurable_pi_apply t))
      (measurableSet_singleton x)).symm
  rw [Measure.real, hset, hmap, quenchedWalkLaw_map_fst_eval]
  simp only [finset_sum_measure_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
  have hc : ∀ y ∈ Finset.Icc (-(t : ℤ)) t,
      ENNReal.ofReal (quenchedProb ω t y) * (if y = x then (1 : ℝ≥0∞) else 0) =
        if y = x then ENNReal.ofReal (quenchedProb ω t x) else 0 := by
    intro y _
    split_ifs with h1
    · subst h1
      ring
    · simp
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
  split_ifs with hx
  · exact ENNReal.toReal_ofReal (quenchedProb_nonneg ω t x)
  · rw [ENNReal.toReal_zero, quenchedProb_eq_zero_of_notMem_Icc hx]

/-! ### 3. Right-tail observable `Z_ξ(T)`, cumulative tail `R(X | T)`, and `H = log Z` -/

/-- Cumulative quenched probability of being strictly to the right of `X` at time `T`. -/
def quenchedRightTail (ω : Env) (T : ℕ) (X : ℤ) : ℝ :=
  ∑ x ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ X < x'), quenchedProb ω T x

/-- Unfolding identity for `quenchedRightTail`. -/
theorem quenchedRightTail_def :
    quenchedRightTail = fun (ω : Env) (T : ℕ) (X : ℤ) ↦
      ∑ x ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ X < x'), quenchedProb ω T x := rfl

/-- Evaluation formula for `quenchedRightTail`. -/
@[simp]
theorem quenchedRightTail_apply (ω : Env) (T : ℕ) (X : ℤ) :
    quenchedRightTail ω T X =
      ∑ x ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ X < x'), quenchedProb ω T x := rfl

/-- Quenched probability `Z_ξ(T)` that the diffusively rescaled walk exceeds `ξ` at step `T`. -/
noncomputable def quenchedZ (ξ : ℝ) (T : ℕ) (ω : Env) : ℝ :=
  (quenchedWalkLaw ω).real {γ | ξ < ((γ T).1 : ℝ) / Real.sqrt ((T : ℝ) / 2)}

/-- Unfolding identity for `quenchedZ`. -/
theorem quenchedZ_def :
    quenchedZ = fun (ξ : ℝ) (T : ℕ) (ω : Env) ↦
      (quenchedWalkLaw ω).real {γ | ξ < ((γ T).1 : ℝ) / Real.sqrt ((T : ℝ) / 2)} := rfl

/-- Evaluation formula for `quenchedZ`. -/
@[simp]
theorem quenchedZ_apply (ξ : ℝ) (T : ℕ) (ω : Env) :
    quenchedZ ξ T ω =
      (quenchedWalkLaw ω).real {γ | ξ < ((γ T).1 : ℝ) / Real.sqrt ((T : ℝ) / 2)} := rfl

/-- Logarithmic quenched observable `H_ξ(T) = log Z_ξ(T)`. -/
noncomputable def quenchedH (ξ : ℝ) (T : ℕ) (ω : Env) : ℝ :=
  Real.log (quenchedZ ξ T ω)

/-- Unfolding identity for `quenchedH`. -/
theorem quenchedH_def :
    quenchedH = fun (ξ : ℝ) (T : ℕ) (ω : Env) ↦ Real.log (quenchedZ ξ T ω) := rfl

/-- Evaluation formula for `quenchedH`. -/
@[simp]
theorem quenchedH_apply (ξ : ℝ) (T : ℕ) (ω : Env) :
    quenchedH ξ T ω = Real.log (quenchedZ ξ T ω) := rfl

/-- For `0 < T`, `quenchedZ ξ T ω` equals the cumulative right tail `quenchedRightTail` at the
rounded threshold `⌊ξ * √(T / 2)⌋`. -/
theorem quenchedZ_eq_quenchedRightTail {ξ : ℝ} {T : ℕ} (hT : 0 < T) (ω : Env) :
    quenchedZ ξ T ω = quenchedRightTail ω T ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋ := by
  have hr : 0 < Real.sqrt ((T : ℝ) / 2) := by
    apply Real.sqrt_pos.mpr
    have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    linarith
  let K : ℤ := ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋
  have hset :
      {γ : ℕ → ℤ × ℕ | ξ < ((γ T).1 : ℝ) / Real.sqrt ((T : ℝ) / 2)} =
        (fun γ ↦ (γ T).1) ⁻¹' {x : ℤ | K < x} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [lt_div_iff₀ hr]
    exact Int.floor_lt.symm
  have hmeasT : Measurable (fun γ : ℕ → ℤ × ℕ ↦ (γ T).1) :=
    measurable_fst.comp (measurable_pi_apply T)
  have hmap : (quenchedWalkLaw ω) ((fun γ : ℕ → ℤ × ℕ ↦ (γ T).1) ⁻¹' {x : ℤ | K < x}) =
      ((quenchedWalkLaw ω).map (fun γ ↦ (γ T).1)) {x : ℤ | K < x} :=
    (Measure.map_apply hmeasT (DiscreteMeasurableSpace.forall_measurableSet _)).symm
  rw [quenchedZ_apply, Measure.real, hset, hmap, quenchedWalkLaw_map_fst_eval]
  simp only [finset_sum_measure_apply, smul_apply,
    Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, quenchedRightTail_apply]
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (quenchedProb_nonneg ω T x)

/-- For every `ξ`, `T`, and `ω`, the tail probability `quenchedZ ξ T ω` lies in `[0, 1]`. -/
theorem quenchedZ_mem_Icc (ξ : ℝ) (T : ℕ) (ω : Env) :
    0 ≤ quenchedZ ξ T ω ∧ quenchedZ ξ T ω ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle :
      (quenchedWalkLaw ω) {γ | ξ < ((γ T).1 : ℝ) / Real.sqrt ((T : ℝ) / 2)} ≤
        ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, ← measure_univ (μ := quenchedWalkLaw ω)]
    exact measure_mono (Set.subset_univ _)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle

/-- For each fixed step `t` and site `x`, `ω ↦ quenchedProb ω t x` is measurable on `Env`. -/
theorem measurable_quenchedProb (t : ℕ) (x : ℤ) :
    Measurable (fun ω : Env ↦ quenchedProb ω t x) := by
  induction t generalizing x with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [quenchedProb_succ, jumpProb_apply]
    have hm1 : Measurable (fun ω : Env ↦ max (0 : ℝ) (min 1 (ω (x - 1, t)))) :=
      (measurable_const.max (measurable_const.min measurable_id)).comp
        (measurable_pi_apply (x - 1, t))
    have hm2 : Measurable (fun ω : Env ↦ 1 - max (0 : ℝ) (min 1 (ω (x + 1, t)))) :=
      measurable_const.sub
        ((measurable_const.max (measurable_const.min measurable_id)).comp
          (measurable_pi_apply (x + 1, t)))
    exact (hm1.mul (ih (x - 1))).add (hm2.mul (ih (x + 1)))

/-- The quenched tail observable `ω ↦ quenchedZ ξ T ω` is measurable on `Env`. -/
theorem measurable_quenchedZ (ξ : ℝ) (T : ℕ) : Measurable (quenchedZ ξ T) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 : quenchedZ ξ 0 = fun _ : Env ↦ if ξ < 0 then (1 : ℝ) else 0 := by
      ext ω
      have hset :
          {γ : ℕ → ℤ × ℕ | ξ < ((γ 0).1 : ℝ) / Real.sqrt (((0 : ℕ) : ℝ) / 2)} =
            (fun γ ↦ (γ 0).1) ⁻¹' {x : ℤ | ξ < (x : ℝ) / Real.sqrt (((0 : ℕ) : ℝ) / 2)} :=
        rfl
      have hmeas0 : Measurable (fun γ : ℕ → ℤ × ℕ ↦ (γ 0).1) :=
        measurable_fst.comp (measurable_pi_apply 0)
      have hmap : (quenchedWalkLaw ω)
          ((fun γ : ℕ → ℤ × ℕ ↦ (γ 0).1) ⁻¹'
            {x : ℤ | ξ < (x : ℝ) / Real.sqrt (((0 : ℕ) : ℝ) / 2)}) =
          ((quenchedWalkLaw ω).map (fun γ ↦ (γ 0).1))
            {x : ℤ | ξ < (x : ℝ) / Real.sqrt (((0 : ℕ) : ℝ) / 2)} :=
        (Measure.map_apply hmeas0 (DiscreteMeasurableSpace.forall_measurableSet _)).symm
      rw [quenchedZ_apply, Measure.real, hset, hmap, quenchedWalkLaw_map_fst_eval]
      simp only [Finset.Icc_self, Nat.cast_zero, neg_zero, Finset.sum_singleton,
        quenchedProb_zero, ite_true, ENNReal.ofReal_one, one_smul, Measure.dirac_apply',
        DiscreteMeasurableSpace.forall_measurableSet, Set.indicator_apply, Set.mem_ofPred_eq,
        Int.cast_zero, zero_div, Pi.one_apply]
      split_ifs <;> simp
    rw [h0]
    exact measurable_const
  · have hpos : quenchedZ ξ T = fun ω ↦ quenchedRightTail ω T ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋ :=
      funext (quenchedZ_eq_quenchedRightTail hT)
    rw [hpos]
    simp only [quenchedRightTail_apply]
    exact Finset.measurable_sum _ fun x _ ↦ measurable_quenchedProb T x

/-- The logarithmic quenched observable `ω ↦ quenchedH ξ T ω` is measurable on `Env`. -/
theorem measurable_quenchedH (ξ : ℝ) (T : ℕ) : Measurable (quenchedH ξ T) :=
  Real.measurable_log.comp (measurable_quenchedZ ξ T)

/-- Extreme right-edge occupation probability `quenchedProb ω T T` as a product of `T` steps. -/
theorem quenchedProb_top (ω : Env) (T : ℕ) :
    quenchedProb ω T T = ∏ s ∈ Finset.range T, jumpProb ω (s : ℤ) s := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [quenchedProb_succ, Finset.prod_range_succ]
    have hsub : ((T + 1 : ℕ) : ℤ) - 1 = (T : ℤ) := by push_cast; ring
    have hgt : (T : ℤ) < |((T + 1 : ℕ) : ℤ) + 1| := by
      have : (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) + 1 := by positivity
      rw [abs_of_nonneg this]
      push_cast
      omega
    rw [hsub, quenchedProb_eq_zero_of_abs_gt hgt, mul_zero, add_zero, ih, mul_comm]

/-- Extreme left-edge occupation probability `quenchedProb ω T (-T)` as a product of `T` steps. -/
theorem quenchedProb_bot (ω : Env) (T : ℕ) :
    quenchedProb ω T (-(T : ℤ)) = ∏ s ∈ Finset.range T, (1 - jumpProb ω (-(s : ℤ)) s) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [quenchedProb_succ, Finset.prod_range_succ]
    have hadd : -((T + 1 : ℕ) : ℤ) + 1 = -(T : ℤ) := by push_cast; ring
    have hgt : (T : ℤ) < |-((T + 1 : ℕ) : ℤ) - 1| := by
      have : -((T + 1 : ℕ) : ℤ) - 1 < 0 := by push_cast; omega
      rw [abs_of_neg this]
      push_cast
      omega
    rw [hadd, quenchedProb_eq_zero_of_abs_gt hgt, mul_zero, zero_add, ih, mul_comm]

/-- Strict interior bounds `0 < quenchedZ ξ T ω < 1` inside the open light-cone when all
environment weights lie in `(0, 1)`. -/
theorem quenchedZ_pos_and_lt_one {ξ : ℝ} {T : ℕ} {ω : Env} (hT : 0 < T)
    (hupper : ξ * Real.sqrt ((T : ℝ) / 2) < (T : ℝ))
    (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2))
    (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1) :
    0 < quenchedZ ξ T ω ∧ quenchedZ ξ T ω < 1 := by
  rw [quenchedZ_eq_quenchedRightTail hT]
  let K : ℤ := ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋
  have htop_pos : 0 < quenchedProb ω T T := by
    rw [quenchedProb_top]
    refine Finset.prod_pos fun s _ ↦ ?_
    have hs := hω ((s : ℤ), s)
    rw [jumpProb_of_mem_Icc (Set.Ioo_subset_Icc_self hs)]
    exact hs.1
  have hbot_pos : 0 < quenchedProb ω T (-(T : ℤ)) := by
    rw [quenchedProb_bot]
    refine Finset.prod_pos fun s _ ↦ ?_
    have hs := hω (-(s : ℤ), s)
    rw [jumpProb_of_mem_Icc (Set.Ioo_subset_Icc_self hs)]
    linarith [hs.2]
  have hKT : K < (T : ℤ) :=
    not_le.mp (mt Int.le_floor.mp (not_le.mpr hupper))
  have hTK : -(T : ℤ) ≤ K :=
    Int.le_floor.mpr (by simpa using hlower)
  constructor
  · rw [quenchedRightTail_apply]
    have hmem : (T : ℤ) ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ K < x') := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_rfl⟩, hKT⟩
    exact lt_of_lt_of_le htop_pos
      (Finset.single_le_sum (fun x _ ↦ quenchedProb_nonneg ω T x) hmem)
  · have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.Icc (-(T : ℤ)) T) (fun x' ↦ K < x') (quenchedProb ω T)
    rw [sum_quenchedProb_Icc] at hsplit
    have hmem : -(T : ℤ) ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ ¬ K < x') := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, not_lt.mpr hTK⟩
    have hcomp_pos :
        0 < ∑ x ∈ (Finset.Icc (-(T : ℤ)) T).filter (fun x' ↦ ¬ K < x'),
          quenchedProb ω T x :=
      lt_of_lt_of_le hbot_pos
        (Finset.single_le_sum (fun x _ ↦ quenchedProb_nonneg ω T x) hmem)
    rw [quenchedRightTail_apply]
    linarith

/-- Whenever `0 < T`, `-T ≤ ξ √(T / 2) < T`, and all weights lie in `(0, 1)`, the logarithmic
observable `quenchedH ξ T ω` is strictly negative. -/
theorem quenchedH_neg {ξ : ℝ} {T : ℕ} {ω : Env} (hT : 0 < T)
    (hupper : ξ * Real.sqrt ((T : ℝ) / 2) < (T : ℝ))
    (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2))
    (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1) :
    quenchedH ξ T ω < 0 := by
  have ⟨hpos, hlt⟩ := quenchedZ_pos_and_lt_one hT hupper hlower hω
  exact Real.log_neg hpos hlt

/-- Almost surely under `betaEnvMeasure α β`, `quenchedZ ξ T ω ∈ (0, 1)` and `quenchedH ξ T ω < 0`
for every threshold inside the interior light-cone. -/
theorem ae_quenchedZ_mem_Ioo_and_quenchedH_neg {α β ξ : ℝ} {T : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hupper : ξ * Real.sqrt ((T : ℝ) / 2) < (T : ℝ))
    (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2)) :
    ∀ᵐ ω ∂(betaEnvMeasure α β),
      (0 < quenchedZ ξ T ω ∧ quenchedZ ξ T ω < 1) ∧ quenchedH ξ T ω < 0 :=
  (ae_forall_mem_Ioo_betaEnvMeasure hα hβ).mono fun _ hω ↦
    ⟨quenchedZ_pos_and_lt_one hT hupper hlower hω, quenchedH_neg hT hupper hlower hω⟩

/-- At `T = 1` and `ξ = 0`, `quenchedZ 0 1 ω = ω (0, 0) > 0` for every interior environment `ω`,
whereas the single-site occupation probability `quenchedProb ω 1 ⌊0 * √(1 / 2)⌋` vanishes. -/
theorem quenchedZ_zero_one_ne_quenchedProb {ω : Env} (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1) :
    quenchedZ 0 1 ω = ω (0, 0) ∧
      quenchedProb ω 1 ⌊(0 : ℝ) * Real.sqrt ((1 : ℝ) / 2)⌋ = 0 ∧
      quenchedZ 0 1 ω ≠ quenchedProb ω 1 ⌊(0 : ℝ) * Real.sqrt ((1 : ℝ) / 2)⌋ := by
  have hfloor : ⌊(0 : ℝ) * Real.sqrt ((1 : ℝ) / 2)⌋ = 0 := by simp
  have hZ : quenchedZ 0 1 ω = ω (0, 0) := by
    rw [quenchedZ_eq_quenchedRightTail Nat.one_pos ω, quenchedRightTail_apply]
    have hfloor' : ⌊(0 : ℝ) * Real.sqrt (((1 : ℕ) : ℝ) / 2)⌋ = 0 := by simp
    rw [hfloor']
    have hfilt : (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter (fun x' ↦ 0 < x') = {1} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    have h1 := quenchedProb_top ω 1
    simp only [Finset.prod_range_one, Nat.cast_one, Nat.cast_zero] at h1
    rw [h1, jumpProb_of_mem_Icc (Set.Ioo_subset_Icc_self (hω (0, 0)))]
  have hQ : quenchedProb ω 1 0 = 0 := by
    simp [quenchedProb_succ]
  refine ⟨hZ, ?_, ?_⟩
  · rw [hfloor, hQ]
  · rw [hZ, hfloor, hQ]
    exact ne_of_gt (hω (0, 0)).1

/-- At `T = 2` and `ξ = 0` in the constant environment `3 / 4`, the cumulative tail probability
`quenchedZ` equals `9 / 16` whereas the point mass `quenchedProb` at `0` equals `3 / 8`. -/
theorem quenchedZ_zero_two_const_ne_quenchedProb :
    quenchedZ 0 2 (fun _ ↦ (3 : ℝ) / 4) = 9 / 16 ∧
      quenchedProb (fun _ ↦ (3 : ℝ) / 4) 2 ⌊(0 : ℝ) * Real.sqrt ((2 : ℝ) / 2)⌋ = 3 / 8 ∧
      quenchedZ 0 2 (fun _ ↦ (3 : ℝ) / 4) ≠
        quenchedProb (fun _ ↦ (3 : ℝ) / 4) 2 ⌊(0 : ℝ) * Real.sqrt ((2 : ℝ) / 2)⌋ := by
  let ω₀ : Env := fun _ ↦ (3 : ℝ) / 4
  have hjp : ∀ x t, jumpProb ω₀ x t = 3 / 4 := fun x t ↦
    jumpProb_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hfloor : ⌊(0 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) / 2)⌋ = 0 := by simp
  have hQ1 : quenchedProb ω₀ 2 1 = 0 := by
    simp [quenchedProb_succ]
  have hQ2 : quenchedProb ω₀ 2 2 = 9 / 16 := by
    have h := quenchedProb_top ω₀ 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hjp] at h
    norm_num at h ⊢
  have hQ0 : quenchedProb ω₀ 2 0 = 3 / 8 := by
    simp only [quenchedProb_succ, quenchedProb_zero, hjp]
    norm_num
  have hZ : quenchedZ 0 2 ω₀ = 9 / 16 := by
    rw [quenchedZ_eq_quenchedRightTail (by decide : 0 < 2) ω₀, hfloor, quenchedRightTail_apply]
    have hfilt : (Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).filter (fun x' ↦ 0 < x') = {1, 2} := by
      decide
    rw [hfilt, Finset.sum_pair (by decide), hQ1, hQ2]
    norm_num
  refine ⟨hZ, ?_, ?_⟩
  · change quenchedProb ω₀ 2 ⌊(0 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) / 2)⌋ = 3 / 8
    rw [hfloor, hQ0]
  · change quenchedZ 0 2 ω₀ ≠ quenchedProb ω₀ 2 ⌊(0 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) / 2)⌋
    rw [hZ, hfloor, hQ0]
    norm_num

/-! ### 4. Quenched and sample-averaged bias and diffusion coefficient -/

/-- Sample-averaged drift velocity `(α - β) / (α + β)` of the Beta random walk. -/
noncomputable def sampleBias (α β : ℝ) : ℝ :=
  (α - β) / (α + β)

/-- Unfolding identity for `sampleBias`. -/
theorem sampleBias_def : sampleBias = fun (α β : ℝ) ↦ (α - β) / (α + β) := rfl

/-- Evaluation formula for `sampleBias`. -/
theorem sampleBias_apply (α β : ℝ) : sampleBias α β = (α - β) / (α + β) := rfl

/-- Symmetric parameters `α = β` give zero sample-averaged drift. -/
@[simp]
theorem sampleBias_self (α : ℝ) : sampleBias α α = 0 := by
  simp [sampleBias_apply]

/-- Sample-averaged diffusion coefficient `4 α β / (α + β)^2` of the Beta random walk. -/
noncomputable def sampleDiffusion (α β : ℝ) : ℝ :=
  4 * α * β / (α + β) ^ 2

/-- Unfolding identity for `sampleDiffusion`. -/
theorem sampleDiffusion_def : sampleDiffusion = fun (α β : ℝ) ↦ 4 * α * β / (α + β) ^ 2 := rfl

/-- Evaluation formula for `sampleDiffusion`. -/
@[simp]
theorem sampleDiffusion_apply (α β : ℝ) : sampleDiffusion α β = 4 * α * β / (α + β) ^ 2 := rfl

/-- Symmetric positive parameters `α = β > 0` normalize the diffusion coefficient to `1`. -/
theorem sampleDiffusion_self {α : ℝ} (hα : 0 < α) : sampleDiffusion α α = 1 := by
  rw [sampleDiffusion_apply]
  have hne : (α + α) ^ 2 ≠ 0 := by positivity
  have hsq : 4 * α * α = (α + α) ^ 2 := by ring
  rw [hsq, div_self hne]

/-- Quenched mean position `⟨X(t)⟩_w` in disorder sample `ω`. -/
noncomputable def quenchedMean (ω : Env) (t : ℕ) : ℝ :=
  ∫ γ, ((γ t).1 : ℝ) ∂(quenchedWalkLaw ω)

/-- Unfolding identity for `quenchedMean`. -/
theorem quenchedMean_def :
    quenchedMean = fun (ω : Env) (t : ℕ) ↦ ∫ γ, ((γ t).1 : ℝ) ∂(quenchedWalkLaw ω) := rfl

/-- Evaluation formula for `quenchedMean`. -/
@[simp]
theorem quenchedMean_apply (ω : Env) (t : ℕ) :
    quenchedMean ω t = ∫ γ, ((γ t).1 : ℝ) ∂(quenchedWalkLaw ω) := rfl

/-- Quenched second moment `⟨X(t)^2⟩_w` in disorder sample `ω`. -/
noncomputable def quenchedSqMean (ω : Env) (t : ℕ) : ℝ :=
  ∫ γ, (((γ t).1 : ℝ) ^ 2) ∂(quenchedWalkLaw ω)

/-- Unfolding identity for `quenchedSqMean`. -/
theorem quenchedSqMean_def :
    quenchedSqMean = fun (ω : Env) (t : ℕ) ↦ ∫ γ, (((γ t).1 : ℝ) ^ 2) ∂(quenchedWalkLaw ω) :=
  rfl

/-- Evaluation formula for `quenchedSqMean`. -/
@[simp]
theorem quenchedSqMean_apply (ω : Env) (t : ℕ) :
    quenchedSqMean ω t = ∫ γ, (((γ t).1 : ℝ) ^ 2) ∂(quenchedWalkLaw ω) := rfl

/-- Quenched variance `⟨X(t)^2⟩_w^c = ⟨X(t)^2⟩_w - ⟨X(t)⟩_w^2` in disorder sample `ω`. -/
noncomputable def quenchedVar (ω : Env) (t : ℕ) : ℝ :=
  quenchedSqMean ω t - (quenchedMean ω t) ^ 2

/-- Unfolding identity for `quenchedVar`. -/
theorem quenchedVar_def :
    quenchedVar = fun (ω : Env) (t : ℕ) ↦ quenchedSqMean ω t - (quenchedMean ω t) ^ 2 := rfl

/-- Evaluation formula for `quenchedVar`. -/
@[simp]
theorem quenchedVar_apply (ω : Env) (t : ℕ) :
    quenchedVar ω t = quenchedSqMean ω t - (quenchedMean ω t) ^ 2 := rfl

private theorem integrable_finset_sum_dirac {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (t : Finset ι) (w : ι → ℝ) (g : ι → ℝ) :
    Integrable g (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact integrable_zero_measure
  | insert b t' hb ih =>
    rw [Finset.sum_insert hb]
    exact (Integrable.smul_measure (integrable_dirac (by simp))
      ENNReal.ofReal_ne_top).add_measure ih

private theorem integral_finset_sum_dirac {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (g : ι → ℝ) :
    ∫ x, g x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) =
      ∑ i ∈ s, g i * w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hint1 : Integrable g (ENNReal.ofReal (w a) • Measure.dirac a) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure hint1 (integrable_finset_sum_dirac s w g),
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)),
      smul_eq_mul, mul_comm, ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)]

/-- Expansion of `quenchedMean ω t` as a finite sum over `[-t, t]`. -/
theorem quenchedMean_eq_sum (ω : Env) (t : ℕ) :
    quenchedMean ω t = ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) * quenchedProb ω t x := by
  have hm : AEMeasurable (fun γ : ℕ → ℤ × ℕ ↦ (γ t).1) (quenchedWalkLaw ω) :=
    (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  have hf : AEStronglyMeasurable (fun x : ℤ ↦ (x : ℝ))
      ((quenchedWalkLaw ω).map (fun γ ↦ (γ t).1)) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [quenchedMean_apply, ← integral_map hm hf, quenchedWalkLaw_map_fst_eval]
  exact integral_finset_sum_dirac _ _ (fun x _ ↦ quenchedProb_nonneg ω t x) _

/-- Expansion of `quenchedSqMean ω t` as a finite sum over `[-t, t]`. -/
theorem quenchedSqMean_eq_sum (ω : Env) (t : ℕ) :
    quenchedSqMean ω t = ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) ^ 2 * quenchedProb ω t x := by
  have hm : AEMeasurable (fun γ : ℕ → ℤ × ℕ ↦ (γ t).1) (quenchedWalkLaw ω) :=
    (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  have hf : AEStronglyMeasurable (fun x : ℤ ↦ (x : ℝ) ^ 2)
      ((quenchedWalkLaw ω).map (fun γ ↦ (γ t).1)) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [quenchedSqMean_apply, ← integral_map hm hf, quenchedWalkLaw_map_fst_eval]
  exact integral_finset_sum_dirac _ _ (fun x _ ↦ quenchedProb_nonneg ω t x) _

/-- One-step drift increment identity for the quenched mean `quenchedMean`. -/
theorem quenchedMean_succ (ω : Env) (t : ℕ) :
    quenchedMean ω (t + 1) =
      quenchedMean ω t +
        ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (2 * jumpProb ω x t - 1) * quenchedProb ω t x := by
  rw [quenchedMean_eq_sum ω (t + 1), quenchedMean_eq_sum ω t,
    sum_mul_quenchedProb_succ ω t (fun y : ℤ ↦ (y : ℝ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  push_cast
  ring

/-- One-step second-moment increment identity for `quenchedSqMean`. -/
theorem quenchedSqMean_succ (ω : Env) (t : ℕ) :
    quenchedSqMean ω (t + 1) =
      quenchedSqMean ω t + 1 +
        2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
          (x : ℝ) * (2 * jumpProb ω x t - 1) * quenchedProb ω t x := by
  rw [quenchedSqMean_eq_sum ω (t + 1), quenchedSqMean_eq_sum ω t,
    sum_mul_quenchedProb_succ ω t (fun y : ℤ ↦ (y : ℝ) ^ 2)]
  calc
    ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
        (((x + 1 : ℤ) : ℝ) ^ 2 * jumpProb ω x t +
          ((x - 1 : ℤ) : ℝ) ^ 2 * (1 - jumpProb ω x t)) * quenchedProb ω t x =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
        ((x : ℝ) ^ 2 * quenchedProb ω t x + quenchedProb ω t x +
          2 * ((x : ℝ) * (2 * jumpProb ω x t - 1) * quenchedProb ω t x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring
    _ = ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) ^ 2 * quenchedProb ω t x +
          ∑ x ∈ Finset.Icc (-(t : ℤ)) t, quenchedProb ω t x +
          2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
            (x : ℝ) * (2 * jumpProb ω x t - 1) * quenchedProb ω t x := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) ^ 2 * quenchedProb ω t x + 1 +
          2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
            (x : ℝ) * (2 * jumpProb ω x t - 1) * quenchedProb ω t x := by
      rw [sum_quenchedProb_Icc ω t]

private def pastBox (t : ℕ) : Finset (ℤ × ℕ) :=
  Finset.Icc (-(t : ℤ)) t ×ˢ Finset.range t

private def extendFromFinset (I : Finset (ℤ × ℕ)) (u : I → ℝ) : Env :=
  fun p ↦ if hp : p ∈ I then u ⟨p, hp⟩ else 0

private theorem measurable_extendFromFinset (I : Finset (ℤ × ℕ)) :
    Measurable (extendFromFinset I) := by
  rw [measurable_pi_iff]
  intro p
  unfold extendFromFinset
  split_ifs with hp
  · exact measurable_pi_apply (⟨p, hp⟩ : I)
  · exact measurable_const

private theorem quenchedProb_congr_pastBox {ω₁ ω₂ : Env} {t s : ℕ} (hst : s ≤ t)
    (h : ∀ p ∈ pastBox t, ω₁ p = ω₂ p) (x : ℤ) :
    quenchedProb ω₁ s x = quenchedProb ω₂ s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    have hst' : s < t := Nat.lt_of_succ_le hst
    rw [quenchedProb_succ, quenchedProb_succ]
    congr 1
    · by_cases hx1 : x - 1 ∈ Finset.Icc (-(s : ℤ)) s
      · have hp : (x - 1, s) ∈ pastBox t := by
          rw [pastBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          rw [Finset.mem_Icc] at hx1
          exact ⟨⟨by omega, by omega⟩, hst'⟩
        rw [jumpProb_apply, jumpProb_apply, h _ hp, ih hst'.le (x - 1)]
      · rw [quenchedProb_eq_zero_of_notMem_Icc hx1,
          quenchedProb_eq_zero_of_notMem_Icc hx1, mul_zero, mul_zero]
    · by_cases hx2 : x + 1 ∈ Finset.Icc (-(s : ℤ)) s
      · have hp : (x + 1, s) ∈ pastBox t := by
          rw [pastBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          rw [Finset.mem_Icc] at hx2
          exact ⟨⟨by omega, by omega⟩, hst'⟩
        rw [jumpProb_apply, jumpProb_apply, h _ hp, ih hst'.le (x + 1)]
      · rw [quenchedProb_eq_zero_of_notMem_Icc hx2,
          quenchedProb_eq_zero_of_notMem_Icc hx2, mul_zero, mul_zero]

/-- Under `betaEnvMeasure α β`, the step-`t` jump probability `jumpProb · x t` is independent
of the time-`t` occupation probability `quenchedProb · t y`. -/
theorem indepFun_jumpProb_quenchedProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x y : ℤ) (t : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ jumpProb ω x t) (fun ω ↦ quenchedProb ω t y) (betaEnvMeasure α β) := by
  rw [betaEnvMeasure_def]
  let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have hiid : ProbabilityTheory.iIndepFun (fun (p : ℤ × ℕ) (ω : Env) ↦ ω p)
      (Measure.infinitePi (fun _ : ℤ × ℕ ↦ ProbabilityTheory.betaMeasure α β)) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (w : ℝ) ↦ w) (fun _ ↦ measurable_id)
  let S : Finset (ℤ × ℕ) := {(x, t)}
  have hdisj : Disjoint S (pastBox t) := by
    rw [Finset.disjoint_singleton_left, pastBox, Finset.mem_product, Finset.mem_range]
    intro h
    exact Nat.lt_irrefl t h.2
  have hind_fin := ProbabilityTheory.iIndepFun.indepFun_finset S (pastBox t) hdisj hiid
    (fun p ↦ measurable_pi_apply p)
  let pS : S := ⟨(x, t), Finset.mem_singleton_self _⟩
  let φ : (S → ℝ) → ℝ := fun u ↦ max 0 (min 1 (u pS))
  let ψ : (pastBox t → ℝ) → ℝ :=
    fun u ↦ quenchedProb (extendFromFinset (pastBox t) u) t y
  have hφ : Measurable φ :=
    (measurable_const.max (measurable_const.min measurable_id)).comp
      (measurable_pi_apply pS)
  have hψ : Measurable ψ :=
    (measurable_quenchedProb t y).comp (measurable_extendFromFinset (pastBox t))
  have hcomp := hind_fin.comp hφ hψ
  have heq1 : (φ ∘ fun (ω : Env) (i : S) ↦ ω i.1) = fun ω ↦ jumpProb ω x t := rfl
  have heq2 : (ψ ∘ fun (ω : Env) (i : pastBox t) ↦ ω i.1) = fun ω ↦ quenchedProb ω t y := by
    ext ω
    change quenchedProb (extendFromFinset (pastBox t) ((pastBox t).restrict ω)) t y =
      quenchedProb ω t y
    refine quenchedProb_congr_pastBox le_rfl (fun p hp ↦ ?_) y
    simp [extendFromFinset, hp]
  rwa [heq1, heq2] at hcomp

private theorem integral_jumpProb_betaEnvMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℤ) (t : ℕ) :
    ∫ ω, jumpProb ω x t ∂(betaEnvMeasure α β) = α / (α + β) := by
  have hm : AEMeasurable (fun ω : Env ↦ ω (x, t)) (betaEnvMeasure α β) :=
    (measurable_pi_apply (x, t)).aemeasurable
  have hf : AEStronglyMeasurable (fun w : ℝ ↦ max 0 (min 1 w))
      ((betaEnvMeasure α β).map (fun ω ↦ ω (x, t))) :=
    (measurable_const.max (measurable_const.min measurable_id)).aestronglyMeasurable
  simp_rw [jumpProb_apply]
  have hmap := integral_map hm hf
  rw [← hmap, betaEnvMeasure_map_eval hα hβ (x, t)]
  have hae : (fun w : ℝ ↦ max 0 (min 1 w)) =ᵐ[ProbabilityTheory.betaMeasure α β] id := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with w hw
    simp [min_eq_right hw.2, max_eq_right hw.1]
  rw [integral_congr_ae hae]
  exact TauCeti.Probability.integral_id_betaMeasure hα hβ

private theorem integrable_quenchedProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) (x : ℤ) :
    Integrable (fun ω ↦ quenchedProb ω t x) (betaEnvMeasure α β) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  refine Integrable.of_bound (measurable_quenchedProb t x).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (quenchedProb_nonneg ω t x)]
    exact quenchedProb_le_one ω t x

private theorem integrable_two_mul_jumpProb_sub_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℤ) (t : ℕ) :
    Integrable (fun ω ↦ 2 * jumpProb ω x t - 1) (betaEnvMeasure α β) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hm : Measurable (fun ω : Env ↦ 2 * jumpProb ω x t - 1) := by
    simp only [jumpProb_apply]
    exact (measurable_const.mul
      ((measurable_const.max (measurable_const.min measurable_id)).comp
        (measurable_pi_apply (x, t)))).sub measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [jumpProb_nonneg ω x t, jumpProb_le_one ω x t]

private theorem integral_two_mul_jumpProb_sub_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℤ) (t : ℕ) :
    ∫ ω, (2 * jumpProb ω x t - 1) ∂(betaEnvMeasure α β) = sampleBias α β := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hint : Integrable (fun ω ↦ jumpProb ω x t) (betaEnvMeasure α β) := by
    refine Integrable.of_bound
      (((measurable_const.max (measurable_const.min measurable_id)).comp
        (measurable_pi_apply (x, t)))).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (jumpProb_nonneg ω x t)]
      exact jumpProb_le_one ω x t
  rw [integral_sub (hint.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_jumpProb_betaEnvMeasure hα hβ x t, integral_const, probReal_univ, one_smul,
    sampleBias_apply]
  have hne : α + β ≠ 0 := by linarith
  field_simp
  ring

private theorem integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_quenchedMean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    Integrable (fun ω ↦ quenchedMean ω t) (betaEnvMeasure α β) := by
  have heq : (fun ω ↦ quenchedMean ω t) =
      fun ω ↦ ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) * quenchedProb ω t x :=
    funext fun ω ↦ quenchedMean_eq_sum ω t
  rw [heq]
  exact integrable_finset_sum _ fun x _ ↦ (integrable_quenchedProb hα hβ t x).const_mul _

private theorem integrable_quenchedSqMean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    Integrable (fun ω ↦ quenchedSqMean ω t) (betaEnvMeasure α β) := by
  have heq : (fun ω ↦ quenchedSqMean ω t) =
      fun ω ↦ ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (x : ℝ) ^ 2 * quenchedProb ω t x :=
    funext fun ω ↦ quenchedSqMean_eq_sum ω t
  rw [heq]
  exact integrable_finset_sum _ fun x _ ↦ (integrable_quenchedProb hα hβ t x).const_mul _

private theorem integrable_drift_mul_quenchedProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℤ) (t : ℕ) :
    Integrable (fun ω ↦ (2 * jumpProb ω x t - 1) * quenchedProb ω t x)
      (betaEnvMeasure α β) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hm := (integrable_two_mul_jumpProb_sub_one hα hβ x t).aestronglyMeasurable.mul
    (measurable_quenchedProb t x).aestronglyMeasurable
  refine Integrable.of_bound hm 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedProb_nonneg ω t x)]
    have h1 : |2 * jumpProb ω x t - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [jumpProb_nonneg ω x t, jumpProb_le_one ω x t]
    nlinarith [quenchedProb_nonneg ω t x, quenchedProb_le_one ω t x]

private theorem integral_drift_mul_quenchedProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℤ) (t : ℕ) :
    ∫ ω, (2 * jumpProb ω x t - 1) * quenchedProb ω t x ∂(betaEnvMeasure α β) =
      sampleBias α β * ∫ ω, quenchedProb ω t x ∂(betaEnvMeasure α β) := by
  have hind : ProbabilityTheory.IndepFun
      (fun ω ↦ 2 * jumpProb ω x t - 1) (fun ω ↦ quenchedProb ω t x) (betaEnvMeasure α β) := by
    have hlin : Measurable (fun w : ℝ ↦ 2 * w - 1) := by fun_prop
    exact (indepFun_jumpProb_quenchedProb hα hβ x x t).comp hlin measurable_id
  rw [hind.integral_fun_mul_eq_mul_integral
      (integrable_two_mul_jumpProb_sub_one hα hβ x t).aestronglyMeasurable
      (measurable_quenchedProb t x).aestronglyMeasurable,
    integral_two_mul_jumpProb_sub_one hα hβ x t]

/-- Sample-averaged quenched mean position equals `sampleBias α β * t`. -/
theorem sample_avg_quenchedMean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    ∫ ω, quenchedMean ω t ∂(betaEnvMeasure α β) = sampleBias α β * (t : ℝ) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  induction t with
  | zero =>
    have h0 : (fun ω : Env ↦ quenchedMean ω 0) = fun _ ↦ 0 := by
      ext ω
      rw [quenchedMean_eq_sum]
      simp
    simp only [h0, integral_zero, Nat.cast_zero, mul_zero]
  | succ t ih =>
    have hstep : (fun ω ↦ quenchedMean ω (t + 1)) =
        fun ω ↦ quenchedMean ω t +
          ∑ x ∈ Finset.Icc (-(t : ℤ)) t, (2 * jumpProb ω x t - 1) * quenchedProb ω t x :=
      funext fun ω ↦ quenchedMean_succ ω t
    rw [hstep, integral_add (integrable_quenchedMean hα hβ t)
      (integrable_finset_sum _ fun x _ ↦ integrable_drift_mul_quenchedProb hα hβ x t),
      ih, integral_finset_sum _ (fun x _ ↦ integrable_drift_mul_quenchedProb hα hβ x t)]
    simp_rw [integral_drift_mul_quenchedProb hα hβ _ t, ← Finset.mul_sum,
      ← integral_finset_sum _ (fun x _ ↦ integrable_quenchedProb hα hβ t x),
      sum_quenchedProb_Icc, integral_const, probReal_univ, one_smul]
    push_cast
    ring

/-- Annealed position variance equals `sampleDiffusion α β * t` for every step `t : ℕ`. -/
theorem annealed_variance_eq_sampleDiffusion_mul_time {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℕ) :
    ∫ ω, quenchedSqMean ω t ∂(betaEnvMeasure α β) -
        (∫ ω, quenchedMean ω t ∂(betaEnvMeasure α β)) ^ 2 =
      sampleDiffusion α β * (t : ℝ) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  rw [sample_avg_quenchedMean hα hβ t]
  induction t with
  | zero =>
    have h0 : (fun ω : Env ↦ quenchedSqMean ω 0) = fun _ ↦ 0 := by
      ext ω
      rw [quenchedSqMean_eq_sum]
      simp
    simp only [h0, integral_zero, Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
  | succ t ih =>
    have hstep : (fun ω ↦ quenchedSqMean ω (t + 1)) =
        fun ω ↦ (quenchedSqMean ω t + 1) +
          2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
            (x : ℝ) * ((2 * jumpProb ω x t - 1) * quenchedProb ω t x) := by
      ext ω
      rw [quenchedSqMean_succ]
      simp only [mul_assoc]
    have hint_sum : Integrable
        (fun ω ↦ ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
          (x : ℝ) * ((2 * jumpProb ω x t - 1) * quenchedProb ω t x))
        (betaEnvMeasure α β) :=
      integrable_finset_sum _ fun x _ ↦ (integrable_drift_mul_quenchedProb hα hβ x t).const_mul _
    rw [hstep,
      integral_add (f := fun ω ↦ quenchedSqMean ω t + 1)
        (g := fun ω ↦ 2 * ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
          (x : ℝ) * ((2 * jumpProb ω x t - 1) * quenchedProb ω t x))
        ((integrable_quenchedSqMean hα hβ t).add (integrable_const 1))
        (hint_sum.const_mul 2),
      integral_add (f := fun ω ↦ quenchedSqMean ω t) (g := fun _ ↦ (1 : ℝ))
        (integrable_quenchedSqMean hα hβ t) (integrable_const 1),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finset_sum _ (fun x _ ↦ (integrable_drift_mul_quenchedProb hα hβ x t).const_mul _)]
    have hsum_eval :
        ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
            ∫ ω, (x : ℝ) * ((2 * jumpProb ω x t - 1) * quenchedProb ω t x)
              ∂(betaEnvMeasure α β) =
          sampleBias α β * (sampleBias α β * (t : ℝ)) := by
      calc
        ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
            ∫ ω, (x : ℝ) * ((2 * jumpProb ω x t - 1) * quenchedProb ω t x)
              ∂(betaEnvMeasure α β)
          = ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
              (x : ℝ) * (sampleBias α β * ∫ ω, quenchedProb ω t x ∂(betaEnvMeasure α β)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [integral_const_mul, integral_drift_mul_quenchedProb hα hβ x t]
        _ = sampleBias α β *
              ∑ x ∈ Finset.Icc (-(t : ℤ)) t,
                ∫ ω, (x : ℝ) * quenchedProb ω t x ∂(betaEnvMeasure α β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [integral_const_mul]
            ring
        _ = sampleBias α β * ∫ ω, quenchedMean ω t ∂(betaEnvMeasure α β) := by
            rw [← integral_finset_sum _
              (fun x _ ↦ (integrable_quenchedProb hα hβ t x).const_mul _)]
            congr 1
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            exact (quenchedMean_eq_sum ω t).symm
        _ = sampleBias α β * (sampleBias α β * (t : ℝ)) := by
            rw [sample_avg_quenchedMean hα hβ t]
    rw [hsum_eval]
    have hdiff_id : 1 - sampleBias α β ^ 2 = sampleDiffusion α β := by
      rw [sampleBias_apply, sampleDiffusion_apply]
      have hne : α + β ≠ 0 := by linarith
      field_simp
      ring
    push_cast
    linarith [ih, hdiff_id]

/-- At `t = 1`, the sample-averaged quenched variance equals
`4 α β / ((α + β)(α + β + 1))`, strictly smaller than `sampleDiffusion α β * 1`. -/
theorem sample_avg_quenchedVar_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ ω, quenchedVar ω 1 ∂(betaEnvMeasure α β) = 4 * α * β / ((α + β) * (α + β + 1)) ∧
      ∫ ω, quenchedVar ω 1 ∂(betaEnvMeasure α β) < sampleDiffusion α β * (1 : ℝ) := by
  have hvar1 : ∀ ω : Env, quenchedVar ω 1 = 4 * jumpProb ω 0 0 * (1 - jumpProb ω 0 0) := by
    intro ω
    have hmean1 : quenchedMean ω 1 = 2 * jumpProb ω 0 0 - 1 := by
      have h0 : quenchedMean ω 0 = 0 := by
        rw [quenchedMean_eq_sum]
        simp
      have h := quenchedMean_succ ω 0
      rw [h0] at h
      simpa using h
    have hsq1 : quenchedSqMean ω 1 = 1 := by
      have h0 : quenchedSqMean ω 0 = 0 := by
        rw [quenchedSqMean_eq_sum]
        simp
      have h := quenchedSqMean_succ ω 0
      rw [h0] at h
      simpa using h
    rw [quenchedVar_apply, hsq1, hmean1]
    ring
  have hm : AEMeasurable (fun ω : Env ↦ ω (0, 0)) (betaEnvMeasure α β) :=
    (measurable_pi_apply (0, 0)).aemeasurable
  let g : ℝ → ℝ := fun w ↦ 4 * max 0 (min 1 w) * (1 - max 0 (min 1 w))
  have hg : AEStronglyMeasurable g ((betaEnvMeasure α β).map (fun ω ↦ ω (0, 0))) := by
    have hmeas : Measurable g := by
      unfold g
      have h1 : Measurable (fun w : ℝ ↦ max 0 (min 1 w)) :=
        measurable_const.max (measurable_const.min measurable_id)
      fun_prop
    exact hmeas.aestronglyMeasurable
  have heval : ∫ ω, quenchedVar ω 1 ∂(betaEnvMeasure α β) =
      4 * α * β / ((α + β) * (α + β + 1)) := by
    have hcomp : (fun ω : Env ↦ quenchedVar ω 1) = fun ω ↦ g (ω (0, 0)) :=
      funext hvar1
    have hmap := integral_map hm hg
    rw [hcomp, ← hmap, betaEnvMeasure_map_eval hα hβ (0, 0)]
    have hae : g =ᵐ[ProbabilityTheory.betaMeasure α β] fun w : ℝ ↦ 4 * (w ^ 1 - w ^ 2) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with w hw
      simp only [g, min_eq_right hw.2, max_eq_right hw.1]
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sub (TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1)
        (TauCeti.Probability.integrable_pow_betaMeasure hα hβ 2),
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 1,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    have hne1 : α + β ≠ 0 := by linarith
    have hne2 : α + β + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨heval, ?_⟩
  rw [heval, sampleDiffusion_apply, mul_one]
  have hnum : 0 < 4 * α * β := by positivity
  have hden1 : 0 < (α + β) ^ 2 := by positivity
  have hlt : (α + β) ^ 2 < (α + β) * (α + β + 1) := by nlinarith
  exact div_lt_div_of_pos_left hnum hden1 hlt

end Papers.arxiv_2307_15041
