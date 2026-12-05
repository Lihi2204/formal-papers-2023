module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v1), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Core Definitions for Communication-Constrained Bandits under Additive Gaussian Noise

This module defines the mathematical model of the distributed stochastic multi-armed bandit
(SMAB) problem over an additive white Gaussian noise (AWGN) channel from Section 2 of
Mayekar, Scarlett, and Tan (`arXiv:2304.12680v1`):

* Sub-Gaussian random variables with variance factor `v : ℝ≥0` via
  `ProbabilityTheory.HasSubgaussianMGF`, together with mean-zero (`integral_eq_zero`),
  second-moment (`integral_sq_le`), Gaussian law, linear scaling, and independent-sum lemmas.
* The arm reward distribution class `IsArmRewardDist B` ($\mathcal{P}$) and $K$-arm bandit
  instances `BanditInstance K B` ($\mathcal{E} = \mathcal{P}^K$), along with arm means, optimal
  mean, suboptimality gaps, and the $2B$ gap bound.
* The signal-to-noise ratio `snr P vNoise = P / vNoise`, sequential histories, randomized
  bandit algorithms `BanditAlgorithm`, memoryless encoders `MemorylessEncoder`, joint
  communication schemes `ChannelScheme`, conditional and unconditional power constraints,
  canonical product probability measure `protocolMeasure`, transcript law `transcriptLaw`,
  pull counts, UCB index `ucbIndex`, expected regret `expectedRegret`, and minimax regret
  `minimaxRegret`.

## Main declarations

* `Papers.«arxiv-2304.12680».HasSubgaussianMGF.integral_sq_le`: second moment bound
  $\mathbb{E}[X^2] \le c$ for a sub-Gaussian random variable with variance factor $c$.
* `Papers.«arxiv-2304.12680».hasSubgaussianMGF_of_hasLaw_gaussianReal`: a centered Gaussian
  random variable with variance $v$ has sub-Gaussian MGF with variance factor $v$.
* `Papers.«arxiv-2304.12680».IsArmRewardDist`, `Papers.«arxiv-2304.12680».BanditInstance`:
  the class $\mathcal{P}$ of $1$-sub-Gaussian arm distributions with second moment $\le B^2$,
  and $K$-tuples $\mathcal{E} = \mathcal{P}^K$.
* `Papers.«arxiv-2304.12680».snr`, `Papers.«arxiv-2304.12680».BanditAlgorithm`,
  `Papers.«arxiv-2304.12680».MemorylessEncoder`, `Papers.«arxiv-2304.12680».ChannelScheme`:
  protocol components for the distributed SMAB over an AWGN channel.
* `Papers.«arxiv-2304.12680».SatisfiesCondPowerConstraint`,
  `Papers.«arxiv-2304.12680».SatisfiesPowerConstraint`: conditional (per-round given history)
  and unconditional second-moment power constraints $\le P$.
* `Papers.«arxiv-2304.12680».protocolMeasure`, `Papers.«arxiv-2304.12680».transcriptLaw`,
  `Papers.«arxiv-2304.12680».pullCount`, `Papers.«arxiv-2304.12680».empMean`,
  `Papers.«arxiv-2304.12680».ucbIndex`, `Papers.«arxiv-2304.12680».expectedRegret`,
  `Papers.«arxiv-2304.12680».minimaxRegret`: probability space, UCB index, regret, and minimax
  regret.

## Source correspondence

* `main.tex` Section 2 (`\eqref{eq:Power_Constraint}`,
  `\eqref{eq:Channel_Output}`, Definition 2.1, `\eqref{eq:Bounded_Mean}`,
  `\eqref{e:minmax_regret}`, and the UCB index definition).

## Formalization notes

* Equation `\eqref{eq:Power_Constraint}` writes the power constraint as an unconditional
  expectation $\mathbb{E}[C_t(X_{t, A_t}, S_t)^2] \le P$ (guarded here with explicit
  square-integrability against Bochner-integral totalization). We define both
  `SatisfiesPowerConstraint` and the stronger per-state `SatisfiesCondPowerConstraint`, and define
  `minimaxRegret` over all schemes (with arbitrary measurable side-information spaces `S`)
  satisfying `SatisfiesPowerConstraint`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Sub-Gaussian moment bounds and Gaussian bridge -/

section SubgaussianHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma hasDerivAt_exp_half_mul_sq (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2)) (c * t * Real.exp (c * t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x ^ 2 / 2) (c * (2 * t) / 2) t := by
    simpa using (((hasDerivAt_id t).pow 2).const_mul c).div_const 2
  convert h1.exp using 1
  ring

private lemma hasDerivAt_deriv_exp_half_mul_sq_zero (c : ℝ) :
    HasDerivAt (deriv (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2))) c 0 := by
  have heq : deriv (fun x : ℝ ↦ Real.exp (c * x ^ 2 / 2)) =
      fun x : ℝ ↦ c * x * Real.exp (c * x ^ 2 / 2) := by
    ext x
    exact (hasDerivAt_exp_half_mul_sq c x).deriv
  rw [heq]
  have ha : HasDerivAt (fun x : ℝ ↦ c * x) (c * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul c
  have hb := hasDerivAt_exp_half_mul_sq c 0
  convert ha.mul hb using 1
  simp

/-- A sub-Gaussian random variable `X` with variance factor `c : ℝ≥0` satisfies the second
moment bound `∫ ω, X ω ^ 2 ∂μ ≤ c`. -/
theorem HasSubgaussianMGF.integral_sq_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  by_contra hlt
  push Not at hlt
  have hm : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    simp [hX.integrableExpSet_eq_univ]
  let f : ℝ → ℝ := fun t ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦ f t - mgf X μ t
  have hg0 : g 0 = 0 := by simp [g, f]
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ sub_nonneg.mpr (hX.mgf_le t)
  have hg_diff : ∀ t, DifferentiableAt ℝ g t := fun t ↦
    (Differentiable.differentiableAt (by fun_prop)).sub
      (differentiableAt_mgf (by simp [hX.integrableExpSet_eq_univ]))
  have hgd_fn : ∀ t, deriv g t = deriv f t - deriv (mgf X μ) t := fun t ↦
    deriv_sub (Differentiable.differentiableAt (by fun_prop))
      (differentiableAt_mgf (by simp [hX.integrableExpSet_eq_univ]))
  have hgd0 : deriv g 0 = 0 := by
    rw [hgd_fn 0, (hasDerivAt_exp_half_mul_sq c 0).deriv, deriv_mgf_zero hm, hX.integral_eq_zero]
    simp
  have hmgf_d1 : HasDerivAt (deriv (mgf X μ)) (∫ ω, X ω ^ 2 ∂μ) 0 := by
    have h1 := hasDerivAt_iteratedDeriv_mgf hm 1
    rw [iteratedDeriv_one] at h1
    simpa using h1
  have hgd_deriv0 : HasDerivAt (deriv g) ((c : ℝ) - ∫ ω, X ω ^ 2 ∂μ) 0 := by
    have heq : deriv g = fun t ↦ deriv f t - deriv (mgf X μ) t := funext hgd_fn
    rw [heq]
    exact (hasDerivAt_deriv_exp_half_mul_sq_zero c).sub hmgf_d1
  have hslope := hgd_deriv0.tendsto_slope_zero
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0, s⁻¹ • (deriv g (0 + s) - deriv g 0) < 0 :=
    hslope.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_pos
    (fun x _ ↦ (hg_diff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg_diff x).hasDerivAt)
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
    exact hs_mem.2.trans (half_lt_self hδ_pos)
  have hs_slope_neg : s⁻¹ • (deriv g (0 + s) - deriv g 0) < 0 := hδ hs_dist hs_mem.1.ne'
  rw [zero_add, hgd0, sub_zero, smul_eq_mul] at hs_slope_neg
  have hds_neg : deriv g s < 0 := by
    by_contra hds_nonneg
    push Not at hds_nonneg
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hs_mem.1.le) hds_nonneg) hs_slope_neg
  have hds_nonneg : 0 ≤ deriv g s := by
    rw [hs_eq, hg0, sub_zero, sub_zero]
    exact div_nonneg (hg_nonneg t) ht_pos.le
  linarith

/-- A real random variable with centered Gaussian law `gaussianReal 0 v` has a sub-Gaussian MGF
with variance factor `v`. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) μ) :
    HasSubgaussianMGF Z v μ where
  integrable_exp_mul t := by
    have hi : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal t
    rw [← hZ.map_eq] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hZ.aemeasurable).mp hi
  mgf_le t := by
    rw [mgf_gaussianReal hZ t]
    simp

/-- Adding an independent scaled Gaussian variable `a * Z` (with `Z ~ gaussianReal 0 v`) to a
sub-Gaussian variable `X` with variance factor `c` yields a sub-Gaussian variable with variance
factor `c + a^2 * v`. -/
theorem HasSubgaussianMGF.add_const_mul_gaussian {X Z : Ω → ℝ} {c v : ℝ≥0} (a : ℝ)
    (hX : HasSubgaussianMGF X c μ) (hZ : HasLaw Z (gaussianReal 0 v) μ)
    (hindep : IndepFun X Z μ) :
    HasSubgaussianMGF (fun ω ↦ X ω + a * Z ω)
      (c + NNReal.mk (a ^ 2) (sq_nonneg a) * v) μ := by
  have hZsg : HasSubgaussianMGF (fun ω ↦ a * Z ω) (NNReal.mk (a ^ 2) (sq_nonneg a) * v) μ :=
    (hasSubgaussianMGF_of_hasLaw_gaussianReal hZ).const_mul a
  have hindep' : IndepFun X (fun ω ↦ a * Z ω) μ :=
    hindep.comp measurable_id (measurable_const.mul measurable_id)
  exact hX.add_of_indepFun hZsg hindep'

/-- The empirical average of `n` independent sub-Gaussian variables each with variance factor `c`
has a sub-Gaussian MGF with variance factor `c / n` (for `0 < n`). -/
theorem HasSubgaussianMGF.mean_of_iIndepFun {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {c : ℝ≥0}
    (h_indep : iIndepFun X μ) (hX : ∀ i, HasSubgaussianMGF (X i) c μ) :
    HasSubgaussianMGF (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω)
      (c / (n : ℝ≥0)) μ := by
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, X i ω) (∑ _ : Fin n, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun h_indep (fun i _ ↦ hX i)
  have hscaled := hsum.const_mul (n : ℝ)⁻¹
  have hparam : NNReal.mk ((n : ℝ)⁻¹ ^ 2) (sq_nonneg _) * (∑ _ : Fin n, c) = c / (n : ℝ≥0) := by
    ext
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [NNReal.coe_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mk]
    field_simp [hnR]
  convert hscaled using 2
  exact hparam.symm

end SubgaussianHelpers

/-! ### Arm reward distributions and bandit instances -/

section BanditModel

/-- A Borel probability measure `P` on `ℝ` belongs to `IsSubgaussianArmDist c B` if its centered
version `x ↦ x - ∫ y, y ∂P` has a sub-Gaussian MGF with variance factor `c : ℝ≥0` and its second
moment satisfies `∫ x, x ^ 2 ∂P ≤ B ^ 2`. -/
structure IsSubgaussianArmDist (c : ℝ≥0) (B : ℝ) (P : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure P
  subgaussian_centered : HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂P) c P
  second_moment_le : ∫ x, x ^ 2 ∂P ≤ B ^ 2

/-- A Borel probability measure `P` on `ℝ` belongs to the standing arm reward distribution class
`IsArmRewardDist B` ($\mathcal{P}$) if its centered version has sub-Gaussian variance factor `1`
and its second moment satisfies $\int x^2\,dP(x) \le B^2$. -/
abbrev IsArmRewardDist (B : ℝ) (P : Measure ℝ) : Prop := IsSubgaussianArmDist 1 B P

/-- The mean reward $\mu(P) = \int x\,dP(x)$ of an arm distribution `P : Measure ℝ`. -/
noncomputable def armMean (P : Measure ℝ) : ℝ := ∫ x, x ∂P

/-- Definitional formula for `armMean`. -/
theorem armMean_def (P : Measure ℝ) : armMean P = ∫ x, x ∂P := rfl

namespace IsSubgaussianArmDist

/-- Under `IsSubgaussianArmDist c B P`, the identity `id : ℝ → ℝ` belongs to `Lp ℝ 2 P`. -/
theorem memLp_two {c : ℝ≥0} {B : ℝ} {P : Measure ℝ} (hP : IsSubgaussianArmDist c B P) :
    MemLp (id : ℝ → ℝ) 2 P := by
  have : IsProbabilityMeasure P := hP.isProb
  have hcent : MemLp (fun x : ℝ ↦ x - armMean P) 2 P := hP.subgaussian_centered.memLp 2
  have hconst : MemLp (fun _ : ℝ ↦ armMean P) 2 P := memLp_const (armMean P)
  have hsum : MemLp ((fun x : ℝ ↦ x - armMean P) + fun _ : ℝ ↦ armMean P) 2 P :=
    hcent.add hconst
  have heq : ((fun x : ℝ ↦ x - armMean P) + fun _ : ℝ ↦ armMean P) = id := by
    ext x
    simp
  rwa [heq] at hsum

/-- Under `IsSubgaussianArmDist c B P`, `x ↦ x ^ 2` is `P`-integrable. -/
theorem integrable_sq {c : ℝ≥0} {B : ℝ} {P : Measure ℝ} (hP : IsSubgaussianArmDist c B P) :
    Integrable (fun x : ℝ ↦ x ^ 2) P :=
  (memLp_two hP).integrable_sq

/-- Under `IsSubgaussianArmDist c B P`, `id : ℝ → ℝ` is `P`-integrable. -/
theorem integrable_id {c : ℝ≥0} {B : ℝ} {P : Measure ℝ} (hP : IsSubgaussianArmDist c B P) :
    Integrable (id : ℝ → ℝ) P := by
  have : IsProbabilityMeasure P := hP.isProb
  exact (memLp_two hP).integrable one_le_two

/-- The squared mean of an arm in `IsSubgaussianArmDist c B P` satisfies `armMean P ^ 2 ≤ B ^ 2`. -/
theorem armMean_sq_le {c : ℝ≥0} {B : ℝ} {P : Measure ℝ} (hP : IsSubgaussianArmDist c B P) :
    armMean P ^ 2 ≤ B ^ 2 := by
  have : IsProbabilityMeasure P := hP.isProb
  have hnonneg : 0 ≤ ∫ x, (x - armMean P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ x, (x - armMean P) ^ 2 ∂P = (∫ x, x ^ 2 ∂P) - armMean P ^ 2 := by
    have h1 := integrable_sq hP
    have h2 : Integrable (fun x : ℝ ↦ 2 * armMean P * x) P := (integrable_id hP).const_mul _
    have h3 : Integrable (fun _ : ℝ ↦ armMean P ^ 2) P := integrable_const _
    have hfun : (fun x : ℝ ↦ (x - armMean P) ^ 2) =
        fun x ↦ x ^ 2 - 2 * armMean P * x + armMean P ^ 2 := by ext x; ring
    rw [hfun, integral_add (f := fun x ↦ x ^ 2 - 2 * armMean P * x) (h1.sub h2) h3,
      integral_sub (f := fun x ↦ x ^ 2) h1 h2, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ x, x ^ 2 ∂P) - 2 * armMean P * armMean P + armMean P ^ 2 = _
    ring
  linarith [hP.second_moment_le]

/-- For `0 ≤ B`, the mean of an arm in `IsSubgaussianArmDist c B P` satisfies `|armMean P| ≤ B`. -/
theorem abs_armMean_le {c : ℝ≥0} {B : ℝ} {P : Measure ℝ} (hP : IsSubgaussianArmDist c B P)
    (hB : 0 ≤ B) :
    |armMean P| ≤ B := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (armMean_sq_le hP)

/-- The Gaussian distribution `gaussianReal m c` belongs to `IsSubgaussianArmDist c B` whenever
`m ^ 2 + c ≤ B ^ 2`. -/
theorem of_gaussianReal {m B : ℝ} {c : ℝ≥0} (hm : m ^ 2 + (c : ℝ) ≤ B ^ 2) :
    IsSubgaussianArmDist c B (gaussianReal m c) where
  isProb := inferInstance
  subgaussian_centered := by
    have hlaw : HasLaw (fun x : ℝ ↦ x - ∫ y, y ∂gaussianReal m c) (gaussianReal 0 c)
        (gaussianReal m c) := by
      rw [integral_id_gaussianReal]
      have hid : HasLaw (id : ℝ → ℝ) (gaussianReal m c) (gaussianReal m c) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      simpa using gaussianReal_sub_const (μ := m) (v := c) hid m
    exact hasSubgaussianMGF_of_hasLaw_gaussianReal hlaw
  second_moment_le := by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := c)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simp only [integral_id_gaussianReal] at hv
    have hexp : ∫ x, (x - m) ^ 2 ∂gaussianReal m c = (∫ x, x ^ 2 ∂gaussianReal m c) - m ^ 2 := by
      have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m c) :=
        (memLp_id_gaussianReal 2).integrable_sq
      have h2 : Integrable (fun x : ℝ ↦ 2 * m * x) (gaussianReal m c) :=
        ((memLp_id_gaussianReal 2).integrable one_le_two).const_mul _
      have h3 : Integrable (fun _ : ℝ ↦ m ^ 2) (gaussianReal m c) := integrable_const _
      have hfun : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ x ^ 2 - 2 * m * x + m ^ 2 := by ext x; ring
      rw [hfun, integral_add (f := fun x ↦ x ^ 2 - 2 * m * x) (h1.sub h2) h3,
        integral_sub (f := fun x ↦ x ^ 2) h1 h2, integral_const_mul,
        integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    linarith

/-- A point-mass (deterministic) reward distribution `Measure.dirac m` belongs to
`IsSubgaussianArmDist c B` whenever `m ^ 2 ≤ B ^ 2`. -/
theorem of_dirac {c : ℝ≥0} {m B : ℝ} (hm : m ^ 2 ≤ B ^ 2) :
    IsSubgaussianArmDist c B (Measure.dirac m) where
  isProb := inferInstance
  subgaussian_centered := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · simp [integrable_dirac]
    · simp only [mgf, integral_dirac, sub_self, mul_zero, Real.exp_zero]
      exact Real.one_le_exp (by positivity)
  second_moment_le := by simpa using hm

end IsSubgaussianArmDist

namespace IsArmRewardDist

theorem memLp_two {B : ℝ} {P : Measure ℝ} (hP : IsArmRewardDist B P) :
    MemLp (id : ℝ → ℝ) 2 P := IsSubgaussianArmDist.memLp_two hP

theorem integrable_sq {B : ℝ} {P : Measure ℝ} (hP : IsArmRewardDist B P) :
    Integrable (fun x : ℝ ↦ x ^ 2) P := IsSubgaussianArmDist.integrable_sq hP

theorem integrable_id {B : ℝ} {P : Measure ℝ} (hP : IsArmRewardDist B P) :
    Integrable (id : ℝ → ℝ) P := IsSubgaussianArmDist.integrable_id hP

theorem armMean_sq_le {B : ℝ} {P : Measure ℝ} (hP : IsArmRewardDist B P) :
    armMean P ^ 2 ≤ B ^ 2 := IsSubgaussianArmDist.armMean_sq_le hP

theorem abs_armMean_le {B : ℝ} {P : Measure ℝ} (hP : IsArmRewardDist B P) (hB : 0 ≤ B) :
    |armMean P| ≤ B := IsSubgaussianArmDist.abs_armMean_le hP hB

theorem of_gaussianReal {m B : ℝ} (hm : m ^ 2 + 1 ≤ B ^ 2) :
    IsArmRewardDist B (gaussianReal m 1) :=
  IsSubgaussianArmDist.of_gaussianReal (c := 1) (by simpa using hm)

theorem of_dirac {m B : ℝ} (hm : m ^ 2 ≤ B ^ 2) :
    IsArmRewardDist B (Measure.dirac m) :=
  IsSubgaussianArmDist.of_dirac hm

end IsArmRewardDist

/-- A `K`-arm bandit instance whose arm distributions are `c`-sub-Gaussian with second moment at
most `B ^ 2`. -/
structure SubgaussianBanditInstance (K : ℕ) (c : ℝ≥0) (B : ℝ) where
  /-- Probability distribution of rewards for each arm `k : Fin K`. -/
  armDist : Fin K → Measure ℝ
  /-- Proof that every arm reward distribution satisfies `IsSubgaussianArmDist c B`. -/
  arm_valid : ∀ k : Fin K, IsSubgaussianArmDist c B (armDist k)

/-- A `K`-arm bandit instance $\nu = (\nu_0, \dots, \nu_{K-1}) \in \mathcal{E} = \mathcal{P}(B)^K$,
where each arm distribution satisfies `IsArmRewardDist B (ν k)`. -/
abbrev BanditInstance (K : ℕ) (B : ℝ) : Type := SubgaussianBanditInstance K 1 B

namespace SubgaussianBanditInstance

variable {K : ℕ} {c : ℝ≥0} {B : ℝ} (ν : SubgaussianBanditInstance K c B)

/-- The mean reward of arm `k` in bandit instance `ν`. -/
noncomputable def mean (k : Fin K) : ℝ := armMean (ν.armDist k)

/-- Definitional formula for `SubgaussianBanditInstance.mean`. -/
theorem mean_def (k : Fin K) : ν.mean k = armMean (ν.armDist k) := rfl

/-- The optimal mean reward $\max_{k \in \mathrm{Fin}\,K} \mu_k$ for `0 < K`. -/
noncomputable def optimalMean [NeZero K] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty ν.mean

/-- There exists an optimal arm `k*` achieving `ν.optimalMean`. -/
theorem exists_optimal_arm [NeZero K] : ∃ k : Fin K, ν.mean k = ν.optimalMean := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ν.mean
  exact ⟨k, hk.symm⟩

/-- The suboptimality gap $\Delta_k = \mu^* - \mu_k$ of arm `k`. -/
noncomputable def gap [NeZero K] (k : Fin K) : ℝ := ν.optimalMean - ν.mean k

/-- Definitional formula for `SubgaussianBanditInstance.gap`. -/
theorem gap_def [NeZero K] (k : Fin K) : ν.gap k = ν.optimalMean - ν.mean k := rfl

/-- Every arm's suboptimality gap is nonnegative. -/
theorem gap_nonneg [NeZero K] (k : Fin K) : 0 ≤ ν.gap k :=
  sub_nonneg.mpr (Finset.le_sup' ν.mean (Finset.mem_univ k))

/-- For `0 ≤ B`, every arm's suboptimality gap is at most `2 * B`. -/
theorem gap_le_two_mul [NeZero K] (hB : 0 ≤ B) (k : Fin K) : ν.gap k ≤ 2 * B := by
  obtain ⟨kstar, hkstar⟩ := ν.exists_optimal_arm
  have h1 : |ν.mean kstar| ≤ B := IsSubgaussianArmDist.abs_armMean_le (ν.arm_valid kstar) hB
  have h2 : |ν.mean k| ≤ B := IsSubgaussianArmDist.abs_armMean_le (ν.arm_valid k) hB
  rw [gap, ← hkstar]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

end SubgaussianBanditInstance

namespace BanditInstance

theorem gap_nonneg {K : ℕ} {B : ℝ} (ν : BanditInstance K B) [NeZero K] (k : Fin K) :
    0 ≤ ν.gap k := SubgaussianBanditInstance.gap_nonneg ν k

theorem gap_le_two_mul {K : ℕ} {B : ℝ} (ν : BanditInstance K B) [NeZero K]
    (hB : 0 ≤ B) (k : Fin K) : ν.gap k ≤ 2 * B :=
  SubgaussianBanditInstance.gap_le_two_mul ν hB k

/-- Canonical non-degenerate Gaussian bandit instance on `K` arms with means `0` and variance `1`,
inhabiting `BanditInstance K B` for any `1 ≤ B`. -/
noncomputable def standardGaussian (K : ℕ) {B : ℝ} (hB : 1 ≤ B) : BanditInstance K B where
  armDist _ := gaussianReal 0 1
  arm_valid _ := IsArmRewardDist.of_gaussianReal (by nlinarith)

end BanditInstance

end BanditModel

/-! ### AWGN distributed bandit game, schemes, power constraints, and regret -/

section DistributedBandit

/-- Signal-to-noise ratio $\mathrm{SNR} := P / \sigma^2$. -/
noncomputable def snr (P : ℝ) (vNoise : ℝ≥0) : ℝ := P / (vNoise : ℝ)

/-- Definitional formula for `snr`. -/
theorem snr_def (P : ℝ) (vNoise : ℝ≥0) : snr P vNoise = P / (vNoise : ℝ) := rfl

/-- `snr P vNoise` is strictly positive whenever `0 < P` and `0 < vNoise`. -/
theorem snr_pos {P : ℝ} {vNoise : ℝ≥0} (hP : 0 < P) (hv : 0 < vNoise) : 0 < snr P vNoise :=
  div_pos hP (NNReal.coe_pos.mpr hv)

/-- The partial game history $H_t = ((A_0, Y_0), \dots, (A_{t-1}, Y_{t-1}))$ available before
round `t` (0-indexed). -/
abbrev History (K : ℕ) (t : ℕ) : Type := Fin t → Fin K × ℝ

/-- The complete `T`-round game transcript $((A_0, Y_0), \dots, (A_{T-1}, Y_{T-1}))$. -/
abbrev Transcript (K T : ℕ) : Type := Fin T → Fin K × ℝ

/-- A (potentially randomized) `T`-round distributed bandit algorithm on `K` arms with side
information space `S` and internal randomness space `Ωalg`. At round `t : Fin T`, given internal
randomness `u : Ωalg` and history `h : History K t.val`, it selects an arm `arm t u h : Fin K`,
side information `sideInfo t u h : S`, and a decoder `decode t u h : ℝ → S → ℝ`. -/
structure BanditAlgorithm (Ωalg : Type*) (K : ℕ) (S : Type*) (T : ℕ) where
  /-- Arm selection policy `A_t(u, H_t)` at round `t`. -/
  arm : (t : Fin T) → Ωalg → History K t.val → Fin K
  /-- Side-information map `S_t(u, H_t)` broadcast to the client at round `t`. -/
  sideInfo : (t : Fin T) → Ωalg → History K t.val → S
  /-- Decoder `D_t(u, H_t, Y_t, S_t)` recovering a reward estimate at round `t`. -/
  decode : (t : Fin T) → Ωalg → History K t.val → ℝ → S → ℝ

/-- A `T`-round sequence of memoryless client encoding functions $C_t : \mathbb{R} \times S \to
\mathbb{R}$. -/
abbrev MemorylessEncoder (S : Type*) (T : ℕ) : Type _ := Fin T → ℝ → S → ℝ

/-- A complete communication-constrained bandit protocol combining a learner algorithm `π` (with
randomness distribution `μalg`) and a memoryless client encoder sequence `enc`. -/
structure ChannelScheme (Ωalg : Type*) [MeasurableSpace Ωalg] (K : ℕ) (S : Type*)
    [MeasurableSpace S] (T : ℕ) where
  /-- Probability distribution governing the learner's internal randomness. -/
  μalg : Measure Ωalg
  /-- Proof that `μalg` is a probability measure. -/
  isProb_alg : IsProbabilityMeasure μalg
  /-- Learner arm-selection, side-information, and decoding rules. -/
  alg : BanditAlgorithm Ωalg K S T
  /-- Memoryless client encoder sequence `(C_t)_{t < T}`. -/
  enc : MemorylessEncoder S T
  /-- Joint measurability of the arm-selection rule at each round. -/
  measurable_arm : ∀ t : Fin T, Measurable (fun p : Ωalg × History K t.val ↦ alg.arm t p.1 p.2)
  /-- Joint measurability of the side-information rule at each round. -/
  measurable_sideInfo :
    ∀ t : Fin T, Measurable (fun p : Ωalg × History K t.val ↦ alg.sideInfo t p.1 p.2)
  /-- Joint measurability of the decoder at each round. -/
  measurable_decode :
    ∀ t : Fin T, Measurable (fun p : (Ωalg × History K t.val) × (ℝ × S) ↦
      alg.decode t p.1.1 p.1.2 p.2.1 p.2.2)
  /-- Joint measurability of the memoryless encoder at each round. -/
  measurable_enc : ∀ t : Fin T, Measurable (fun p : ℝ × S ↦ enc t p.1 p.2)

/-- Sample space of a `T`-round distributed bandit game: learner randomness `Ωalg`, reward table
`Fin T × Fin K → ℝ`, and AWGN channel noise sequence `Fin T → ℝ`. -/
abbrev GameSampleSpace (Ωalg : Type*) (K T : ℕ) : Type _ :=
  Ωalg × (Fin T × Fin K → ℝ) × (Fin T → ℝ)

/-- Canonical product probability measure $\mathbb{P}_\nu$ for bandit instance `ν` and AWGN
noise variance `vNoise`: independent learner randomness `μalg`, reward array
`X_{t,k} ~ ν.armDist k`, and i.i.d. Gaussian channel noises `Z_t ~ gaussianReal 0 vNoise`. -/
noncomputable def protocolMeasure {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ} {c : ℝ≥0} {B : ℝ}
    (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    Measure (GameSampleSpace Ωalg K T) :=
  have : SFinite μalg := inferInstance
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  μalg.prod
    ((Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2).prod
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise))

theorem protocolMeasure_def {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ} {c : ℝ≥0} {B : ℝ}
    (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    protocolMeasure (T := T) μalg ν vNoise =
      have : SFinite μalg := inferInstance
      have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
      μalg.prod
        ((Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2).prod
          (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise)) := rfl

instance isProbabilityMeasure_protocolMeasure {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    IsProbabilityMeasure (protocolMeasure (T := T) μalg ν vNoise) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  unfold protocolMeasure
  infer_instance

/-- Recursive prefix simulation of a `T`-round distributed bandit protocol up to step `n ≤ T`,
returning the partial history `History K n`. -/
def simulatePrefix {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) : (n : ℕ) → n ≤ T → History K n
  | 0, _ => fun i ↦ Fin.elim0 i
  | m + 1, hm => fun i ↦
      let hprev := simulatePrefix alg enc ω m (Nat.le_of_succ_le hm)
      if hi : i.val < m then
        hprev ⟨i.val, hi⟩
      else
        let t : Fin T := ⟨m, hm⟩
        let a := alg.arm t ω.1 hprev
        let s := alg.sideInfo t ω.1 hprev
        let y := enc t (ω.2.1 (t, a)) s + ω.2.2 t
        (a, y)

theorem simulatePrefix_succ {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) (m : ℕ) (hm : m + 1 ≤ T) (i : Fin (m + 1)) :
    simulatePrefix alg enc ω (m + 1) hm i =
      let hprev := simulatePrefix alg enc ω m (Nat.le_of_succ_le hm)
      if hi : i.val < m then
        hprev ⟨i.val, hi⟩
      else
        let t : Fin T := ⟨m, hm⟩
        let a := alg.arm t ω.1 hprev
        let s := alg.sideInfo t ω.1 hprev
        let y := enc t (ω.2.1 (t, a)) s + ω.2.2 t
        (a, y) := rfl

/-- The full `T`-round game transcript `(A_0, Y_0), ..., (A_{T-1}, Y_{T-1})` induced on sample
`ω : GameSampleSpace Ωalg K T`. -/
def runTranscript {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) : Transcript K T :=
  simulatePrefix alg enc ω T le_rfl

theorem runTranscript_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) :
    runTranscript alg enc ω = simulatePrefix alg enc ω T le_rfl := rfl

/-- Arm `A_t(ω)` pulled at round `t : Fin T`. -/
def chosenArm {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) : Fin K :=
  alg.arm t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le)

theorem chosenArm_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
    chosenArm alg enc t ω = alg.arm t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le) := rfl

/-- Side information `S_t(ω)` sent by the learner at round `t : Fin T`. -/
def chosenSideInfo {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) : S :=
  alg.sideInfo t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le)

theorem chosenSideInfo_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
    chosenSideInfo alg enc t ω =
      alg.sideInfo t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le) := rfl

/-- Encoded channel input $C_t(X_{t, A_t}, S_t)$ transmitted by the client at round `t : Fin T`. -/
def encodedSymbol {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) : ℝ :=
  enc t (ω.2.1 (t, chosenArm alg enc t ω)) (chosenSideInfo alg enc t ω)

theorem encodedSymbol_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
    encodedSymbol alg enc t ω =
      enc t (ω.2.1 (t, chosenArm alg enc t ω)) (chosenSideInfo alg enc t ω) := rfl

/-- AWGN channel output $Y_t = C_t(X_{t, A_t}, S_t) + Z_t$ received by the learner at round `t`. -/
def channelOutput {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) : ℝ :=
  encodedSymbol alg enc t ω + ω.2.2 t

theorem channelOutput_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
    channelOutput alg enc t ω = encodedSymbol alg enc t ω + ω.2.2 t := rfl

/-- Decoded reward estimate $\tilde{X}_t = D_t(Y_t, S_t)$ formed by the learner at round `t`. -/
def decodedReward {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) : ℝ :=
  alg.decode t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le)
    (channelOutput alg enc t ω) (chosenSideInfo alg enc t ω)

theorem decodedReward_def {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (t : Fin T) (ω : GameSampleSpace Ωalg K T) :
    decodedReward alg enc t ω =
      alg.decode t ω.1 (simulatePrefix alg enc ω t.val t.isLt.le)
        (channelOutput alg enc t ω) (chosenSideInfo alg enc t ω) := rfl

private lemma measurable_tableEval {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ}
    {f : GameSampleSpace Ωalg K T → Fin T × Fin K} (hf : Measurable f) :
    Measurable (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (f ω)) := by
  classical
  have heq : (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (f ω)) =
      fun ω ↦ ∑ q : Fin T × Fin K, if f ω = q then ω.2.1 q else 0 := by
    ext ω
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun hf measurable_const)
    ((measurable_pi_apply q).comp (measurable_fst.comp measurable_snd)) measurable_const

/-- Measurability of `simulatePrefix` for any measurable `ChannelScheme`. -/
theorem measurable_simulatePrefix {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (n : ℕ) (hn : n ≤ T) :
    Measurable (fun ω : GameSampleSpace Ωalg K T ↦ simulatePrefix sch.alg sch.enc ω n hn) := by
  induction n with
  | zero =>
    refine Measurable.of_eval fun i ↦ Fin.elim0 i
  | succ m ih =>
    refine Measurable.of_eval fun i ↦ ?_
    simp only [simulatePrefix]
    split_ifs with hi
    · exact (measurable_pi_apply ⟨i.val, hi⟩).comp (ih (Nat.le_of_succ_le hn))
    · let t : Fin T := ⟨m, hn⟩
      have hprev_meas := ih (Nat.le_of_succ_le hn)
      have harm : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          sch.alg.arm t ω.1 (simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hn))) :=
        (sch.measurable_arm t).comp (measurable_fst.prodMk hprev_meas)
      have hside : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          sch.alg.sideInfo t ω.1 (simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hn))) :=
        (sch.measurable_sideInfo t).comp (measurable_fst.prodMk hprev_meas)
      have hx : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          ω.2.1 (t, sch.alg.arm t ω.1
            (simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hn)))) :=
        measurable_tableEval ((measurable_const (a := t)).prodMk harm)
      have henc : Measurable (fun ω : GameSampleSpace Ωalg K T ↦
          sch.enc t (ω.2.1 (t, sch.alg.arm t ω.1
            (simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hn))))
            (sch.alg.sideInfo t ω.1
              (simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hn)))) :=
        (sch.measurable_enc t).comp (hx.prodMk hside)
      have hz : Measurable (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.2 t) :=
        (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      exact harm.prodMk (henc.add hz)

/-- Measurability of `runTranscript` for any `ChannelScheme`. -/
theorem measurable_runTranscript {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) :
    Measurable (runTranscript sch.alg sch.enc) :=
  measurable_simulatePrefix sch T le_rfl

/-- Measurability of `chosenArm sch.alg sch.enc t`. -/
theorem measurable_chosenArm {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (t : Fin T) :
    Measurable (chosenArm sch.alg sch.enc t) :=
  (sch.measurable_arm t).comp
    (measurable_fst.prodMk (measurable_simulatePrefix sch t.val t.isLt.le))

/-- Measurability of `chosenSideInfo sch.alg sch.enc t`. -/
theorem measurable_chosenSideInfo {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (t : Fin T) :
    Measurable (chosenSideInfo sch.alg sch.enc t) :=
  (sch.measurable_sideInfo t).comp
    (measurable_fst.prodMk (measurable_simulatePrefix sch t.val t.isLt.le))

/-- Measurability of `encodedSymbol sch.alg sch.enc t`. -/
theorem measurable_encodedSymbol {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (t : Fin T) :
    Measurable (encodedSymbol sch.alg sch.enc t) := by
  have hx := measurable_tableEval ((measurable_const (a := t)).prodMk (measurable_chosenArm sch t))
  exact (sch.measurable_enc t).comp (hx.prodMk (measurable_chosenSideInfo sch t))

/-- Measurability of `channelOutput sch.alg sch.enc t`. -/
theorem measurable_channelOutput {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (t : Fin T) :
    Measurable (channelOutput sch.alg sch.enc t) :=
  (measurable_encodedSymbol sch t).add
    ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))

/-- Measurability of `decodedReward sch.alg sch.enc t`. -/
theorem measurable_decodedReward {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (t : Fin T) :
    Measurable (decodedReward sch.alg sch.enc t) :=
  (sch.measurable_decode t).comp
    ((measurable_fst.prodMk (measurable_simulatePrefix sch t.val t.isLt.le)).prodMk
      ((measurable_channelOutput sch t).prodMk (measurable_chosenSideInfo sch t)))

/-- The induced probability distribution $P^T$ of the `T`-round transcript `(A_0, Y_0), ...,
(A_{T-1}, Y_{T-1})` on `Transcript K T`. -/
noncomputable def transcriptLaw {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) : Measure (Transcript K T) :=
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  (protocolMeasure (T := T) sch.μalg ν vNoise).map (runTranscript sch.alg sch.enc)

/-- Definitional formula for `transcriptLaw`. -/
theorem transcriptLaw_def {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    transcriptLaw sch ν vNoise =
      have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
      (protocolMeasure (T := T) sch.μalg ν vNoise).map (runTranscript sch.alg sch.enc) := rfl

instance isProbabilityMeasure_transcriptLaw {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    IsProbabilityMeasure (transcriptLaw sch ν vNoise) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  refine ⟨?_⟩
  rw [transcriptLaw, Measure.map_apply (measurable_runTranscript sch) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Unconditional second-moment power constraint (`\eqref{eq:Power_Constraint}`):
at every round `t : Fin T` and for every bandit instance `ν : BanditInstance K B`,
$C_t(X_{t, A_t}, S_t)^2$ is integrable and $\mathbb{E}_\nu[C_t(X_{t, A_t}, S_t)^2] \le P$. -/
def SatisfiesPowerConstraint {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (B P : ℝ) (vNoise : ℝ≥0) (sch : ChannelScheme Ωalg K S T) : Prop :=
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  ∀ (ν : BanditInstance K B) (t : Fin T),
    Integrable (fun ω ↦ encodedSymbol sch.alg sch.enc t ω ^ 2)
      (protocolMeasure (T := T) sch.μalg ν vNoise) ∧
    ∫ ω, encodedSymbol sch.alg sch.enc t ω ^ 2
      ∂(protocolMeasure (T := T) sch.μalg ν vNoise) ≤ P

/-- Conditional (per-round given learner message `(k, s)`) second-moment power constraint:
at every round `t : Fin T`, for every arm `k : Fin K`, side information `s : S`, and bandit
instance `ν : BanditInstance K B`, $C_t(\cdot, s)^2$ is integrable and
$\mathbb{E}_{X \sim \nu_k}[C_t(X, s)^2] \le P$. -/
def SatisfiesCondPowerConstraint (K : ℕ) {S : Type*} {T : ℕ} (B P : ℝ)
    (enc : MemorylessEncoder S T) : Prop :=
  ∀ (ν : BanditInstance K B) (t : Fin T) (k : Fin K) (s : S),
    Integrable (fun x ↦ enc t x s ^ 2) (ν.armDist k) ∧
    ∫ x, enc t x s ^ 2 ∂(ν.armDist k) ≤ P

/-- Number of times arm `k : Fin K` has been pulled strictly before round `t : Fin T` in
transcript `tr : Transcript K T`. -/
def pullCount {K T : ℕ} (tr : Transcript K T) (t : Fin T) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun s : Fin T ↦ s < t ∧ (tr s).1 = k).card

theorem pullCount_def {K T : ℕ} (tr : Transcript K T) (t : Fin T) (k : Fin K) :
    pullCount tr t k = (Finset.univ.filter fun s : Fin T ↦ s < t ∧ (tr s).1 = k).card := rfl

/-- Total number of times arm `k : Fin K` is pulled across all `T` rounds in `tr`. -/
def totalPullCount {K T : ℕ} (tr : Transcript K T) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (tr t).1 = k).card

/-- Empirical mean of decoded rewards `xhat : Fin T → ℝ` for arm `k` strictly before round `t`
(returning `0` when `pullCount tr t k = 0`). -/
noncomputable def empMean {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (t : Fin T) (k : Fin K) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s < t ∧ (tr s).1 = k), xhat s) /
    (pullCount tr t k : ℝ)

theorem empMean_def {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (t : Fin T) (k : Fin K) :
    empMean tr xhat t k =
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s < t ∧ (tr s).1 = k), xhat s) /
        (pullCount tr t k : ℝ) := rfl

/-- Upper confidence bound index $\mathrm{UCB}_k(t; \eta)$ before round `t : Fin T` (`⊤ : EReal`
when `pullCount tr t k = 0`, and `empMean tr xhat t k + √(4 * η * ln T / pullCount tr t k)`
otherwise). -/
noncomputable def ucbIndex {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (η : ℝ) (t : Fin T) (k : Fin K) : EReal :=
  if pullCount tr t k = 0 then ⊤
  else ((empMean tr xhat t k +
    Real.sqrt (4 * η * Real.log T / (pullCount tr t k : ℝ)) : ℝ) : EReal)

theorem ucbIndex_def {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (η : ℝ) (t : Fin T) (k : Fin K) :
    ucbIndex tr xhat η t k =
      if pullCount tr t k = 0 then ⊤
      else ((empMean tr xhat t k +
        Real.sqrt (4 * η * Real.log T / (pullCount tr t k : ℝ)) : ℝ) : EReal) := rfl

/-- Expected cumulative regret $R_T(\nu, \pi, C_1^T) = T \mu_{i^*} - \mathbb{E}_\nu[\sum_{t=0}^{T-1}
X_{t, A_t}]$ of scheme `sch` on bandit instance `ν` (`0 < K`). -/
noncomputable def expectedRegret {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) : ℝ :=
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  (T : ℝ) * ν.optimalMean -
    ∫ ω, (∑ t : Fin T, ω.2.1 (t, chosenArm sch.alg sch.enc t ω))
      ∂(protocolMeasure (T := T) sch.μalg ν vNoise)

/-- Minimax regret $R^*_T(\mathrm{SNR})$ (`\eqref{e:minmax_regret}`) over all measurable
randomized bandit algorithms, measurable side-information spaces `S`, and memoryless encoders
satisfying the unconditional power constraint (`\eqref{eq:Power_Constraint}`) at power `P` and
noise variance `vNoise`. -/
noncomputable def minimaxRegret (K T : ℕ) [NeZero K] (B P : ℝ) (vNoise : ℝ≥0) : ℝ :=
  sInf {r : ℝ | ∃ (Ωalg : Type) (_ : MeasurableSpace Ωalg)
      (S : Type) (_ : MeasurableSpace S)
      (sch : ChannelScheme Ωalg K S T),
      SatisfiesPowerConstraint B P vNoise sch ∧
      r = sSup {expectedRegret sch ν vNoise | ν : BanditInstance K B}}

/-! ### Marginal laws, sequential independence, and regret decomposition -/

/-- Under `protocolMeasure`, the `(t, k)` reward entry `ω.2.1 (t, k)` has law `ν.armDist k`. -/
theorem hasLaw_reward_protocolMeasure {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) :
    HasLaw (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) (ν.armDist k)
      (protocolMeasure (T := T) μalg ν vNoise) := by
  have : ∀ j : Fin K, IsProbabilityMeasure (ν.armDist j) := fun j ↦ (ν.arm_valid j).isProb
  have mp1 : MeasurePreserving (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1)
      (protocolMeasure (T := T) μalg ν vNoise)
      (Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2) :=
    measurePreserving_fst.comp measurePreserving_snd
  have mp2 : MeasurePreserving (fun f : Fin T × Fin K → ℝ ↦ f (t, k))
      (Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2) (ν.armDist k) :=
    measurePreserving_eval (fun p : Fin T × Fin K ↦ ν.armDist p.2) (t, k)
  exact (mp2.comp mp1).hasLaw

/-- Under `protocolMeasure`, the round-`t` noise `ω.2.2 t` has law `gaussianReal 0 vNoise`. -/
theorem hasLaw_noise_protocolMeasure {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) :
    HasLaw (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.2 t) (gaussianReal 0 vNoise)
      (protocolMeasure (T := T) μalg ν vNoise) := by
  have : ∀ j : Fin K, IsProbabilityMeasure (ν.armDist j) := fun j ↦ (ν.arm_valid j).isProb
  have mp1 : MeasurePreserving (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.2)
      (protocolMeasure (T := T) μalg ν vNoise)
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise) :=
    measurePreserving_snd.comp measurePreserving_snd
  have mp2 : MeasurePreserving (fun f : Fin T → ℝ ↦ f t)
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise) (gaussianReal 0 vNoise) :=
    measurePreserving_eval (fun _ : Fin T ↦ gaussianReal 0 vNoise) t
  exact (mp2.comp mp1).hasLaw

/-- Projection of `GameSampleSpace` onto learner randomness and rewards/noises strictly before
round `n`. -/
abbrev PastState (Ωalg : Type*) (K T n : ℕ) : Type _ :=
  Ωalg × ({p : Fin T × Fin K // p.1.val < n} → ℝ) × ({s : Fin T // s.val < n} → ℝ)

/-- Restrict `ω : GameSampleSpace Ωalg K T` to `PastState Ωalg K T n`. -/
def pastState {Ωalg : Type*} {K T : ℕ} (n : ℕ) (ω : GameSampleSpace Ωalg K T) :
    PastState Ωalg K T n :=
  (ω.1, fun p ↦ ω.2.1 p.1, fun s ↦ ω.2.2 s.1)

theorem measurable_pastState {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ} (n : ℕ) :
    Measurable (pastState (Ωalg := Ωalg) (K := K) (T := T) n) := by
  refine measurable_fst.prodMk
    ((Measurable.of_eval fun p ↦ ?_).prodMk (Measurable.of_eval fun s ↦ ?_))
  · exact (measurable_pi_apply p.1).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd)

private lemma exists_prefix_factor {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} (sch : ChannelScheme Ωalg K S T) (n : ℕ) (hn : n ≤ T) :
    ∃ g : PastState Ωalg K T n → History K n,
      Measurable g ∧ ∀ ω, simulatePrefix sch.alg sch.enc ω n hn = g (pastState n ω) := by
  induction n with
  | zero =>
    refine ⟨fun _ i ↦ Fin.elim0 i, Measurable.of_eval fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
    ext i : 1
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨gprev, hgprev_meas, hgprev_eq⟩ := ih (Nat.le_of_succ_le hn)
    let proj : PastState Ωalg K T (m + 1) → PastState Ωalg K T m := fun st ↦
      (st.1, fun p ↦ st.2.1 ⟨p.1, Nat.lt_succ_of_lt p.2⟩,
        fun s ↦ st.2.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
    have hproj_meas : Measurable proj := by
      refine measurable_fst.prodMk
        ((Measurable.of_eval fun p ↦ ?_).prodMk (Measurable.of_eval fun s ↦ ?_))
      · exact (measurable_pi_apply
          (⟨p.1, Nat.lt_succ_of_lt p.2⟩ : {p : Fin T × Fin K // p.1.val < m + 1})).comp
          (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply
          (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : {s : Fin T // s.val < m + 1})).comp
          (measurable_snd.comp measurable_snd)
    let t : Fin T := ⟨m, hn⟩
    let g : PastState Ωalg K T (m + 1) → History K (m + 1) := fun st i ↦
      let hprev := gprev (proj st)
      if hi : i.val < m then hprev ⟨i.val, hi⟩
      else
        let a := sch.alg.arm t st.1 hprev
        let s := sch.alg.sideInfo t st.1 hprev
        let x := st.2.1 ⟨(t, a), Nat.lt_succ_self m⟩
        let z := st.2.2 ⟨t, Nat.lt_succ_self m⟩
        (a, sch.enc t x s + z)
    refine ⟨g, Measurable.of_eval fun i ↦ ?_, fun ω ↦ ?_⟩
    · dsimp [g]
      split_ifs with hi
      · exact (measurable_pi_apply ⟨i.val, hi⟩).comp (hgprev_meas.comp hproj_meas)
      · have hprev_m := hgprev_meas.comp hproj_meas
        have harm : Measurable (fun st : PastState Ωalg K T (m + 1) ↦
            sch.alg.arm t st.1 (gprev (proj st))) :=
          (sch.measurable_arm t).comp (measurable_fst.prodMk hprev_m)
        have hside : Measurable (fun st : PastState Ωalg K T (m + 1) ↦
            sch.alg.sideInfo t st.1 (gprev (proj st))) :=
          (sch.measurable_sideInfo t).comp (measurable_fst.prodMk hprev_m)
        have hx : Measurable (fun st : PastState Ωalg K T (m + 1) ↦
            st.2.1 ⟨(t, sch.alg.arm t st.1 (gprev (proj st))), Nat.lt_succ_self m⟩) := by
          classical
          have heq : (fun st : PastState Ωalg K T (m + 1) ↦
              st.2.1 ⟨(t, sch.alg.arm t st.1 (gprev (proj st))), Nat.lt_succ_self m⟩) =
              fun st ↦ ∑ k : Fin K, if sch.alg.arm t st.1 (gprev (proj st)) = k then
                st.2.1 ⟨(t, k), Nat.lt_succ_self m⟩ else 0 := by
            ext st
            simp
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
          exact Measurable.ite (measurableSet_eq_fun harm measurable_const)
            ((measurable_pi_apply
              (⟨(t, k), Nat.lt_succ_self m⟩ : {p : Fin T × Fin K // p.1.val < m + 1})).comp
              (measurable_fst.comp measurable_snd)) measurable_const
        have henc : Measurable (fun st : PastState Ωalg K T (m + 1) ↦
            sch.enc t (st.2.1 ⟨(t, sch.alg.arm t st.1 (gprev (proj st))), Nat.lt_succ_self m⟩)
              (sch.alg.sideInfo t st.1 (gprev (proj st)))) :=
          (sch.measurable_enc t).comp (hx.prodMk hside)
        have hz : Measurable (fun st : PastState Ωalg K T (m + 1) ↦
            st.2.2 ⟨t, Nat.lt_succ_self m⟩) :=
          (measurable_pi_apply
            (⟨t, Nat.lt_succ_self m⟩ : {s : Fin T // s.val < m + 1})).comp
            (measurable_snd.comp measurable_snd)
        exact harm.prodMk (henc.add hz)
    · ext i : 1
      simp only [simulatePrefix, g, proj, pastState, hgprev_eq]
      split_ifs <;> rfl

private lemma prod_measure_eq_of_rect {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    {ρ : Measure ((α₁ × α₂) × (β₁ × β₂))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hrect : ∀ (A : Set α₁) (B : Set α₂) (C : Set β₁) (D : Set β₂),
      MeasurableSet A → MeasurableSet B → MeasurableSet C → MeasurableSet D →
      ρ ((A ×ˢ B) ×ˢ (C ×ˢ D)) = (μ₁.prod μ₂) (A ×ˢ B) * (ν₁.prod ν₂) (C ×ˢ D)) :
    ρ = (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  have h1 : ∀ (A : Set α₁) (B : Set α₂) (V : Set (β₁ × β₂)),
      MeasurableSet A → MeasurableSet B → MeasurableSet V →
      ρ ((A ×ˢ B) ×ˢ V) = (μ₁.prod μ₂) (A ×ˢ B) * (ν₁.prod ν₂) V := by
    intro A B V hA hB hV
    let c : ENNReal := (μ₁.prod μ₂) (A ×ˢ B)
    have hc_lt : c < ⊤ := measure_lt_top (μ₁.prod μ₂) (A ×ˢ B)
    have : IsFiniteMeasure (c • ν₁) :=
      ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc_lt (measure_lt_top ν₁ Set.univ)⟩
    have hmap : (ρ.restrict ((A ×ˢ B) ×ˢ Set.univ)).map Prod.snd = (c • ν₁).prod ν₂ := by
      refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
      rw [Measure.map_apply measurable_snd (MeasurableSet.prod hC hD),
        Measure.restrict_apply (measurable_snd (MeasurableSet.prod hC hD)),
        smul_apply, smul_eq_mul, mul_assoc]
      dsimp only [c]
      have hprod : ν₁ C * ν₂ D = (ν₁.prod ν₂) (C ×ˢ D) := (Measure.prod_prod C D).symm
      rw [hprod]
      have heq : Prod.snd ⁻¹' (C ×ˢ D) ∩ ((A ×ˢ B) ×ˢ Set.univ) = (A ×ˢ B) ×ˢ (C ×ˢ D) := by
        ext ⟨x, y⟩; simp [and_comm]
      rw [heq]
      exact hrect A B C D hA hB hC hD
    have hap := congrArg (fun m ↦ m V) hmap
    rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV),
      Measure.prod_apply hV, lintegral_smul_measure, ← Measure.prod_apply hV] at hap
    have heqV : Prod.snd ⁻¹' V ∩ ((A ×ˢ B) ×ˢ Set.univ) = (A ×ˢ B) ×ˢ V := by
      ext ⟨x, y⟩; simp [and_comm]
    rwa [heqV] at hap
  refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
  let d : ENNReal := (ν₁.prod ν₂) V
  have hd_lt : d < ⊤ := measure_lt_top (ν₁.prod ν₂) V
  have : IsFiniteMeasure (d • μ₁) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hd_lt (measure_lt_top μ₁ Set.univ)⟩
  have hmap : (ρ.restrict (Set.univ ×ˢ V)).map Prod.fst = (d • μ₁).prod μ₂ := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply measurable_fst (MeasurableSet.prod hA hB),
      Measure.restrict_apply (measurable_fst (MeasurableSet.prod hA hB)),
      smul_apply, smul_eq_mul, mul_assoc, mul_comm]
    dsimp only [d]
    have hprod : μ₁ A * μ₂ B = (μ₁.prod μ₂) (A ×ˢ B) := (Measure.prod_prod A B).symm
    rw [hprod]
    have heq : Prod.fst ⁻¹' (A ×ˢ B) ∩ (Set.univ ×ˢ V) = (A ×ˢ B) ×ˢ V := by
      ext ⟨x, y⟩; simp
    rw [heq]
    exact h1 A B V hA hB hV
  have hap := congrArg (fun m ↦ m U) hmap
  rw [Measure.map_apply measurable_fst hU, Measure.restrict_apply (measurable_fst hU),
    Measure.prod_apply hU, lintegral_smul_measure, ← Measure.prod_apply hU, smul_eq_mul,
    mul_comm] at hap
  have heqU : Prod.fst ⁻¹' U ∩ (Set.univ ×ˢ V) = U ×ˢ V := by
    ext ⟨x, y⟩; simp
  rwa [heqU] at hap

private lemma indepFun_prod_of_indepFun {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f₁ : Ω₁ → α₁} {g₁ : Ω₁ → β₁} {f₂ : Ω₂ → α₂} {g₂ : Ω₂ → β₂}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : IndepFun f₁ g₁ μ₁) (h₂ : IndepFun f₂ g₂ μ₂) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ (f₁ p.1, f₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (g₁ p.1, g₂ p.2)) (μ₁.prod μ₂) := by
  let F : Ω₁ × Ω₂ → α₁ × α₂ := fun p ↦ (f₁ p.1, f₂ p.2)
  let G : Ω₁ × Ω₂ → β₁ × β₂ := fun p ↦ (g₁ p.1, g₂ p.2)
  have hF : Measurable F := (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  have hG : Measurable G := (hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)
  have : IsProbabilityMeasure ((μ₁.prod μ₂).map (fun p ↦ (F p, G p))) :=
    ⟨by rw [Measure.map_apply (hF.prodMk hG) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₁.map f₁) :=
    ⟨by rw [Measure.map_apply hf₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₂.map f₂) :=
    ⟨by rw [Measure.map_apply hf₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₁.map g₁) :=
    ⟨by rw [Measure.map_apply hg₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₂.map g₂) :=
    ⟨by rw [Measure.map_apply hg₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmapF : (μ₁.prod μ₂).map F = (μ₁.map f₁).prod (μ₂.map f₂) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hF (MeasurableSet.prod hA hB),
      Measure.map_apply hf₁ hA, Measure.map_apply hf₂ hB]
    have hpreF : F ⁻¹' (A ×ˢ B) = (f₁ ⁻¹' A) ×ˢ (f₂ ⁻¹' B) := by ext ⟨x, y⟩; simp [F]
    rw [hpreF, Measure.prod_prod]
  have hmapG : (μ₁.prod μ₂).map G = (μ₁.map g₁).prod (μ₂.map g₂) := by
    refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
    rw [Measure.map_apply hG (MeasurableSet.prod hC hD),
      Measure.map_apply hg₁ hC, Measure.map_apply hg₂ hD]
    have hpreG : G ⁻¹' (C ×ˢ D) = (g₁ ⁻¹' C) ×ˢ (g₂ ⁻¹' D) := by ext ⟨x, y⟩; simp [G]
    rw [hpreG, Measure.prod_prod]
  rw [indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable, hmapF, hmapG]
  refine prod_measure_eq_of_rect (μ₁ := μ₁.map f₁) (μ₂ := μ₂.map f₂)
    (ν₁ := μ₁.map g₁) (ν₂ := μ₂.map g₂) (ρ := (μ₁.prod μ₂).map (fun p ↦ (F p, G p)))
    fun A B C D hA hB hC hD ↦ ?_
  rw [Measure.map_apply (hF.prodMk hG)
      (MeasurableSet.prod (MeasurableSet.prod hA hB) (MeasurableSet.prod hC hD)),
    Measure.prod_prod, Measure.prod_prod, Measure.map_apply hf₁ hA, Measure.map_apply hf₂ hB,
    Measure.map_apply hg₁ hC, Measure.map_apply hg₂ hD]
  have hpre : (fun p : Ω₁ × Ω₂ ↦ (F p, G p)) ⁻¹'
      ((A ×ˢ B) ×ˢ (C ×ˢ D)) = (f₁ ⁻¹' A ∩ g₁ ⁻¹' C) ×ˢ (f₂ ⁻¹' B ∩ g₂ ⁻¹' D) := by
    ext ⟨x, y⟩; simp [F, G]; tauto
  rw [hpre, Measure.prod_prod]
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h₁ h₂
  rw [h₁ A C hA hC, h₂ B D hB hD]
  ring

/-- Under `protocolMeasure`, `pastState t.val` (and hence `simulatePrefix` up to `t`) is
independent of round-`t` rewards `(fun k ↦ ω.2.1 (t, k))` and round-`t` noise `ω.2.2 t`. -/
theorem indepFun_pastState_round {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) :
    IndepFun (pastState (Ωalg := Ωalg) (K := K) (T := T) t.val)
      (fun ω : GameSampleSpace Ωalg K T ↦ (fun k : Fin K ↦ ω.2.1 (t, k), ω.2.2 t))
      (protocolMeasure (T := T) μalg ν vNoise) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  let μX : Measure (Fin T × Fin K → ℝ) := Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2
  let μZ : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise
  have hiX : iIndepFun (fun (p : Fin T × Fin K) (f : Fin T × Fin K → ℝ) ↦ f p) μX :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  let SX : Finset (Fin T × Fin K) := Finset.univ.filter (fun p ↦ p.1.val < t.val)
  let TX : Finset (Fin T × Fin K) := Finset.univ.filter (fun p ↦ p.1 = t)
  have hdisjX : Disjoint SX TX := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [SX, TX, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hindX_fin := hiX.indepFun_finset SX TX hdisjX (fun p ↦ measurable_pi_apply p)
  have hindX : IndepFun (fun f : Fin T × Fin K → ℝ ↦ fun p : {p // p.1.val < t.val} ↦ f p.1)
      (fun f : Fin T × Fin K → ℝ ↦ fun k : Fin K ↦ f (t, k)) μX :=
    hindX_fin.comp
      (Measurable.of_eval fun p : {p : Fin T × Fin K // p.1.val < t.val} ↦
        measurable_pi_apply (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩ : SX))
      (Measurable.of_eval fun k : Fin K ↦
        measurable_pi_apply (⟨(t, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : TX))
  have hiZ : iIndepFun (fun (s : Fin T) (f : Fin T → ℝ) ↦ f s) μZ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  let SZ : Finset (Fin T) := Finset.univ.filter (fun s ↦ s.val < t.val)
  let TZ : Finset (Fin T) := {t}
  have hdisjZ : Disjoint SZ TZ := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [SZ, TZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h1 h2
    omega
  have hindZ_fin := hiZ.indepFun_finset SZ TZ hdisjZ (fun s ↦ measurable_pi_apply s)
  have hindZ : IndepFun (fun f : Fin T → ℝ ↦ fun s : {s // s.val < t.val} ↦ f s.1)
      (fun f : Fin T → ℝ ↦ f t) μZ :=
    hindZ_fin.comp
      (Measurable.of_eval fun s : {s : Fin T // s.val < t.val} ↦
        measurable_pi_apply (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩ : SZ))
      (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : TZ))
  have hindXZ := indepFun_prod_of_indepFun
    (Measurable.of_eval fun p : {p // p.1.val < t.val} ↦ measurable_pi_apply p.1)
    (Measurable.of_eval fun k : Fin K ↦ measurable_pi_apply (t, k))
    (Measurable.of_eval fun s : {s // s.val < t.val} ↦ measurable_pi_apply s.1)
    (measurable_pi_apply t) hindX hindZ
  have hindAlg : IndepFun (id : Ωalg → Ωalg) (fun _ : Ωalg ↦ ()) μalg := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS _
    by_cases h0 : () ∈ T <;> simp [h0]
  have hindAll := indepFun_prod_of_indepFun measurable_id measurable_const
    ((Measurable.of_eval fun p : {p // p.1.val < t.val} ↦ measurable_pi_apply p.1).comp
      measurable_fst |>.prodMk
      ((Measurable.of_eval fun s : {s // s.val < t.val} ↦ measurable_pi_apply s.1).comp
        measurable_snd))
    (((Measurable.of_eval fun k : Fin K ↦ measurable_pi_apply (t, k)).comp
      measurable_fst).prodMk ((measurable_pi_apply t).comp measurable_snd))
    hindAlg hindXZ
  exact hindAll.comp measurable_id measurable_snd

/-- Under `protocolMeasure`, the learner's pre-round state `(ω.1, simulatePrefix ... t)` is
independent of round-`t` rewards `(fun k ↦ ω.2.1 (t, k))` and round-`t` noise `ω.2.2 t`. -/
theorem indepFun_simulatePrefix_round {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) :
    IndepFun (fun ω : GameSampleSpace Ωalg K T ↦
        (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le))
      (fun ω : GameSampleSpace Ωalg K T ↦ (fun k : Fin K ↦ ω.2.1 (t, k), ω.2.2 t))
      (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_prefix_factor sch t.val t.isLt.le
  have hcomp : (fun ω : GameSampleSpace Ωalg K T ↦
      (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) =
      (fun st : PastState Ωalg K T t.val ↦ (st.1, g st)) ∘
        pastState (Ωalg := Ωalg) (K := K) (T := T) t.val := by
    funext ω
    simp [pastState, hg_eq]
  rw [hcomp]
  exact (@indepFun_pastState_round Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise t).comp
    (measurable_fst.prodMk hg_meas) measurable_id

/-- Under `protocolMeasure`, `(chosenArm t, chosenSideInfo t)` is independent of round-`t`
rewards `(fun k ↦ ω.2.1 (t, k))` and round-`t` noise `ω.2.2 t`. -/
theorem indepFun_chosenArm_sideInfo_round {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) (t : Fin T) :
    IndepFun (fun ω : GameSampleSpace Ωalg K T ↦
        (chosenArm sch.alg sch.enc t ω, chosenSideInfo sch.alg sch.enc t ω))
      (fun ω : GameSampleSpace Ωalg K T ↦ (fun k : Fin K ↦ ω.2.1 (t, k), ω.2.2 t))
      (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let φ : Ωalg × History K t.val → Fin K × S :=
    fun p ↦ (sch.alg.arm t p.1 p.2, sch.alg.sideInfo t p.1 p.2)
  have hφ : Measurable φ := (sch.measurable_arm t).prodMk (sch.measurable_sideInfo t)
  exact (@indepFun_simulatePrefix_round Ωalg S _ _ K T c B sch ν vNoise t).comp hφ measurable_id

/-- Any `ChannelScheme` whose encoder satisfies `SatisfiesCondPowerConstraint` also satisfies the
unconditional `SatisfiesPowerConstraint`. -/
theorem SatisfiesCondPowerConstraint.to_satisfiesPowerConstraint {Ωalg S : Type*}
    [MeasurableSpace Ωalg] [MeasurableSpace S] {K T : ℕ} {B P : ℝ}
    (vNoise : ℝ≥0) (sch : ChannelScheme Ωalg K S T)
    (hcond : SatisfiesCondPowerConstraint K B P sch.enc) :
    SatisfiesPowerConstraint B P vNoise sch := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  intro ν t
  let μ := protocolMeasure (T := T) sch.μalg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  let U : GameSampleSpace Ωalg K T → Fin K × S :=
    fun ω ↦ (chosenArm sch.alg sch.enc t ω, chosenSideInfo sch.alg sch.enc t ω)
  let V : GameSampleSpace Ωalg K T → Fin K → ℝ := fun ω k ↦ ω.2.1 (t, k)
  have hU : Measurable U := (measurable_chosenArm sch t).prodMk (measurable_chosenSideInfo sch t)
  have hV : Measurable V :=
    Measurable.of_eval fun k ↦
      (measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)
  have hind : IndepFun U V μ :=
    (indepFun_chosenArm_sideInfo_round sch ν vNoise t).comp measurable_id measurable_fst
  have : IsProbabilityMeasure (μ.map U) :=
    ⟨by rw [Measure.map_apply hU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map V) :=
    ⟨by rw [Measure.map_apply hV MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hEval : ∀ k : Fin K, (μ.map V).map (fun x : Fin K → ℝ ↦ x k) = ν.armDist k := by
    intro k
    rw [Measure.map_map (measurable_pi_apply k) hV]
    exact (hasLaw_reward_protocolMeasure sch.μalg ν vNoise t k).map_eq
  let g : (Fin K × S) × (Fin K → ℝ) → ℝ := fun p ↦ sch.enc t (p.2 p.1.1) p.1.2 ^ 2
  have hg_meas : Measurable g := by
    have heval : Measurable (fun p : (Fin K × S) × (Fin K → ℝ) ↦ p.2 p.1.1) := by
      classical
      have heq : (fun p : (Fin K × S) × (Fin K → ℝ) ↦ p.2 p.1.1) =
          fun p ↦ ∑ k : Fin K, if p.1.1 = k then p.2 k else 0 := by
        ext p; simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
        ((measurable_pi_apply k).comp measurable_snd) measurable_const
    exact ((sch.measurable_enc t).comp
      (heval.prodMk (measurable_snd.comp measurable_fst))).pow_const 2
  have h_inner_eq : ∀ p : Fin K × S,
      ∫ x : Fin K → ℝ, g (p, x) ∂(μ.map V) = ∫ y, sch.enc t y p.2 ^ 2 ∂(ν.armDist p.1) := by
    intro p
    let ψ : ℝ → ℝ := fun y ↦ sch.enc t y p.2 ^ 2
    have hψ : Measurable ψ :=
      ((sch.measurable_enc t).comp (measurable_id.prodMk measurable_const)).pow_const 2
    change ∫ x : Fin K → ℝ, ψ (x p.1) ∂(μ.map V) = ∫ y, ψ y ∂(ν.armDist p.1)
    rw [← integral_map (measurable_pi_apply p.1).aemeasurable hψ.aestronglyMeasurable, hEval p.1]
  have h_inner_int : ∀ p : Fin K × S, Integrable (fun x : Fin K → ℝ ↦ g (p, x)) (μ.map V) := by
    intro p
    let ψ : ℝ → ℝ := fun y ↦ sch.enc t y p.2 ^ 2
    have hψ : Measurable ψ :=
      ((sch.measurable_enc t).comp (measurable_id.prodMk measurable_const)).pow_const 2
    change Integrable (ψ ∘ fun x : Fin K → ℝ ↦ x p.1) (μ.map V)
    rw [← integrable_map_measure hψ.aestronglyMeasurable (measurable_pi_apply p.1).aemeasurable,
      hEval p.1]
    exact (hcond ν t p.1 p.2).1
  have hg_int : Integrable g ((μ.map U).prod (μ.map V)) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall h_inner_int, ?_⟩
    have haes : AEStronglyMeasurable
        (fun p : Fin K × S ↦ ∫ x, ‖g (p, x)‖ ∂(μ.map V)) (μ.map U) :=
      hg_meas.norm.aestronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound haes P (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnorm : ∀ x, ‖g (p, x)‖ = g (p, x) := fun x ↦ Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hnorm, h_inner_eq p]
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ sq_nonneg _)]
    exact (hcond ν t p.1 p.2).2
  have hmap_eq : μ.map (fun ω ↦ (U ω, V ω)) = (μ.map U).prod (μ.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hind
  refine ⟨?_, ?_⟩
  · have hg_map : Integrable g (μ.map (fun ω ↦ (U ω, V ω))) := hmap_eq ▸ hg_int
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      (hU.prodMk hV).aemeasurable).mp hg_map
  · have h1 : ∫ ω, encodedSymbol sch.alg sch.enc t ω ^ 2 ∂μ =
        ∫ q, g q ∂(μ.map (fun ω ↦ (U ω, V ω))) :=
      (integral_map (hU.prodMk hV).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [h1, hmap_eq, integral_prod g hg_int]
    calc
      ∫ p : Fin K × S, ∫ x : Fin K → ℝ, g (p, x) ∂(μ.map V) ∂(μ.map U)
          ≤ ∫ _ : Fin K × S, P ∂(μ.map U) := by
            refine integral_mono ?_ (integrable_const P) fun p ↦ ?_
            · have haes : AEStronglyMeasurable (fun p : Fin K × S ↦ ∫ x, g (p, x) ∂(μ.map V))
                  (μ.map U) :=
                hg_meas.aestronglyMeasurable.integral_prod_right'
              refine Integrable.of_bound haes P (Filter.Eventually.of_forall fun p ↦ ?_)
              rw [h_inner_eq p, Real.norm_of_nonneg (integral_nonneg fun y ↦ sq_nonneg _)]
              exact (hcond ν t p.1 p.2).2
            · rw [h_inner_eq p]
              exact (hcond ν t p.1 p.2).2
      _ = P := by simp

private lemma integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_eq μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expected regret decomposes as the sum over rounds and arms of arm-selection probabilities
times suboptimality gaps $\Delta_k = \mu_{i^*} - \mu_k$. -/
theorem expectedRegret_eq_sum_gap {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    expectedRegret sch ν vNoise =
      ∑ t : Fin T, ∑ k : Fin K,
        (@protocolMeasure Ωalg _ K T c B sch.μalg sch.isProb_alg ν vNoise).real
          {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  let μ := protocolMeasure (T := T) sch.μalg ν vNoise
  have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ν vNoise
  have hround_int : ∀ (t : Fin T) (k : Fin K),
      Integrable (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) μ := by
    intro t k
    have hm : Measurable (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) :=
      (measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)
    have hid : Integrable id (μ.map fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) := by
      rw [(hasLaw_reward_protocolMeasure sch.μalg ν vNoise t k).map_eq]
      exact (ν.arm_valid k).integrable_id
    exact (integrable_map_measure hid.aestronglyMeasurable hm.aemeasurable).mp hid
  have hround_val : ∀ (t : Fin T),
      ∫ ω, ω.2.1 (t, chosenArm sch.alg sch.enc t ω) ∂μ =
        ∑ k : Fin K, μ.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.mean k := by
    intro t
    have hsplit : (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, chosenArm sch.alg sch.enc t ω)) =
        fun ω ↦ ∑ k : Fin K,
          ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun ω' ↦ ω'.2.1 (t, k)) ω := by
      ext ω
      simp [Set.indicator, eq_comm]
    rw [hsplit, integral_finset_sum_eq]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : MeasurableSet {ω | chosenArm sch.alg sch.enc t ω = k} :=
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
      have hind : IndepFun (chosenArm sch.alg sch.enc t)
          (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) μ :=
        (indepFun_chosenArm_sideInfo_round sch ν vNoise t).comp
          measurable_fst (measurable_pi_apply k |>.comp measurable_fst)
      have hind_ind : IndepFun
          (({ω | chosenArm sch.alg sch.enc t ω = k}).indicator (fun _ ↦ (1 : ℝ)))
          (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, k)) μ :=
        hind.comp (measurable_const.indicator (measurableSet_singleton k)) measurable_id
      have hprod : ({ω | chosenArm sch.alg sch.enc t ω = k}).indicator (fun ω ↦ ω.2.1 (t, k)) =
          (({ω | chosenArm sch.alg sch.enc t ω = k}).indicator (fun _ ↦ (1 : ℝ))) *
            (fun ω ↦ ω.2.1 (t, k)) := by
        ext ω; simp [Set.indicator]
      rw [hprod, ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ind
        ((aestronglyMeasurable_const).indicator hset) (hround_int t k).aestronglyMeasurable,
        integral_indicator_const 1 hset, smul_eq_mul, mul_one,
        (hasLaw_reward_protocolMeasure sch.μalg ν vNoise t k).integral_eq]
      rfl
    · intro k _
      have hset : MeasurableSet {ω | chosenArm sch.alg sch.enc t ω = k} :=
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
      exact (hround_int t k).indicator hset
  rw [expectedRegret, integral_finset_sum_eq μ Finset.univ _ fun t _ ↦ ?_]
  · simp_rw [hround_val]
    have hpart : ∀ t : Fin T,
        ∑ k : Fin K, μ.real {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
      intro t
      have hdisj : Pairwise fun i j : Fin K ↦
          Disjoint {ω | chosenArm sch.alg sch.enc t ω = i}
            {ω | chosenArm sch.alg sch.enc t ω = j} := by
        intro i j hij
        rw [Set.disjoint_left]
        intro ω hi hj
        exact hij (hi.symm.trans hj)
      have hunion : (⋃ k : Fin K, {ω | chosenArm sch.alg sch.enc t ω = k}) = Set.univ := by
        ext ω; simp
      rw [← measureReal_iUnion_fintype hdisj (fun k ↦
        measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), hunion,
        Measure.real_def, measure_univ]
      simp
    have hT : (T : ℝ) * ν.optimalMean =
        ∑ t : Fin T, ∑ k : Fin K,
          μ.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.optimalMean := by
      simp_rw [← Finset.sum_mul, hpart]
      simp
    rw [hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [SubgaussianBanditInstance.gap, mul_sub]
    dsimp only [μ]
  · have hsplit : (fun ω : GameSampleSpace Ωalg K T ↦ ω.2.1 (t, chosenArm sch.alg sch.enc t ω)) =
        fun ω ↦ ∑ k : Fin K,
          ({ω' | chosenArm sch.alg sch.enc t ω' = k}).indicator (fun ω' ↦ ω'.2.1 (t, k)) ω := by
      ext ω
      simp [Set.indicator, eq_comm]
    rw [hsplit]
    exact integrable_finset_sum_eq μ Finset.univ _ fun k _ ↦
      (hround_int t k).indicator
        (measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const)

/-- Expected cumulative regret is always nonnegative. -/
theorem expectedRegret_nonneg {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} [NeZero K] {c : ℝ≥0} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : SubgaussianBanditInstance K c B) (vNoise : ℝ≥0) :
    0 ≤ expectedRegret sch ν vNoise := by
  rw [expectedRegret_eq_sum_gap]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg measureReal_nonneg (ν.gap_nonneg k)

/-- Any scheme `sch` (with `Ωalg S : Type`) satisfying `SatisfiesPowerConstraint B P vNoise sch`
whose expected regret is uniformly bounded by `M` across all `ν : BanditInstance K B` gives an
upper bound `minimaxRegret K T B P vNoise ≤ M` whenever `1 ≤ B`. -/
theorem minimaxRegret_le_of_powerConstraint {Ωalg S : Type} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} [NeZero K] {B P M : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (sch : ChannelScheme Ωalg K S T)
    (hpow : SatisfiesPowerConstraint B P vNoise sch)
    (hreg : ∀ ν : BanditInstance K B, expectedRegret sch ν vNoise ≤ M) :
    minimaxRegret K T B P vNoise ≤ M := by
  have hne : {expectedRegret sch ν vNoise | ν : BanditInstance K B}.Nonempty :=
    ⟨expectedRegret sch (BanditInstance.standardGaussian K hB) vNoise,
      BanditInstance.standardGaussian K hB, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (S' : Type) (_ : MeasurableSpace S')
      (sch' : ChannelScheme Ω K S' T),
      SatisfiesPowerConstraint B P vNoise sch' ∧
      r = sSup {expectedRegret sch' ν vNoise | ν : BanditInstance K B}} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Ω, _, S', _, sch', _, rfl⟩
    have hbdd_above : BddAbove {expectedRegret sch' ν vNoise | ν : BanditInstance K B} := by
      refine ⟨(T : ℝ) * (2 * B), ?_⟩
      rintro _ ⟨ν, rfl⟩
      rw [expectedRegret_eq_sum_gap]
      calc ∑ t : Fin T, ∑ k : Fin K,
            (@protocolMeasure Ω _ K T 1 B sch'.μalg sch'.isProb_alg ν vNoise).real
              {ω | chosenArm sch'.alg sch'.enc t ω = k} * ν.gap k
          ≤ ∑ t : Fin T, ∑ k : Fin K,
              (@protocolMeasure Ω _ K T 1 B sch'.μalg sch'.isProb_alg ν vNoise).real
                {ω | chosenArm sch'.alg sch'.enc t ω = k} * (2 * B) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (ν.gap_le_two_mul (by linarith) k) measureReal_nonneg
        _ ≤ (T : ℝ) * (2 * B) := by
            have : IsProbabilityMeasure sch'.μalg := sch'.isProb_alg
            have hpart : ∀ t : Fin T,
                ∑ k : Fin K,
                  (protocolMeasure (T := T) sch'.μalg ν vNoise).real
                    {ω | chosenArm sch'.alg sch'.enc t ω = k} = 1 := fun t ↦ by
              have hdisj : Pairwise fun i j : Fin K ↦
                  Disjoint {ω | chosenArm sch'.alg sch'.enc t ω = i}
                    {ω | chosenArm sch'.alg sch'.enc t ω = j} := fun i j hij ↦
                Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
              rw [← measureReal_iUnion_fintype hdisj (fun k ↦
                measurableSet_eq_fun (measurable_chosenArm sch' t) measurable_const),
                show (⋃ k : Fin K, {ω | chosenArm sch'.alg sch'.enc t ω = k}) = Set.univ by
                  ext ω; simp,
                Measure.real_def, measure_univ]
              simp
            simp_rw [← Finset.sum_mul, hpart]
            simp
    exact (expectedRegret_nonneg sch' (BanditInstance.standardGaussian K hB) vNoise).trans
      (le_csSup hbdd_above ⟨BanditInstance.standardGaussian K hB, rfl⟩)
  calc minimaxRegret K T B P vNoise
      ≤ sSup {expectedRegret sch ν vNoise | ν : BanditInstance K B} :=
        csInf_le hbdd ⟨Ωalg, inferInstance, S, inferInstance, sch, hpow, rfl⟩
    _ ≤ M := csSup_le hne fun _ ⟨ν, hν⟩ ↦ hν ▸ hreg ν

end DistributedBandit

end Papers.arxiv_2304_12680
