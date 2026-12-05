module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.MarkovConvergence
public import Papers.arxiv_2306_16553.PeriodicFluctuations

import Mathlib.Probability.Independence.Integration

/-!
# Two-State Markov Influencer Variance and Echo-Chamber Asymptotics

This module formalizes Example 4.2 (`\label{ex1}`, revisiting Example 2.1 `\label{ex:eco-chambers}`)
of `arXiv:2306.16553v1` under standard Lean axioms: two-state Markov influencer transitions,
stationary distribution, irreducibility, $k$-step probabilities, stationary and geometric-time
covariances, limiting variance comparative statics, and echo-chamber asymptotics.

## Main declarations

* `Papers.«arxiv-2306.16553».twoStateInfluencerMatrix`,
  `Papers.«arxiv-2306.16553».twoStateStationaryMeasure`,
  `Papers.«arxiv-2306.16553».invariant_twoStateStationaryMeasure`,
  `Papers.«arxiv-2306.16553».isIrreducible_twoStateInfluencerKernel`: two-state Markov kernel
  with $q_{1,0} = \alpha$, $q_{0,1} = \beta$, stationary law $\pi$, and irreducibility.
* `Papers.«arxiv-2306.16553».twoStateInfluencerKernel_pow_one_one`,
  `Papers.«arxiv-2306.16553».twoStateInfluencerKernel_pow_zero_one`: exact $k$-step transition
  probabilities $q^{(k)}_{1,1}$ and $q^{(k)}_{0,1}$.
* `Papers.«arxiv-2306.16553».twoState_integral_mul_step`,
  `Papers.«arxiv-2306.16553».twoState_integral_mul_geomTime`,
  `Papers.«arxiv-2306.16553».twoState_covariance_geomTime`,
  `Papers.«arxiv-2306.16553».twoState_variance_mkvLimitOpinion`,
  `Papers.«arxiv-2306.16553».twoState_variance_mkvLimitOpinion_one_sub`: stationary moments,
  geometric-time covariance, and closed-form limiting variance formulas.
* `Papers.«arxiv-2306.16553».twoState_variance_lt_mkvLimitOpinion`,
  `Papers.«arxiv-2306.16553».strictMonoOn_twoStateLimitVariance_fixedWeight`,
  `Papers.«arxiv-2306.16553».strictAntiOn_twoStateLimitVariance_normalized`,
  `Papers.«arxiv-2306.16553».twoState_variance_monotonicity_erratum`: variance amplification,
  comparative statics for fixed $c^0$ versus $c^0 = 1 - c$, and canonical counterexample.
* `Papers.«arxiv-2306.16553».meanInfluence_echoChamber_zero`,
  `Papers.«arxiv-2306.16553».meanInfluence_echoChamber_one`,
  `Papers.«arxiv-2306.16553».echoChamber_classOne_limit_moments`,
  `Papers.«arxiv-2306.16553».echoChamber_classOne_variance_erratum`,
  `Papers.«arxiv-2306.16553».echoChamber_mkvPublicOpinion_one_ae_tendsto_zero`: echo-chamber
  influence formulas, class-1 limit moments (with counterexample), and class-2 extinction.

## Source correspondence

* Subsection 4.1, Example 4.2 (`\label{ex1}`, lines 1069--1109), revisiting Example 2.1
  (`\label{ex:eco-chambers}`, lines 499--517).

## Formalization notes

In Example 4.2 of `arXiv:2306.16553v1`:
1. Line 1102 states that for $\alpha + \beta < 1$, $\mathrm{Var}(P_\infty)$ increases in $c$.
   This holds for fixed $c^0 \neq 0$ (`strictMonoOn_twoStateLimitVariance_fixedWeight`), whereas
   under line 1070's normalization $c^0 = 1 - c$, $\mathrm{Var}(P^0_\infty) = (1 - c)^2 \pi(0)
   \pi(1)$ depends on $c$ and $\mathrm{Var}(P_\infty)$ strictly decreases on $[0, 1)$
   (`strictAntiOn_twoStateLimitVariance_normalized`; $1/4$ at $c = 0$ vs. $5/36$ at $c = 1/2$ for
   $\alpha = \beta = 1/4$, `twoState_variance_monotonicity_erratum`).
2. Line 1106 states that in Example 2.1, class 1 has limiting mean $1 - \epsilon$ and variance
   $3\epsilon(1 - \epsilon)/4$. For general class-1 mass $\mu_1 = p_1 \in [0, 1]$, the limit has
   mean $\frac{p_1}{2 - p_1}(1 - \epsilon)$ and variance $\frac{p_1^2}{4 - p_1^2}\epsilon(1 -
   \epsilon)$; even at $p_1 = 1$ ($1 - c_{1,1}^2 = 3/4$ in the denominator), the variance is
   $\epsilon(1 - \epsilon)/3$ ($1/16 \neq 9/64$ at $\epsilon = 1/4$; see
   `echoChamber_classOne_variance_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ProbabilityTheory

private lemma fin1_fin2_cases (x : Fin 1 → Fin 2) : x = (fun _ ↦ 0) ∨ x = (fun _ ↦ 1) := by
  rcases (by generalize hz : x 0 = z; fin_cases z <;> simp : x 0 = 0 ∨ x 0 = 1) with h0 | h1
  · left; ext i; rw [Subsingleton.elim i 0, h0]
  · right; ext i; rw [Subsingleton.elim i 0, h1]

private lemma sum_fin1_fin2 {R : Type*} [AddCommMonoid R] (f : (Fin 1 → Fin 2) → R) :
    (∑ x : Fin 1 → Fin 2, f x) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun b _ ↦ b, invFun := fun x ↦ x 0, left_inv := fun _ ↦ rfl,
      right_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma singleton_zero_ne_one :
    (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
  fun h ↦ Fin.zero_ne_one (congrFun h 0)

/-! ### Two-state Markov influencer kernel, stationary law, and $k$-step transitions -/

section TwoStateKernel

/-- Row-stochastic transition matrix on `Fin 1 → Fin 2` for a single major influencer switching
from `1` to `0` with probability `α` ($q_{1,0} = \alpha$) and from `0` to `1` with probability
`β` ($q_{0,1} = \beta$). -/
def twoStateInfluencerMatrix (α β : unitInterval) : Matrix.rowStochastic ℝ≥0 (Fin 1 → Fin 2) :=
  ⟨Matrix.of fun x y ↦
      if x 0 = 0 then
        if y 0 = 0 then unitInterval.toNNReal (unitInterval.symm β) else unitInterval.toNNReal β
      else
        if y 0 = 0 then unitInterval.toNNReal α else unitInterval.toNNReal (unitInterval.symm α),
    by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ by positivity, fun x ↦ ?_⟩
      rw [sum_fin1_fin2]; rcases fin1_fin2_cases x with rfl | rfl <;>
        (simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]; ext; simp)⟩

lemma twoStateInfluencerMatrix_def (α β : unitInterval) :
    (twoStateInfluencerMatrix α β).val = Matrix.of fun x y ↦
      if x 0 = 0 then
        if y 0 = 0 then unitInterval.toNNReal (unitInterval.symm β) else unitInterval.toNNReal β
      else
        if y 0 = 0 then unitInterval.toNNReal α
        else unitInterval.toNNReal (unitInterval.symm α) := by rfl

@[simp, grind =] lemma twoStateInfluencerMatrix_zero_zero (α β : unitInterval) :
    ((twoStateInfluencerMatrix α β).val (fun _ ↦ 0) (fun _ ↦ 0) : ℝ) = 1 - (β : ℝ) := by
  simp [twoStateInfluencerMatrix_def, unitInterval.coe_symm_eq]

@[simp, grind =] lemma twoStateInfluencerMatrix_zero_one (α β : unitInterval) :
    ((twoStateInfluencerMatrix α β).val (fun _ ↦ 0) (fun _ ↦ 1) : ℝ) = (β : ℝ) := by
  simp [twoStateInfluencerMatrix_def]

@[simp, grind =] lemma twoStateInfluencerMatrix_one_zero (α β : unitInterval) :
    ((twoStateInfluencerMatrix α β).val (fun _ ↦ 1) (fun _ ↦ 0) : ℝ) = (α : ℝ) := by
  simp [twoStateInfluencerMatrix_def]

@[simp, grind =] lemma twoStateInfluencerMatrix_one_one (α β : unitInterval) :
    ((twoStateInfluencerMatrix α β).val (fun _ ↦ 1) (fun _ ↦ 1) : ℝ) = 1 - (α : ℝ) := by
  simp [twoStateInfluencerMatrix_def, unitInterval.coe_symm_eq]

/-- Stationary probability distribution on `Fin 1 → Fin 2` for `twoStateInfluencerMatrix α β`,
assigning mass $\beta / (\alpha + \beta)$ to `1` and $\alpha / (\alpha + \beta)$ to `0` whenever
$\alpha + \beta > 0$ (and `Measure.dirac 0` when $\alpha = \beta = 0$). -/
def twoStateStationaryMeasure (α β : unitInterval) : Measure (Fin 1 → Fin 2) :=
  if h : 0 < (α : ℝ) + (β : ℝ) then
    bernoulliMeasure (fun _ ↦ 1) (fun _ ↦ 0) ⟨(β : ℝ) / ((α : ℝ) + (β : ℝ)),
      div_nonneg β.2.1 h.le, (div_le_one h).mpr (by linarith [α.2.1])⟩
  else Measure.dirac (fun _ ↦ 0)

lemma twoStateStationaryMeasure_def (α β : unitInterval) :
    twoStateStationaryMeasure α β =
      if h : 0 < (α : ℝ) + (β : ℝ) then
        bernoulliMeasure (fun _ ↦ 1) (fun _ ↦ 0) ⟨(β : ℝ) / ((α : ℝ) + (β : ℝ)),
          div_nonneg β.2.1 h.le, (div_le_one h).mpr (by linarith [α.2.1])⟩
      else Measure.dirac (fun _ ↦ 0) := by rfl

instance isProbabilityMeasure_twoStateStationaryMeasure (α β : unitInterval) :
    IsProbabilityMeasure (twoStateStationaryMeasure α β) := by
  rw [twoStateStationaryMeasure_def]
  split_ifs <;> [infer_instance; exact Measure.dirac.isProbabilityMeasure]

/-- Stationary probability $\pi(0) = \alpha / (\alpha + \beta)$ when $\alpha + \beta > 0$. -/
theorem twoStateStationaryMeasure_real_zero {α β : unitInterval} (hαβ : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStationaryMeasure α β).real {fun _ ↦ 0} = (α : ℝ) / ((α : ℝ) + (β : ℝ)) := by
  classical
  rw [twoStateStationaryMeasure_def]; split_ifs
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, singleton_zero_ne_one.symm, ↓reduceIte,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  field_simp [hne]; ring

/-- Stationary probability $\pi(1) = \beta / (\alpha + \beta)$ when $\alpha + \beta > 0$. -/
theorem twoStateStationaryMeasure_real_one {α β : unitInterval} (hαβ : 0 < (α : ℝ) + (β : ℝ)) :
    (twoStateStationaryMeasure α β).real {fun _ ↦ 1} = (β : ℝ) / ((α : ℝ) + (β : ℝ)) := by
  classical
  rw [twoStateStationaryMeasure_def]; split_ifs
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]; simp [singleton_zero_ne_one]

/-- Invariance of `twoStateStationaryMeasure α β` under the Markov kernel of
`twoStateInfluencerMatrix α β`. -/
theorem invariant_twoStateStationaryMeasure (α β : unitInterval) :
    (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)).Invariant
      (twoStateStationaryMeasure α β) := by
  rw [Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  refine funext fun y ↦ NNReal.eq ?_
  have hreal (x : Fin 1 → Fin 2) : (((twoStateStationaryMeasure α β) {x}).toNNReal : ℝ) =
      (twoStateStationaryMeasure α β).real {x} := by
    rw [ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
  have hv : ((fun x ↦ ((twoStateStationaryMeasure α β) {x}).toNNReal) ᵥ*
      (twoStateInfluencerMatrix α β).val) y =
      ((twoStateStationaryMeasure α β) {fun _ ↦ 0}).toNNReal *
        (twoStateInfluencerMatrix α β).val (fun _ ↦ 0) y +
      ((twoStateStationaryMeasure α β) {fun _ ↦ 1}).toNNReal *
        (twoStateInfluencerMatrix α β).val (fun _ ↦ 1) y := by
    rw [Matrix.vecMul, dotProduct, sum_fin1_fin2]
  rw [hv, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hreal, hreal, hreal]
  by_cases hαβ : 0 < (α : ℝ) + (β : ℝ)
  · rw [twoStateStationaryMeasure_real_zero hαβ, twoStateStationaryMeasure_real_one hαβ]
    have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
    rcases fin1_fin2_cases y with rfl | rfl
    · rw [twoStateInfluencerMatrix_zero_zero, twoStateInfluencerMatrix_one_zero,
        twoStateStationaryMeasure_real_zero hαβ]; field_simp [hne]; ring
    · rw [twoStateInfluencerMatrix_zero_one, twoStateInfluencerMatrix_one_one,
        twoStateStationaryMeasure_real_one hαβ]; field_simp [hne]; ring
  · have hα0 : (α : ℝ) = 0 := by linarith [α.2.1, β.2.1]
    have hβ0 : (β : ℝ) = 0 := by linarith [α.2.1, β.2.1]
    have h0 : (twoStateStationaryMeasure α β).real {fun _ ↦ 0} = 1 := by
      rw [twoStateStationaryMeasure_def]; split_ifs; simp
    have h1 : (twoStateStationaryMeasure α β).real {fun _ ↦ 1} = 0 := by
      rw [twoStateStationaryMeasure_def]; split_ifs; simp [singleton_zero_ne_one.symm]
    rcases fin1_fin2_cases y with rfl | rfl
    · rw [twoStateInfluencerMatrix_zero_zero, twoStateInfluencerMatrix_one_zero, h0, h1, hα0, hβ0]
      ring
    · rw [twoStateInfluencerMatrix_zero_one, twoStateInfluencerMatrix_one_one, h0, h1, hα0, hβ0]
      ring

/-- Count-irreducibility of `twoStateInfluencerMatrix α β` whenever both switching rates `α` and
`β` are strictly positive. -/
theorem isIrreducible_twoStateInfluencerKernel {α β : unitInterval}
    (hα : 0 < (α : ℝ)) (hβ : 0 < (β : ℝ)) :
    Kernel.IsIrreducible Measure.count
      (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  rcases fin1_fin2_cases x with rfl | rfl <;> rcases fin1_fin2_cases y with rfl | rfl
  · exact Kernel.Reaches.refl _
  · refine Kernel.reaches_of_pos ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
      twoStateInfluencerMatrix_zero_one]; exact hβ
  · refine Kernel.reaches_of_pos ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
      twoStateInfluencerMatrix_one_zero]; exact hα
  · exact Kernel.Reaches.refl _

private lemma twoStateMatrix_coe_pow (α β : unitInterval) (k : ℕ) :
    (twoStateInfluencerMatrix α β ^ k).val = (twoStateInfluencerMatrix α β).val ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]

private lemma twoStateMatrix_pow_sum_eq_one (α β : unitInterval) (k : ℕ) (x : Fin 1 → Fin 2) :
    (((twoStateInfluencerMatrix α β).val ^ k) x (fun _ ↦ 0) : ℝ) +
      (((twoStateInfluencerMatrix α β).val ^ k) x (fun _ ↦ 1) : ℝ) = 1 := by
  have hmem : (twoStateInfluencerMatrix α β).val ^ k ∈
      Matrix.rowStochastic ℝ≥0 (Fin 1 → Fin 2) := by
    rw [← twoStateMatrix_coe_pow]; exact (twoStateInfluencerMatrix α β ^ k).2
  have hrow := Matrix.sum_row_of_mem_rowStochastic hmem x
  rw [sum_fin1_fin2] at hrow; exact_mod_cast hrow

private lemma twoStateMatrix_pow_succ_one (α β : unitInterval) (k : ℕ) (x : Fin 1 → Fin 2) :
    (((twoStateInfluencerMatrix α β).val ^ (k + 1)) x (fun _ ↦ 1) : ℝ) =
      (β : ℝ) + (1 - (α : ℝ) - (β : ℝ)) *
        (((twoStateInfluencerMatrix α β).val ^ k) x (fun _ ↦ 1) : ℝ) := by
  rw [pow_succ, Matrix.mul_apply, sum_fin1_fin2]; push_cast
  rw [twoStateInfluencerMatrix_zero_one, twoStateInfluencerMatrix_one_one]
  linear_combination (β : ℝ) * twoStateMatrix_pow_sum_eq_one α β k x

/-- Exact $k$-step transition probability from state `1` to state `1`:
$q^{(k)}_{1,1} = \frac{\beta}{\alpha + \beta} + \frac{\alpha}{\alpha + \beta}
(1 - \alpha - \beta)^k$. -/
theorem twoStateInfluencerKernel_pow_one_one {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) (k : ℕ) :
    (((Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)) ^ k)
      (fun _ ↦ 1) {fun _ ↦ 1}).toReal =
      (β : ℝ) / ((α : ℝ) + (β : ℝ)) +
        ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (α : ℝ) - (β : ℝ)) ^ k := by
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    twoStateMatrix_coe_pow, ENNReal.coe_toReal]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.one_apply_eq, NNReal.coe_one, mul_one]; field_simp [hne]; ring
  | succ k ih => rw [twoStateMatrix_pow_succ_one, ih, pow_succ]; field_simp [hne]; ring

/-- Exact $k$-step transition probability from state `0` to state `1`:
$q^{(k)}_{0,1} = \frac{\beta}{\alpha + \beta} (1 - (1 - \alpha - \beta)^k)$. -/
theorem twoStateInfluencerKernel_pow_zero_one {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) (k : ℕ) :
    (((Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)) ^ k)
      (fun _ ↦ 0) {fun _ ↦ 1}).toReal =
      ((β : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (1 - (α : ℝ) - (β : ℝ)) ^ k) := by
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    twoStateMatrix_coe_pow, ENNReal.coe_toReal]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  induction k with
  | zero => simp [singleton_zero_ne_one]
  | succ k ih => rw [twoStateMatrix_pow_succ_one, ih, pow_succ]; field_simp [hne]; ring

end TwoStateKernel

/-! ### Stationary covariance, geometric-time moment, limiting variance, and comparative statics -/

section StationaryVarianceAndComparativeStatics

private lemma markovChainLaw_both_one_eq {κ : Kernel (Fin 1 → Fin 2) (Fin 1 → Fin 2)}
    [IsMarkovKernel κ] (π : Measure (Fin 1 → Fin 2)) (k : ℕ) :
    (markovChainLaw π κ).real {w | w 0 = (fun _ ↦ 1) ∧ w k = (fun _ ↦ 1)} =
      π.real {fun _ ↦ 1} * ((κ ^ k) (fun _ ↦ 1) {fun _ ↦ 1}).toReal := by
  let s0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let s1 : Fin 1 → Fin 2 := fun _ ↦ 1
  let A : Set (ℕ → Fin 1 → Fin 2) := {w | w 0 = s1 ∧ w k = s1}
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
  have heq : markovChainLaw π κ A = π {s1} * (κ ^ k) s1 {s1} := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hAm κ.markovChainKernel.aemeasurable,
      lintegral_fintype, sum_fin1_fin2]
    have h0 : κ.markovChainKernel s0 A = 0 := by
      rw [Kernel.markovChainKernel_apply]
      refine measure_mono_null (s := A) (t := {w | w 0 ≠ s0})
        (fun w hw h0' ↦ singleton_zero_ne_one (h0'.symm.trans hw.1))
        (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ s0))
    have h1 : κ.markovChainKernel s1 A = (κ ^ k) s1 {s1} := by
      rw [Kernel.markovChainKernel_apply]
      have hcongr : A =ᵐ[markovChainLaw (Measure.dirac s1) κ] {w | w k = s1} := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ s1] with w hw; simp [A, hw]
      rw [measure_congr hcongr, Measure.markovChainLaw_setOf_apply_eq_comp,
        Measure.dirac_bind (κ ^ k).measurable s1]
    change κ.markovChainKernel s0 A * π {s0} + κ.markovChainKernel s1 A * π {s1} = _
    rw [h0, h1, zero_mul, zero_add, mul_comm]
  rw [measureReal_def, heq, ENNReal.toReal_mul, measureReal_def]

private lemma integral_opinionVal_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t)) (t : ℕ) :
    ∫ ω, opinionVal (X0 t ω 0) ∂P = (β : ℝ) / ((α : ℝ) + (β : ℝ)) := by
  have hlaw_t := hasLaw_eval_of_invariant (invariant_twoStateStationaryMeasure α β) hX0 t
  have hind : (fun ω ↦ opinionVal (X0 t ω 0)) =
      {ω | X0 t ω = fun _ ↦ 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases fin1_fin2_cases (X0 t ω) with h0 | h1
    · simp [Set.indicator, h0, singleton_zero_ne_one]
    · simp [Set.indicator, h1]
  rw [hind, integral_indicator_const _ (measurableSet_eq_fun (hX0_m t) measurable_const),
    smul_eq_mul, mul_one]
  have hprob : P.real {ω | X0 t ω = fun _ ↦ 1} =
      (twoStateStationaryMeasure α β).real {fun _ ↦ 1} :=
    hlaw_t.measureReal_eq (measurableSet_singleton _)
  rw [hprob, twoStateStationaryMeasure_real_one hαβ]

/-- Stationary product moment $\mathbb{E}[P^0(0) P^0(k)] = (c^0)^2 \pi(1) q^{(k)}_{1,1}$ for the
weighted two-state Markov influencer process $P^0(t) = c^0 X^0(t)$. -/
theorem twoState_integral_mul_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) (c0 : ℝ) {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t)) (k : ℕ) :
    ∫ ω, (c0 * opinionVal (X0 0 ω 0)) * (c0 * opinionVal (X0 k ω 0)) ∂P =
      c0 ^ 2 * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) *
        ((β : ℝ) / ((α : ℝ) + (β : ℝ)) +
          ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * (1 - (α : ℝ) - (β : ℝ)) ^ k) := by
  let s1 : Fin 1 → Fin 2 := fun _ ↦ 1
  let E : Set Ω := {ω | X0 0 ω = s1 ∧ X0 k ω = s1}
  have hEm : MeasurableSet E :=
    (measurableSet_eq_fun (hX0_m 0) measurable_const).inter
      (measurableSet_eq_fun (hX0_m k) measurable_const)
  have hrew : (fun ω ↦ (c0 * opinionVal (X0 0 ω 0)) * (c0 * opinionVal (X0 k ω 0))) =
      fun ω ↦ c0 ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rcases fin1_fin2_cases (X0 0 ω) with h0 | h1 <;>
      rcases fin1_fin2_cases (X0 k ω) with h0' | h1' <;>
      simp_all [E, s1, Set.indicator, singleton_zero_ne_one, sq]
  rw [hrew, integral_const_mul, integral_indicator_const _ hEm, smul_eq_mul, mul_one]
  have hprob : P.real E =
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))).real
        {w | w 0 = s1 ∧ w k = s1} :=
    hX0.measureReal_eq
      ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply k) measurable_const))
  rw [hprob, markovChainLaw_both_one_eq, twoStateStationaryMeasure_real_one hαβ,
    twoStateInfluencerKernel_pow_one_one hαβ k]; ring

/-- Stationary variance $\mathrm{Var}(P^0(0)) = (c^0)^2 \pi(0) \pi(1)$ of the weighted two-state
Markov influencer opinion $P^0(0) = c^0 X^0(0)$. -/
theorem twoState_variance_weightedInfluencer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) (c0 : ℝ) {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t)) :
    variance (fun ω ↦ c0 * opinionVal (X0 0 ω 0)) P =
      c0 ^ 2 * ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) := by
  have hm : MemLp (fun ω ↦ c0 * opinionVal (X0 0 ω 0)) 2 P :=
    MemLp.of_bound
      (measurable_const.mul (measurable_opinionVal.comp
        ((measurable_pi_apply 0).comp (hX0_m 0)))).aestronglyMeasurable |c0|
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (opinionVal_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg c0) (opinionVal_le_one _))
  rw [variance_eq_sub hm]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  have hsq : ∫ ω, ((fun ω' ↦ c0 * opinionVal (X0 0 ω' 0)) ^ 2) ω ∂P =
      c0 ^ 2 * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) := by
    rw [show ((fun ω' ↦ c0 * opinionVal (X0 0 ω' 0)) ^ 2) =
      fun ω ↦ (c0 * opinionVal (X0 0 ω 0)) * (c0 * opinionVal (X0 0 ω 0)) by
        ext ω; simp [Pi.pow_apply, sq],
      twoState_integral_mul_step hαβ c0 hX0 hX0_m 0, pow_zero, mul_one]
    field_simp [hne]; ring
  rw [hsq, integral_const_mul, integral_opinionVal_stationary hαβ hX0 hX0_m 0]
  field_simp [hne]; ring

private lemma abs_one_sub_twoState_mul_lt_one (α β : unitInterval) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    |(1 - (α : ℝ) - (β : ℝ)) * c| < 1 := by
  have hr : |1 - (α : ℝ) - (β : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [α.2.2, β.2.2], by linarith [α.2.1, β.2.1]⟩
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul_of_nonneg_right hr hc0).trans_lt (by linarith)

private lemma integral_geomTime_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {X0 : ℕ → Ω → Fin 1 → Fin 2} (hX0_m : ∀ t, Measurable (X0 t))
    {Γ : Ω → ℕ} (hΓ_m : Measurable Γ) (hΓ_indep : IndepFun Γ (fun ω t ↦ X0 t ω) P)
    (hΓ_zero : P.real {ω | Γ ω = 0} = 0)
    (hΓ_succ : ∀ k : ℕ, P.real {ω | Γ ω = k + 1} = (1 - c) * c ^ k)
    (Φ : ℕ → (ℕ → Fin 1 → Fin 2) → ℝ) (hΦ_m : ∀ n, Measurable (Φ n))
    (hΦ_bd : ∀ n x, |Φ n x| ≤ M) :
    ∫ ω, Φ (Γ ω) (fun t ↦ X0 t ω) ∂P =
      (1 - c) * ∑' k : ℕ, c ^ k * ∫ ω, Φ (k + 1) (fun t ↦ X0 t ω) ∂P := by
  let F : Ω → ℝ := fun ω ↦ Φ (Γ ω) (fun t ↦ X0 t ω)
  have hX_traj : Measurable (fun ω t ↦ X0 t ω) := measurable_pi_iff.mpr hX0_m
  have hF_m : Measurable F :=
    (measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → Fin 1 → Fin 2) ↦ Φ p.1 p.2) hΦ_m).comp (hΓ_m.prodMk hX_traj)
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_m.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, F] using hΦ_bd _ _)
  have hpart (n : ℕ) : MeasurableSet {ω | Γ ω = n} := measurableSet_eq_fun hΓ_m measurable_const
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {ω | Γ ω = n}) := fun _ _ hmn ↦
    Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)
  have hmeas0 : P {ω | Γ ω = 0} = 0 :=
    (measureReal_eq_zero_iff (μ := P) (s := {ω | Γ ω = 0})).mp hΓ_zero
  have hsucc (k : ℕ) : ∫ ω in {ω | Γ ω = k + 1}, F ω ∂P =
      ((1 - c) * c ^ k) * ∫ ω, Φ (k + 1) (fun t ↦ X0 t ω) ∂P := by
    have hcongr : ∫ ω in {ω | Γ ω = k + 1}, F ω ∂P =
        ∫ ω in {ω | Γ ω = k + 1}, Φ (k + 1) (fun t ↦ X0 t ω) ∂P :=
      setIntegral_congr_fun (hpart (k + 1)) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω; simp [F, hω]
    rw [hcongr, ← integral_indicator (hpart (k + 1))]
    let ψ : ℕ → ℝ := fun n ↦ if n = k + 1 then 1 else 0
    have hψ_m : Measurable ψ := .of_discrete
    rw [show (fun ω ↦ ({ω' | Γ ω' = k + 1} : Set Ω).indicator
        (fun ω' ↦ Φ (k + 1) (fun t ↦ X0 t ω')) ω) =
        fun ω ↦ ψ (Γ ω) * Φ (k + 1) (fun t ↦ X0 t ω) by ext ω; simp [ψ, Set.indicator]]
    have hmul := (hΓ_indep.comp hψ_m (hΦ_m (k + 1))).integral_mul_eq_mul_integral
      (hψ_m.comp hΓ_m).aestronglyMeasurable ((hΦ_m (k + 1)).comp hX_traj).aestronglyMeasurable
    have hind_int : ∫ ω, ψ (Γ ω) ∂P = (1 - c) * c ^ k := by
      rw [show (fun ω ↦ ψ (Γ ω)) = {ω | Γ ω = k + 1}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; simp [ψ, Set.indicator],
        integral_indicator_const (1 : ℝ) (hpart (k + 1)), smul_eq_mul, mul_one, hΓ_succ k]
    simpa only [Function.comp_def, Pi.mul_apply, hind_int] using hmul
  have hsum_int := integral_iUnion hpart hdisj hF_int.integrableOn
  rw [show (⋃ n : ℕ, {ω | Γ ω = n}) = Set.univ by ext; simp, setIntegral_univ] at hsum_int
  have hbd_int (k : ℕ) : |∫ ω, Φ (k + 1) (fun t ↦ X0 t ω) ∂P| ≤ M := by
    have hk_int : Integrable (fun ω ↦ Φ (k + 1) (fun t ↦ X0 t ω)) P :=
      Integrable.of_bound ((hΦ_m (k + 1)).comp hX_traj).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hΦ_bd _ _)
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hk_int.abs (integrable_const M) fun ω ↦ hΦ_bd _ _).trans (by simp))
  have hsumm : Summable (fun n : ℕ ↦ ∫ ω in {ω | Γ ω = n}, F ω ∂P) :=
    (summable_nat_add_iff 1).mp <| by
      simp_rw [hsucc, mul_assoc]
      exact (summable_geom_mul_bounded hc0 hc1 hbd_int).mul_left (1 - c)
  have h0 : ∫ ω in {ω | Γ ω = 0}, F ω ∂P = 0 := by
    rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
  change ∫ ω, F ω ∂P = _
  rw [hsum_int, hsumm.tsum_eq_zero_add, h0, zero_add]
  simp_rw [hsucc, mul_assoc, tsum_mul_left]

/-- Expected product $\mathbb{E}[P^0(0) P^0(\Gamma)]$ at an independent positive geometric time
$\Gamma$ with parameter $1 - c \in (0, 1]$:
$\mathbb{E}[P^0(0) P^0(\Gamma)] = (c^0)^2 \left(\pi(1)^2 +
\pi(0)\pi(1) \frac{(1 - \alpha - \beta)(1 - c)}{1 - (1 - \alpha - \beta)c}\right)$. -/
theorem twoState_integral_mul_geomTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ)
    {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t))
    {Γ : Ω → ℕ} (hΓ_m : Measurable Γ) (hΓ_indep : IndepFun Γ (fun ω t ↦ X0 t ω) P)
    (hΓ_zero : P.real {ω | Γ ω = 0} = 0)
    (hΓ_succ : ∀ k : ℕ, P.real {ω | Γ ω = k + 1} = (1 - c) * c ^ k) :
    ∫ ω, (c0 * opinionVal (X0 0 ω 0)) * (c0 * opinionVal (X0 (Γ ω) ω 0)) ∂P =
      c0 ^ 2 * (((β : ℝ) / ((α : ℝ) + (β : ℝ))) ^ 2 +
        ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) *
          ((1 - (α : ℝ) - (β : ℝ)) * (1 - c) / (1 - (1 - (α : ℝ) - (β : ℝ)) * c))) := by
  let g : (Fin 1 → Fin 2) → ℝ := fun y ↦ c0 * opinionVal (y 0)
  have hg_m : Measurable g := .of_discrete
  have hg_bd (y : Fin 1 → Fin 2) : |g y| ≤ |c0| := by
    simp only [g, abs_mul, abs_of_nonneg (opinionVal_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg c0) (opinionVal_le_one _)
  have htsum := integral_geomTime_eq_tsum (M := |c0| ^ 2) hc0 hc1 hX0_m hΓ_m hΓ_indep
    hΓ_zero hΓ_succ (fun n x ↦ g (x 0) * g (x n))
    (fun n ↦ (hg_m.comp (measurable_pi_apply 0)).mul (hg_m.comp (measurable_pi_apply n)))
    (fun _ _ ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) (abs_nonneg _))
  change ∫ ω, (fun n x ↦ g (x 0) * g (x n)) (Γ ω) (fun t ↦ X0 t ω) ∂P = _
  rw [htsum]
  let π0 : ℝ := (α : ℝ) / ((α : ℝ) + (β : ℝ))
  let π1 : ℝ := (β : ℝ) / ((α : ℝ) + (β : ℝ))
  let r : ℝ := 1 - (α : ℝ) - (β : ℝ)
  have hrc_abs := abs_one_sub_twoState_mul_lt_one α β hc0 hc1
  have hrc_lt : ‖r * c‖ < 1 := by rwa [Real.norm_eq_abs]
  simp_rw [show ∀ k : ℕ, c ^ k * ∫ ω, g (X0 0 ω) * g (X0 (k + 1) ω) ∂P =
      c0 ^ 2 * π1 ^ 2 * c ^ k + c0 ^ 2 * π0 * π1 * r * (r * c) ^ k from fun k ↦ by
    dsimp only [g]; rw [twoState_integral_mul_step hαβ c0 hX0 hX0_m (k + 1)]
    dsimp only [π0, π1, r]; rw [pow_succ, mul_pow]; ring]
  have hs1 : HasSum (fun k : ℕ ↦ c0 ^ 2 * π1 ^ 2 * c ^ k) (c0 ^ 2 * π1 ^ 2 / (1 - c)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hc0 hc1).mul_left (c0 ^ 2 * π1 ^ 2)
  have hs2 : HasSum (fun k : ℕ ↦ c0 ^ 2 * π0 * π1 * r * (r * c) ^ k)
      (c0 ^ 2 * π0 * π1 * r / (1 - r * c)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hrc_lt).mul_left (c0 ^ 2 * π0 * π1 * r)
  rw [(hs1.add hs2).tsum_eq]
  have h1c : 1 - c ≠ 0 := by linarith
  have hrc : 1 - r * c ≠ 0 := by dsimp [r]; linarith [(abs_lt.mp hrc_abs).2]
  dsimp only [π0, π1, r]; field_simp [h1c, hrc]

/-- Stationary covariance $\mathrm{Cov}(P^0(0), P^0(\Gamma)) =
(c^0)^2 \pi(0)\pi(1) \frac{(1 - \alpha - \beta)(1 - c)}{1 - (1 - \alpha - \beta)c}$ at an
independent positive geometric time $\Gamma$ with parameter $1 - c \in (0, 1]$. -/
theorem twoState_covariance_geomTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ)
    {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (twoStateStationaryMeasure α β)
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t))
    {Γ : Ω → ℕ} (hΓ_m : Measurable Γ) (hΓ_indep : IndepFun Γ (fun ω t ↦ X0 t ω) P)
    (hΓ_zero : P.real {ω | Γ ω = 0} = 0)
    (hΓ_succ : ∀ k : ℕ, P.real {ω | Γ ω = k + 1} = (1 - c) * c ^ k) :
    covariance (fun ω ↦ c0 * opinionVal (X0 0 ω 0))
        (fun ω ↦ c0 * opinionVal (X0 (Γ ω) ω 0)) P =
      c0 ^ 2 * ((α : ℝ) / ((α : ℝ) + (β : ℝ))) * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) *
        ((1 - (α : ℝ) - (β : ℝ)) * (1 - c) / (1 - (1 - (α : ℝ) - (β : ℝ)) * c)) := by
  let g : (Fin 1 → Fin 2) → ℝ := fun y ↦ c0 * opinionVal (y 0)
  have hg_m : Measurable g := .of_discrete
  have hg_bd (y : Fin 1 → Fin 2) : |g y| ≤ |c0| := by
    simp only [g, abs_mul, abs_of_nonneg (opinionVal_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg c0) (opinionVal_le_one _)
  have hm0 : MemLp (fun ω ↦ g (X0 0 ω)) 2 P :=
    MemLp.of_bound (hg_m.comp (hX0_m 0)).aestronglyMeasurable |c0|
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bd _)
  have hΓX_m : Measurable (fun ω ↦ g (X0 (Γ ω) ω)) :=
    (hg_m.comp (measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → Fin 1 → Fin 2) ↦ p.2 p.1) fun k ↦ measurable_pi_apply k)).comp
      (hΓ_m.prodMk (measurable_pi_iff.mpr hX0_m))
  have hmΓ : MemLp (fun ω ↦ g (X0 (Γ ω) ω)) 2 P :=
    MemLp.of_bound hΓX_m.aestronglyMeasurable |c0|
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bd _)
  have hmean0 : ∫ ω, g (X0 0 ω) ∂P = c0 * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) := by
    simp only [g, integral_const_mul, integral_opinionVal_stationary hαβ hX0 hX0_m 0]
  have hmeanΓ : ∫ ω, g (X0 (Γ ω) ω) ∂P = c0 * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) := by
    have htsum := integral_geomTime_eq_tsum (M := |c0|) hc0 hc1 hX0_m hΓ_m hΓ_indep
      hΓ_zero hΓ_succ (fun n x ↦ g (x n)) (fun n ↦ hg_m.comp (measurable_pi_apply n))
      (fun n x ↦ hg_bd (x n))
    change ∫ ω, (fun n x ↦ g (x n)) (Γ ω) (fun t ↦ X0 t ω) ∂P = _
    rw [htsum]
    simp_rw [show ∀ k : ℕ, ∫ ω, g (X0 (k + 1) ω) ∂P = c0 * ((β : ℝ) / ((α : ℝ) + (β : ℝ))) from
      fun k ↦ by simp only [g, integral_const_mul, integral_opinionVal_stationary hαβ hX0 hX0_m _]]
    rw [tsum_mul_right, (hasSum_geometric_of_lt_one hc0 hc1).tsum_eq]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp [h1c]
  change covariance (fun ω ↦ g (X0 0 ω)) (fun ω ↦ g (X0 (Γ ω) ω)) P = _
  rw [covariance_eq_sub hm0 hmΓ]
  change (∫ ω, g (X0 0 ω) * g (X0 (Γ ω) ω) ∂P) -
    (∫ ω, g (X0 0 ω) ∂P) * (∫ ω, g (X0 (Γ ω) ω) ∂P) = _
  rw [twoState_integral_mul_geomTime hαβ hc0 hc1 c0 hX0 hX0_m hΓ_m hΓ_indep hΓ_zero hΓ_succ,
    hmean0, hmeanΓ]; ring

/-- Closed-form limiting variance of $P_\infty$ for a single class ($K = 1$) driven by a
stationary two-state Markov influencer:
$\mathrm{Var}(P_\infty) = \mathrm{Var}(P^0(0)) (1 - c^2)^{-1}
\frac{1 + (1 - \alpha - \beta)c}{1 - (1 - \alpha - \beta)c}$. -/
theorem twoState_variance_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α β : unitInterval} (hαβ : 0 < (α : ℝ) + (β : ℝ)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (c0 : ℝ) {X0 : ℕ → Ω → Fin 1 → Fin 2} {Y : ℕ → Ω' → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw (twoStateStationaryMeasure α β)
      (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω') (@markovChainLaw _ _ (twoStateStationaryMeasure α β)
      ((Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)).timeReversed
        (twoStateStationaryMeasure α β))
      (invariant_twoStateStationaryMeasure α β).isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t)) :
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ c)
        (Matrix.of fun _ _ : Fin 1 ↦ c0) Y ω' 0) P' =
      variance (fun ω ↦ c0 * opinionVal (X0 0 ω 0)) P * (1 - c ^ 2)⁻¹ *
        ((1 + (1 - (α : ℝ) - (β : ℝ)) * c) / (1 - (1 - (α : ℝ) - (β : ℝ)) * c)) := by
  let p_geom : unitInterval := ⟨1 - c, by linarith, by linarith⟩
  have hp0 : p_geom ≠ 0 := fun h0 ↦ (by linarith : 1 - c ≠ 0) (congrArg Subtype.val h0)
  let μΓ : Measure ℕ := (geometricMeasure p_geom).map (· + 1)
  have _ : IsProbabilityMeasure μΓ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const 1).aemeasurable).mpr inferInstance
  let P_prod : Measure (Ω × ℕ) := P.prod μΓ
  let X0_prod : ℕ → Ω × ℕ → Fin 1 → Fin 2 := fun t q ↦ X0 t q.1
  let Γ_prod : Ω × ℕ → ℕ := Prod.snd
  have hX0_prod_m (t : ℕ) : Measurable (X0_prod t) := (hX0_m t).comp measurable_fst
  have hX0_prod_law : HasLaw (fun q n ↦ X0_prod n q) (markovChainLaw (twoStateStationaryMeasure α β)
      (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P_prod :=
    hX0.comp measurePreserving_fst.hasLaw
  have hΓ_indep : IndepFun Γ_prod (fun q t ↦ X0_prod t q) P_prod :=
    (indepFun_prod (μ := P) (ν := μΓ) measurable_id measurable_id).symm.comp
      measurable_id (measurable_pi_iff.mpr hX0_m)
  have hP_snd (n : ℕ) : P_prod.real {q | Γ_prod q = n} = μΓ.real {n} := by
    rw [measureReal_def, show {q : Ω × ℕ | Γ_prod q = n} = Set.univ ×ˢ {n} by ext; simp [Γ_prod],
      Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  have hΓ_zero : P_prod.real {q | Γ_prod q = 0} = 0 := by
    rw [hP_snd 0, map_measureReal_apply (measurable_add_const 1) (measurableSet_singleton 0),
      show ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ by ext; simp, measureReal_empty]
  have hΓ_succ (k : ℕ) : P_prod.real {q | Γ_prod q = k + 1} = (1 - c) * c ^ k := by
    rw [hP_snd (k + 1),
      map_measureReal_apply (measurable_add_const 1) (measurableSet_singleton (k + 1)),
      show ((· + 1 : ℕ → ℕ) ⁻¹' {k + 1}) = {k} by ext; simp, measureReal_def,
      geometricMeasure_singleton hp0, ENNReal.toReal_ofReal (mul_nonneg
        (pow_nonneg (by simpa [p_geom] using hc0) k) (by dsimp [p_geom]; linarith))]
    dsimp [p_geom]; ring
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let C0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c0
  have hC00 : C 0 0 = c := rfl
  have hvar := variance_mkvLimitOpinion_singleClass_eq (P := P_prod) (P' := P')
    (C := C) (by simpa [hC00] using hc0) (by simpa [hC00] using hc1) C0
    (invariant_twoStateStationaryMeasure α β) hX0_prod_law hY hX0_prod_m hY_m
    measurable_snd hΓ_indep hΓ_zero (by simpa [hC00] using hΓ_succ)
  simp only [hC00, show ∀ y : Fin 1 → Fin 2,
      (C0.mulVec (fun m ↦ opinionVal (y m))) 0 = c0 * opinionVal (y 0) from fun y ↦ by
    simp [C0, Matrix.mulVec, dotProduct]] at hvar
  rw [hvar, twoState_variance_weightedInfluencer hαβ c0 hX0_prod_law hX0_prod_m,
    twoState_covariance_geomTime hαβ hc0 hc1 c0 hX0_prod_law hX0_prod_m
      measurable_snd hΓ_indep hΓ_zero hΓ_succ,
    twoState_variance_weightedInfluencer hαβ c0 hX0 hX0_m, inv_eq_one_div]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  have h1c : 1 - c ≠ 0 := by linarith
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  have hrc : 1 - (1 - (α : ℝ) - (β : ℝ)) * c ≠ 0 := by
    linarith [(abs_lt.mp (abs_one_sub_twoState_mul_lt_one α β hc0 hc1)).2]
  generalize 1 - (α : ℝ) - (β : ℝ) = r at hrc ⊢
  have hcr : 1 - c * r ≠ 0 := by rw [mul_comm]; exact hrc
  field_simp [hne, h1c, h1c2, hrc, hcr]; ring

/-- Closed-form limiting variance under the normalized influencer weight $c^0 = 1 - c$:
$\mathrm{Var}(P_\infty) = \frac{\alpha \beta}{(\alpha + \beta)^2} \frac{1 - c}{1 + c}
\frac{1 + (1 - \alpha - \beta)c}{1 - (1 - \alpha - \beta)c}$. -/
theorem twoState_variance_mkvLimitOpinion_one_sub {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β : unitInterval} (hαβ : 0 < (α : ℝ) + (β : ℝ))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {X0 : ℕ → Ω → Fin 1 → Fin 2} {Y : ℕ → Ω' → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw (twoStateStationaryMeasure α β)
      (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω') (@markovChainLaw _ _ (twoStateStationaryMeasure α β)
      ((Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)).timeReversed
        (twoStateStationaryMeasure α β))
      (invariant_twoStateStationaryMeasure α β).isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t)) :
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ c)
        (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) Y ω' 0) P' =
      ((α : ℝ) * (β : ℝ) / ((α : ℝ) + (β : ℝ)) ^ 2) * ((1 - c) / (1 + c)) *
        ((1 + (1 - (α : ℝ) - (β : ℝ)) * c) / (1 - (1 - (α : ℝ) - (β : ℝ)) * c)) := by
  rw [twoState_variance_mkvLimitOpinion hαβ hc0 hc1 (1 - c) hX0 hY hX0_m hY_m,
    twoState_variance_weightedInfluencer hαβ (1 - c) hX0 hX0_m,
    show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
  have hne : (α : ℝ) + (β : ℝ) ≠ 0 := hαβ.ne'
  have h1c : 1 - c ≠ 0 := by linarith
  have h1pc : 1 + c ≠ 0 := by linarith
  field_simp [hne, h1c, h1pc]

/-- Variance amplification: whenever $0 < \alpha$, $0 < \beta$, $\alpha + \beta < 1$,
$c \in (0, 1)$, and $c^0 \neq 0$, the limiting public-opinion variance strictly exceeds the
stationary weighted influencer variance $\mathrm{Var}(P^0(0))$. -/
theorem twoState_variance_lt_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α β : unitInterval} (hα : 0 < (α : ℝ)) (hβ : 0 < (β : ℝ))
    (hαβ_lt : (α : ℝ) + (β : ℝ) < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {c0 : ℝ} (hc0_ne : c0 ≠ 0)
    {X0 : ℕ → Ω → Fin 1 → Fin 2} {Y : ℕ → Ω' → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw (twoStateStationaryMeasure α β)
      (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω') (@markovChainLaw _ _ (twoStateStationaryMeasure α β)
      ((Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)).timeReversed
        (twoStateStationaryMeasure α β))
      (invariant_twoStateStationaryMeasure α β).isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t)) :
    variance (fun ω ↦ c0 * opinionVal (X0 0 ω 0)) P <
      variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ c)
        (Matrix.of fun _ _ : Fin 1 ↦ c0) Y ω' 0) P' := by
  have hαβ : 0 < (α : ℝ) + (β : ℝ) := by linarith
  rw [twoState_variance_mkvLimitOpinion hαβ hc0.le hc1 c0 hX0 hY hX0_m hY_m]
  have hv_pos : 0 < variance (fun ω ↦ c0 * opinionVal (X0 0 ω 0)) P := by
    rw [twoState_variance_weightedInfluencer hαβ c0 hX0 hX0_m]
    have : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0_ne
    positivity
  let r : ℝ := 1 - (α : ℝ) - (β : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hden1 : 0 < 1 - c ^ 2 := by nlinarith
  have hden2 : 0 < 1 - r * c := by have : r < 1 := by dsimp [r]; linarith
                                   nlinarith
  have hfac1 : 1 < (1 - c ^ 2)⁻¹ := (one_lt_inv₀ hden1).mpr (by nlinarith)
  have hfac2 : 1 < (1 + r * c) / (1 - r * c) := (one_lt_div hden2).mpr (by nlinarith)
  simpa [mul_assoc, r] using (lt_mul_iff_one_lt_right hv_pos).mpr
    (one_lt_mul_of_lt_of_le hfac1 hfac2.le)

/-- For a fixed nonzero influencer weight $c^0 \neq 0$ and $\alpha + \beta < 1$ with
$\alpha, \beta > 0$, the limiting variance formula is strictly increasing in $c \in [0, 1)$. -/
theorem strictMonoOn_twoStateLimitVariance_fixedWeight {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ_lt : α + β < 1) {c0 : ℝ} (hc0_ne : c0 ≠ 0) :
    StrictMonoOn
      (fun c : ℝ ↦ c0 ^ 2 * (α / (α + β)) * (β / (α + β)) * (1 - c ^ 2)⁻¹ *
        ((1 + (1 - α - β) * c) / (1 - (1 - α - β) * c)))
      (Set.Ico 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hαβ : 0 < α + β := by linarith
  let K : ℝ := c0 ^ 2 * (α / (α + β)) * (β / (α + β))
  have hK : 0 < K := by have := sq_pos_of_ne_zero hc0_ne; dsimp [K]; positivity
  let r : ℝ := 1 - α - β
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hf1 : (1 - x ^ 2)⁻¹ < (1 - y ^ 2)⁻¹ := inv_strictAnti₀ (by nlinarith) (by nlinarith)
  have hf2 : (1 + r * x) / (1 - r * x) < (1 + r * y) / (1 - r * y) := by
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have hdy1 : 0 < 1 - x ^ 2 := by nlinarith
  have hdx2 : 0 < 1 - r * x := by nlinarith
  simpa only [K, r, mul_assoc] using mul_lt_mul_of_pos_left
    (mul_lt_mul'' hf1 hf2 (by positivity) (by positivity)) hK

/-- Under the normalized influencer weight $c^0 = 1 - c$, for $\alpha, \beta > 0$ with
$\alpha + \beta < 1$, the limiting variance of $P_\infty$ is strictly decreasing (`StrictAntiOn`)
in $c \in [0, 1)$. -/
theorem strictAntiOn_twoStateLimitVariance_normalized {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ_lt : α + β < 1) :
    StrictAntiOn
      (fun c : ℝ ↦ (α * β / (α + β) ^ 2) * ((1 - c) / (1 + c)) *
        ((1 + (1 - α - β) * c) / (1 - (1 - α - β) * c)))
      (Set.Ico 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hαβ : 0 < α + β := by linarith
  let K : ℝ := α * β / (α + β) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let r : ℝ := 1 - α - β
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hpx : 0 < (1 + x) * (1 - r * x) := mul_pos (by linarith) (by nlinarith)
  have hpy : 0 < (1 + y) * (1 - r * y) := mul_pos (by linarith) (by nlinarith)
  have hfrac : ((1 - y) / (1 + y)) * ((1 + r * y) / (1 - r * y)) <
      ((1 - x) / (1 + x)) * ((1 + r * x) / (1 - r * x)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ hpy hpx]
    have hid : (1 - x) * (1 + r * x) * ((1 + y) * (1 - r * y)) -
        (1 - y) * (1 + r * y) * ((1 + x) * (1 - r * x)) =
        2 * (1 - r) * (y - x) * (1 + r * x * y) := by ring
    have hpos : 0 < 2 * (1 - r) * (y - x) * (1 + r * x * y) := by
      have : 0 < 1 - r := by linarith
      have : 0 < y - x := by linarith
      have : 0 ≤ r * x * y := mul_nonneg (mul_nonneg hr0.le hx0) hy0
      positivity
    linarith
  simpa only [K, r, mul_assoc] using mul_lt_mul_of_pos_left hfrac hK

/-- Bundled `ProbabilityMeasure` on `CanonicalSpace N K M₀` associated with `canonicalMeasure`. -/
def canonicalProbMeasure {N K M₀ : ℕ} (μ_χ : Measure (AgentFeatures K M₀))
    [IsProbabilityMeasure μ_χ] (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2))
    [IsProbabilityMeasure μ_X0] (h : unitInterval) {M : ℕ} (hMN : M ≤ N) :
    ProbabilityMeasure (CanonicalSpace N K M₀) :=
  ⟨canonicalMeasure (N := N) μ_χ μ_X0 h M, isProbabilityMeasure_canonicalMeasure μ_χ μ_X0 h hMN⟩

lemma canonicalProbMeasure_toMeasure {N K M₀ : ℕ} (μ_χ : Measure (AgentFeatures K M₀))
    [IsProbabilityMeasure μ_χ] (μ_X0 : Measure (ℕ → Fin M₀ → Fin 2))
    [IsProbabilityMeasure μ_X0] (h : unitInterval) {M : ℕ} (hMN : M ≤ N) :
    (canonicalProbMeasure μ_χ μ_X0 h hMN : Measure (CanonicalSpace N K M₀)) =
      canonicalMeasure (N := N) μ_χ μ_X0 h M := by rfl

/-- Transfer of `IsLinearMeanFieldSetup` along any measurable feature variable having law
`scalarLinearFeatureMeasure c0`. -/
theorem isLinearMeanFieldSetup_of_hasLaw_scalarLinear {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f₀ : Ω → AgentFeatures 1 1}
    (hf₀ : Measurable f₀) {c c0 : ℝ} (hc0 : 0 ≤ c) (hc0_pos : 0 < c0) (hsum : c + c0 ≤ 1)
    (hlaw : HasLaw f₀ (scalarLinearFeatureMeasure c0) P) :
    IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ c0) f₀ := by
  have hlin0 := isLinearMeanFieldSetup_scalarLinearFeatureMeasure hc0 hc0_pos hsum
  refine ⟨hf₀, hlin0.c_nonneg, hlin0.c0_nonneg, hlin0.c0_row_nonzero, hlin0.row_sum_le_one,
    ?_, ?_, ?_⟩
  · have hms : MeasurableSet {x : AgentFeatures 1 1 | ∀ m : Fin 1, x.influencerWeight m = c0} := by
      rw [show ({x : AgentFeatures 1 1 | ∀ m : Fin 1, x.influencerWeight m = c0} :
        Set (AgentFeatures 1 1)) = ⋂ m : Fin 1, {x | x.influencerWeight m = c0} by ext; simp]
      exact MeasurableSet.iInter fun m ↦ measurableSet_eq_fun
        ((measurable_pi_apply m).comp AgentFeatures.measurable_influencerWeight) measurable_const
    have hae : ∀ᵐ x ∂P.map f₀, ∀ m : Fin 1, x.influencerWeight m = c0 := by
      rw [hlaw.map_eq]; simpa using hlin0.influencerWeight_ae_eq
    simpa using (ae_map_iff hf₀.aemeasurable hms).mp hae
  · refine ⟨(AgentFeatures.measurable_threshold.comp hf₀).aemeasurable, ?_⟩
    change P.map (AgentFeatures.threshold ∘ f₀) = _
    rw [← Measure.map_map AgentFeatures.measurable_threshold hf₀, hlaw.map_eq]
    exact hlin0.hasLaw_threshold.map_eq
  · rw [show (fun ω : Ω ↦ (f₀ ω).community) = fun _ ↦ (0 : Fin 1) by
      funext ω; exact Subsingleton.elim _ _]
    exact indepFun_const_right _ (0 : Fin 1)

/-- Genuine canonical-model counterexample to variance monotonicity in $c$ under $c^0 = 1 - c$:
for $\alpha = \beta = 1/4$ ($\alpha + \beta = 1/2 < 1$), the Markov influencer chain is
irreducible, `mkvPublicOpinion` on `CanonicalSpace N 1 1` converges in distribution to
`mkvLimitOpinion` for every $c \in [0, 1)$, and $\mathrm{Var}(P_\infty)$ drops strictly from
$1/4$ at $c = 0$ to $5/36$ at $c = 1/2$. -/
theorem twoState_variance_monotonicity_erratum {N M : ℕ} [NeZero N]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    let α : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let β : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)
    let π := twoStateStationaryMeasure α β
    let _ : IsMarkovKernel (κ.timeReversed π) :=
      (invariant_twoStateStationaryMeasure α β).isMarkovKernel_timeReversed
    let P' := markovChainLaw π (κ.timeReversed π)
    let Y : ℕ → (ℕ → Fin 1 → Fin 2) → Fin 1 → Fin 2 := fun t ω' ↦ ω' t
    (α : ℝ) + (β : ℝ) < 1 ∧
    Kernel.IsIrreducible Measure.count κ ∧
    (∀ c ∈ Set.Ico (0 : ℝ) 1,
      let P_c := canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 - c))
        (markovChainLaw π κ) 1 M
      Tendsto (fun t ↦ (canonicalProbMeasure (scalarLinearFeatureMeasure (1 - c))
          (markovChainLaw π κ) 1 hMN).map
          (mkvPublicOpinion P_c (Matrix.of fun _ _ ↦ c) canonicalFeatures
            canonicalInfluencers canonicalClocks t))
        atTop
        (𝓝 (P'.toProbabilityMeasure.map (mkvLimitOpinion
          (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) Y)))) ∧
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - (0 : ℝ)) Y ω' 0) P' = 1 / 4 ∧
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - (1 / 2 : ℝ)) Y ω' 0) P' = 5 / 36 ∧
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - (1 / 2 : ℝ)) Y ω' 0) P' <
      variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ 1 - (0 : ℝ)) Y ω' 0) P' := by
  intro α β κ π _ P' Y
  have hα_pos : 0 < (α : ℝ) := by dsimp [α]; norm_num
  have hβ_pos : 0 < (β : ℝ) := by dsimp [β]; norm_num
  have hαβ_lt : (α : ℝ) + (β : ℝ) < 1 := by dsimp [α, β]; norm_num
  have hαβ_pos : 0 < (α : ℝ) + (β : ℝ) := by linarith
  have hY_law : HasLaw (fun ω' n ↦ Y n ω') P' P' := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hY_m (t : ℕ) : Measurable (Y t) := measurable_pi_apply t
  let P0 := markovChainLaw π κ
  let X0_id : ℕ → (ℕ → Fin 1 → Fin 2) → Fin 1 → Fin 2 := fun t w ↦ w t
  have hX0_law : HasLaw (fun w n ↦ X0_id n w) P0 P0 := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hX0_m (t : ℕ) : Measurable (X0_id t) := measurable_pi_apply t
  have hv0 : variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - (0 : ℝ)) Y ω' 0) P' = 1 / 4 := by
    rw [twoState_variance_mkvLimitOpinion_one_sub hαβ_pos le_rfl zero_lt_one
      hX0_law hY_law hX0_m hY_m]; dsimp [α, β]; norm_num
  have hv_half : variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - (1 / 2 : ℝ)) Y ω' 0) P' = 5 / 36 := by
    rw [twoState_variance_mkvLimitOpinion_one_sub hαβ_pos (by norm_num) (by norm_num)
      hX0_law hY_law hX0_m hY_m]; dsimp [α, β]; norm_num
  refine ⟨hαβ_lt, isIrreducible_twoStateInfluencerKernel hα_pos hβ_pos, ?_, hv0, hv_half, ?_⟩
  · intro c hc
    let P_c := canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 - c))
      (markovChainLaw π κ) 1 M
    have _ : IsProbabilityMeasure P_c :=
      isProbabilityMeasure_canonicalMeasure (scalarLinearFeatureMeasure (1 - c))
        (markovChainLaw π κ) 1 hMN
    obtain ⟨hiid, hclocks, _, _, hlaw_χ, hlaw_X0⟩ :=
      canonicalMeasure_realizes_all (N := N) (scalarLinearFeatureMeasure (1 - c))
        (markovChainLaw π κ) 1 zero_lt_one hM1 hMN
    have hlin := isLinearMeanFieldSetup_of_hasLaw_scalarLinear (measurable_canonicalFeatures 0)
      hc.1 (by linarith [hc.2]) (by linarith) (hlaw_χ 0)
    have hcomm1 : P_c.real {ω | (canonicalFeatures 0 ω).community = 0} = 1 := by
      simpa using sum_community_probReal_eq_one P_c (measurable_canonicalFeatures 0)
    have hC_eq : linearPeerMatrix P_c (Matrix.of fun _ _ : Fin 1 ↦ c) (canonicalFeatures 0) =
        Matrix.of fun _ _ : Fin 1 ↦ c := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hcomm1]
    have hC0_eq : linearInfluencerMatrix P_c (Matrix.of fun _ _ : Fin 1 ↦ 1 - c)
        (canonicalFeatures 0) = Matrix.of fun _ _ : Fin 1 ↦ 1 - c := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hcomm1]
    have hconv := tendsto_law_mkvPublicOpinion_mkvLimitOpinion hiid hclocks hlin
      (invariant_twoStateStationaryMeasure α β) hlaw_X0 hY_law hY_m
    rw [hC_eq, hC0_eq] at hconv
    exact hconv.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  · rw [hv0, hv_half]; norm_num

end StationaryVarianceAndComparativeStatics

/-! ### Echo-chambers model: decoupled dynamics, class-1 limit, and class-2 extinction -/

section EchoChamberAsymptotics

private lemma twoStateStationaryMeasure_symm_eq_map (ε : unitInterval) :
    twoStateStationaryMeasure ε (unitInterval.symm ε) =
      (bernoulliMeasure (1 : Fin 2) 0 (unitInterval.symm ε)).map (fun x _ ↦ x) := by
  have hpos : 0 < (ε : ℝ) + (unitInterval.symm ε : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hsum1 : (ε : ℝ) + (unitInterval.symm ε : ℝ) = 1 := by
    rw [unitInterval.coe_symm_eq]; ring
  rw [twoStateStationaryMeasure_def]; split_ifs
  rw [show (⟨(unitInterval.symm ε : ℝ) / ((ε : ℝ) + (unitInterval.symm ε : ℝ)),
      div_nonneg (unitInterval.symm ε).2.1 hpos.le,
      (div_le_one hpos).mpr (by linarith [ε.2.1])⟩ : unitInterval) = unitInterval.symm ε by
    ext; simp only; rw [hsum1, div_one]]
  refine Measure.ext_of_singleton fun y ↦ ?_
  classical
  have hf : Measurable (fun x : Fin 2 ↦ fun _ : Fin 1 ↦ x) := .of_discrete
  rw [Measure.map_apply hf (measurableSet_singleton y),
    bernoulliMeasure_apply _ (measurableSet_singleton y)]
  rcases fin1_fin2_cases y with rfl | rfl
  · rw [show ((fun x : Fin 2 ↦ fun _ : Fin 1 ↦ x) ⁻¹' {fun _ ↦ 0}) = {0} by
      ext b; simp [funext_iff], bernoulliMeasure_apply _ (measurableSet_singleton 0)]
    simp [singleton_zero_ne_one.symm]
  · rw [show ((fun x : Fin 2 ↦ fun _ : Fin 1 ↦ x) ⁻¹' {fun _ ↦ 1}) = {1} by
      ext b; simp [funext_iff], bernoulliMeasure_apply _ (measurableSet_singleton 1)]
    simp [singleton_zero_ne_one]

private lemma twoStateInfluencerKernel_symm_apply_singleton (ε : unitInterval)
    (x y : Fin 1 → Fin 2) :
    (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε (unitInterval.symm ε))) x {y} =
      twoStateStationaryMeasure ε (unitInterval.symm ε) {y} := by
  have hpos : 0 < (ε : ℝ) + (unitInterval.symm ε : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hsum1 : (ε : ℝ) + (unitInterval.symm ε : ℝ) = 1 := by
    rw [unitInterval.coe_symm_eq]; ring
  rw [Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  rcases fin1_fin2_cases x with rfl | rfl <;> rcases fin1_fin2_cases y with rfl | rfl
  · rw [twoStateInfluencerMatrix_zero_zero, twoStateStationaryMeasure_real_zero hpos, hsum1,
      unitInterval.coe_symm_eq]; ring
  · rw [twoStateInfluencerMatrix_zero_one, twoStateStationaryMeasure_real_one hpos, hsum1]; ring
  · rw [twoStateInfluencerMatrix_one_zero, twoStateStationaryMeasure_real_zero hpos, hsum1]; ring
  · rw [twoStateInfluencerMatrix_one_one, twoStateStationaryMeasure_real_one hpos, hsum1,
      unitInterval.coe_symm_eq]; ring

/-- Identification of the i.i.d. `Bernoulli(1 - ε)` influencer trajectory measure
`echoChamberInfluencerMeasure ε` with `markovChainLaw` for the two-state Markov influencer with
$\alpha = \epsilon$ and $\beta = 1 - \epsilon$. -/
theorem echoChamberInfluencerMeasure_eq_markovChainLaw (ε : unitInterval) :
    echoChamberInfluencerMeasure ε =
      markovChainLaw (twoStateStationaryMeasure ε (unitInterval.symm ε))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε (unitInterval.symm ε))) := by
  let π := twoStateStationaryMeasure ε (unitInterval.symm ε)
  let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε (unitInterval.symm ε))
  have hid : HasLaw (fun (ω : ℕ → Fin 1 → Fin 2) n ↦ ω n) (markovChainLaw π κ)
      (echoChamberInfluencerMeasure ε) := by
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (μ := echoChamberInfluencerMeasure ε) (X := fun i ω ↦ ω i) (ν := π) (κ := κ)
      (fun n ↦ (measurable_pi_apply n).aemeasurable)]
    intro n w
    have heq_inf : echoChamberInfluencerMeasure ε = Measure.infinitePi (fun _ : ℕ ↦ π) :=
      congrArg Measure.infinitePi (funext fun _ ↦ (twoStateStationaryMeasure_symm_eq_map ε).symm)
    rw [prefixLaw_singleton_eq_measure (fun m ↦ (measurable_pi_apply m).aemeasurable) w, heq_inf]
    have hset : {ω : ℕ → Fin 1 → Fin 2 | ∀ i : Fin (n + 1), ω i.1 = w i} =
        Set.pi ((Finset.univ : Finset (Fin (n + 1))).map ⟨Fin.val, Fin.val_injective⟩)
          (fun k ↦ if hk : k < n + 1 then {w ⟨k, hk⟩} else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and, forall_exists_index]
      exact ⟨fun h k i hik ↦ by subst hik; simp [i.isLt, h i],
        fun h i ↦ by simpa [i.isLt] using h i.1 i rfl⟩
    rw [hset, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ π) fun k _ ↦ by
      split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ],
      Finset.prod_map]
    trans (∏ i : Fin (n + 1), π {w i})
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
    · rw [Fin.prod_univ_succ]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (twoStateInfluencerKernel_symm_apply_singleton ε (w i.castSucc) (w i.succ)).symm
  simpa using hid.map_eq

/-- Time-reversal invariance of `markovChainLaw` for the memoryless two-state influencer kernel at
$\alpha = \epsilon$, $\beta = 1 - \epsilon$. -/
theorem echoChamberInfluencerMeasure_eq_timeReversed_markovChainLaw (ε : unitInterval) :
    let π := twoStateStationaryMeasure ε (unitInterval.symm ε)
    let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε (unitInterval.symm ε))
    @markovChainLaw _ _ π (κ.timeReversed π)
      (invariant_twoStateStationaryMeasure ε (unitInterval.symm ε)).isMarkovKernel_timeReversed =
      echoChamberInfluencerMeasure ε := by
  intro π κ
  have hrev : κ.IsReversible π := by
    rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul]
    refine Matrix.ext fun x y ↦ ENNReal.coe_injective ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ENNReal.coe_mul,
      ENNReal.coe_toNNReal (measure_ne_top π _)]
    rw [← Matrix.rowStochastic.toKernel_apply_singleton,
      ← Matrix.rowStochastic.toKernel_apply_singleton,
      twoStateInfluencerKernel_symm_apply_singleton,
      twoStateInfluencerKernel_symm_apply_singleton, mul_comm]
  rw [((invariant_twoStateStationaryMeasure ε
      (unitInterval.symm ε)).isReversible_iff_markovChainLaw_timeReversed_eq).mp hrev,
    ← echoChamberInfluencerMeasure_eq_markovChainLaw]

private def echoChamberEmb : Fin 2 × (Fin 2 × (Fin 1 → ℝ)) × ℝ → AgentFeatures 2 1 :=
  fun q ↦ ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩

private lemma measurable_echoChamberEmb : Measurable echoChamberEmb :=
  AgentFeatures.measurable_mk measurable_fst
    (measurable_fst.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp measurable_snd)

private lemma echoChamberFeatureMeasure_score_prob (ε p₁ ν : unitInterval)
    (p : Fin 2 → ℝ) (x0 : Fin 1 → Fin 2) (k : Fin 2) :
    let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let g : Fin 2 × (Fin 1 → ℝ) → ℝ≥0∞ := fun kc0 ↦
      μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, kc0.1, kc0.2, s⟩ p x0 ∧ kc0.1 = k}
    (echoChamberFeatureMeasure ε p₁ ν)
        {a | opinionScore echoChamberMatrix a p x0 > a.threshold ∧ a.community = k} =
      (unitInterval.toNNReal p₁ : ℝ≥0∞) * g (0, fun _ ↦ 1 / 2) +
        (unitInterval.toNNReal (unitInterval.symm p₁) : ℝ≥0∞) *
          ((unitInterval.toNNReal ν : ℝ≥0∞) * g (1, fun _ ↦ -1) +
            (unitInterval.toNNReal (unitInterval.symm ν) : ℝ≥0∞) * g (1, fun _ ↦ 0)) := by
  intro μs g
  let μξ : Measure (Fin 2) := bernoulliMeasure 1 0 ε
  let μκc0 : Measure (Fin 2 × (Fin 1 → ℝ)) :=
    (unitInterval.toNNReal p₁) • (Measure.dirac (0 : Fin 2)).prod
      (Measure.dirac (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) +
    (unitInterval.toNNReal (unitInterval.symm p₁)) • (Measure.dirac (1 : Fin 2)).prod
      (bernoulliMeasure (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) ν)
  have hdef : echoChamberFeatureMeasure ε p₁ ν = (μξ.prod (μκc0.prod μs)).map echoChamberEmb := rfl
  let A : Set (AgentFeatures 2 1) :=
    {a | opinionScore echoChamberMatrix a p x0 > a.threshold ∧ a.community = k}
  have hAm : MeasurableSet A :=
    (measurableSet_lt AgentFeatures.measurable_threshold
      (measurable_opinionScore echoChamberMatrix measurable_id measurable_const
        measurable_const)).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  let B : Set ((Fin 2 × (Fin 1 → ℝ)) × ℝ) :=
    {r | r.2 < opinionScore echoChamberMatrix ⟨0, r.1.1, r.1.2, r.2⟩ p x0 ∧ r.1.1 = k}
  have hBm : MeasurableSet B := hAm.preimage <|
    AgentFeatures.measurable_mk measurable_const (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  have _ : IsProbabilityMeasure μκc0 := ⟨by
    simp only [μκc0, add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ]
    change (unitInterval.toNNReal p₁ : ℝ≥0∞) * 1 +
      (unitInterval.toNNReal (unitInterval.symm p₁) : ℝ≥0∞) * 1 = 1
    rw [mul_one, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one, ← NNReal.coe_inj,
      NNReal.coe_add, NNReal.coe_one, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    exact add_sub_cancel (p₁ : ℝ) 1⟩
  rw [hdef, Measure.map_apply measurable_echoChamberEmb hAm,
    show echoChamberEmb ⁻¹' A = Set.univ ×ˢ B by
      ext ⟨ξ, kc0, s⟩; simp [echoChamberEmb, A, B, opinionScore_def, gt_iff_lt],
    Measure.prod_prod, measure_univ, one_mul, Measure.prod_apply hBm]
  have hsec (kc0 : Fin 2 × (Fin 1 → ℝ)) : μs (Prod.mk kc0 ⁻¹' B) = g kc0 := rfl
  simp_rw [hsec]
  have hμκ : μκc0 =
      (unitInterval.toNNReal p₁) • Measure.dirac ((0 : Fin 2), fun _ : Fin 1 ↦ (1 / 2 : ℝ)) +
        (unitInterval.toNNReal (unitInterval.symm p₁)) •
          ((unitInterval.toNNReal ν) • Measure.dirac ((1 : Fin 2), fun _ : Fin 1 ↦ (-1 : ℝ)) +
            (unitInterval.toNNReal (unitInterval.symm ν)) •
              Measure.dirac ((1 : Fin 2), fun _ : Fin 1 ↦ (0 : ℝ))) := by
    dsimp only [μκc0]
    rw [Measure.dirac_prod_dirac, bernoulliMeasure_def, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
  rw [hμκ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_dirac]; rfl

/-- Class-1 (`k = 0`) macro-scale influence formula in the echo-chamber model:
$\phi_1(p, x^0) = p_1 (p_1(0) / 2 + x^0 / 2)$ for every $p \in \mathcal{S}_2$. -/
theorem meanInfluence_echoChamber_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε p₁ ν : unitInterval} {f₀ : Ω → AgentFeatures 2 1}
    (hlaw : HasLaw f₀ (echoChamberFeatureMeasure ε p₁ ν) P)
    {p : Fin 2 → ℝ} (hp : p ∈ communitySimplex 2) (x0 : Fin 1 → Fin 2) :
    meanInfluence P echoChamberMatrix f₀ p x0 0 =
      (p₁ : ℝ) * (p 0 / 2 + opinionVal (x0 0) / 2) := by
  have hAm : MeasurableSet {a : AgentFeatures 2 1 |
      opinionScore echoChamberMatrix a p x0 > a.threshold ∧ a.community = 0} :=
    (measurableSet_lt AgentFeatures.measurable_threshold
      (measurable_opinionScore echoChamberMatrix measurable_id measurable_const
        measurable_const)).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  rw [meanInfluence_def, hlaw.measureReal_eq hAm, measureReal_def,
    echoChamberFeatureMeasure_score_prob]
  dsimp only
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let u : ℝ := p 0 / 2 + opinionVal (x0 0) / 2
  have hu0 : 0 ≤ u :=
    add_nonneg (div_nonneg (hp.1 0) zero_le_two) (div_nonneg (opinionVal_nonneg _) zero_le_two)
  have hu1 : u ≤ 1 := by
    have := coord_le_one_of_mem_communitySimplex hp 0
    have := opinionVal_le_one (x0 0); dsimp [u]; linarith
  have hg0 : μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 0, fun _ ↦ 1 / 2, s⟩ p x0 ∧
      (0 : Fin 2) = 0} = ENNReal.ofReal u := by
    rw [show {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 0, fun _ ↦ 1 / 2, s⟩ p x0 ∧
      (0 : Fin 2) = 0} = Set.Iio u by
        ext s; simp only [Set.mem_ofPred_eq, and_true, Set.mem_Iio, opinionScore_def,
          Fin.sum_univ_two, Fin.sum_univ_one, echoChamberMatrix_zero_zero,
          echoChamberMatrix_zero_one, zero_mul, add_zero, u]; ring_nf,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one hu1]; simp
  have hg1 (w : Fin 1 → ℝ) :
      μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, w, s⟩ p x0 ∧ (1 : Fin 2) = 0} = 0 := by
    rw [show {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, w, s⟩ p x0 ∧ (1 : Fin 2) = 0} = ∅
      by ext s; simp, measure_empty]
  rw [hg0, hg1, hg1]; simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu0, u]

/-- Class-2 (`k = 1`) macro-scale influence formula in the echo-chamber model:
$\phi_2(p, x^0) = (1 - p_1) (1 - \nu x^0) p_2$ for every $p \in \mathcal{S}_2$
(in particular $\phi_2(p, x^0) = p_2 - \nu p_2 \mathbf{1}_{x^0 = 1}$ when $p_1 = 0$). -/
theorem meanInfluence_echoChamber_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε p₁ ν : unitInterval} {f₀ : Ω → AgentFeatures 2 1}
    (hlaw : HasLaw f₀ (echoChamberFeatureMeasure ε p₁ ν) P)
    {p : Fin 2 → ℝ} (hp : p ∈ communitySimplex 2) (x0 : Fin 1 → Fin 2) :
    meanInfluence P echoChamberMatrix f₀ p x0 1 =
      (1 - (p₁ : ℝ)) * (1 - (ν : ℝ) * opinionVal (x0 0)) * p 1 := by
  have hAm : MeasurableSet {a : AgentFeatures 2 1 |
      opinionScore echoChamberMatrix a p x0 > a.threshold ∧ a.community = 1} :=
    (measurableSet_lt AgentFeatures.measurable_threshold
      (measurable_opinionScore echoChamberMatrix measurable_id measurable_const
        measurable_const)).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  rw [meanInfluence_def, hlaw.measureReal_eq hAm, measureReal_def,
    echoChamberFeatureMeasure_score_prob]
  dsimp only
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hp1_0 : 0 ≤ p 1 := hp.1 1
  have hp1_1 : p 1 ≤ 1 := coord_le_one_of_mem_communitySimplex hp 1
  have hg0 : μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 0, fun _ ↦ 1 / 2, s⟩ p x0 ∧
      (0 : Fin 2) = 1} = 0 := by
    rw [show {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 0, fun _ ↦ 1 / 2, s⟩ p x0 ∧
      (0 : Fin 2) = 1} = ∅ by ext s; simp, measure_empty]
  have hg_zero : μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, fun _ ↦ 0, s⟩ p x0 ∧
      (1 : Fin 2) = 1} = ENNReal.ofReal (p 1) := by
    rw [show {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, fun _ ↦ 0, s⟩ p x0 ∧
      (1 : Fin 2) = 1} = Set.Iio (p 1) by ext s; simp [opinionScore_def, Fin.sum_univ_two],
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1_1]; simp
  have hg_neg : μs {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, fun _ ↦ -1, s⟩ p x0 ∧
      (1 : Fin 2) = 1} = ENNReal.ofReal ((1 - opinionVal (x0 0)) * p 1) := by
    rw [show {s : ℝ | s < opinionScore echoChamberMatrix ⟨0, 1, fun _ ↦ -1, s⟩ p x0 ∧
      (1 : Fin 2) = 1} = Set.Iio (p 1 - opinionVal (x0 0)) by
        ext s; simp only [Set.mem_ofPred_eq, and_true, Set.mem_Iio, opinionScore_def,
          Fin.sum_univ_two, Fin.sum_univ_one, echoChamberMatrix_one_zero,
          echoChamberMatrix_one_one, zero_mul, one_mul, zero_add, neg_mul, ← sub_eq_add_neg]]
    rcases fin1_fin2_cases x0 with rfl | rfl
    · simp only [opinionVal_zero, sub_zero, one_mul]
      rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1_1]; simp
    · simp only [opinionVal_one, sub_self, zero_mul, ENNReal.ofReal_zero]
      rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by linarith)]
      simp only [sub_zero, div_one, ENNReal.ofReal_eq_zero]; linarith
  rw [hg0, hg_neg, hg_zero, mul_zero, zero_add]
  have h1x_nn : 0 ≤ (1 - opinionVal (x0 0)) * p 1 :=
    mul_nonneg (sub_nonneg.mpr (opinionVal_le_one _)) hp1_0
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    ENNReal.toReal_ofReal hp1_0, ENNReal.toReal_ofReal h1x_nn]; ring

private lemma echoChamberFeatureMeasure_init_prob (ε p₁ ν : unitInterval) (k : Fin 2) :
    (echoChamberFeatureMeasure ε p₁ ν).real {a | a.initOpinion = 1 ∧ a.community = k} =
      (if k = 0 then (p₁ : ℝ) else 1 - (p₁ : ℝ)) * (ε : ℝ) := by
  let μξ : Measure (Fin 2) := bernoulliMeasure 1 0 ε
  let μκc0 : Measure (Fin 2 × (Fin 1 → ℝ)) :=
    (unitInterval.toNNReal p₁) • (Measure.dirac (0 : Fin 2)).prod
      (Measure.dirac (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) +
    (unitInterval.toNNReal (unitInterval.symm p₁)) • (Measure.dirac (1 : Fin 2)).prod
      (bernoulliMeasure (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) ν)
  let μs : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hdef : echoChamberFeatureMeasure ε p₁ ν = (μξ.prod (μκc0.prod μs)).map echoChamberEmb := rfl
  let A : Set (AgentFeatures 2 1) := {a | a.initOpinion = 1 ∧ a.community = k}
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  rw [measureReal_def, hdef, Measure.map_apply measurable_echoChamberEmb hAm,
    show echoChamberEmb ⁻¹' A = ({1} : Set (Fin 2)) ×ˢ (({q | q.1 = k}) ×ˢ Set.univ) by
      ext ⟨ξ, ⟨κ, w⟩, s⟩; simp [echoChamberEmb, A, and_comm],
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have hξ : μξ {1} = (unitInterval.toNNReal ε : ℝ≥0∞) := by
    classical
    rw [bernoulliMeasure_apply _ (measurableSet_singleton 1)]; simp
  have hκ : μκc0 {q | q.1 = k} =
      if k = 0 then (unitInterval.toNNReal p₁ : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm p₁) : ℝ≥0∞) := by
    rw [show ({q : Fin 2 × (Fin 1 → ℝ) | q.1 = k}) = ({k} : Set (Fin 2)) ×ˢ Set.univ by
      ext ⟨κ, w⟩; simp]
    dsimp only [μκc0]
    simp only [add_apply, smul_apply, Measure.prod_prod, measure_univ, mul_one]
    fin_cases k <;> simp
  rw [hξ, hκ, ENNReal.toReal_mul]
  fin_cases k <;> simp [unitInterval.coe_symm_eq, mul_comm]

/-- Pathwise linear identification of class-1 (`k = 0`) McKean--Vlasov opinion in the
echo-chamber model at $h = 1$:
$P_1(t + 1) = (p_1 / 2) P_1(t) + (p_1 / 2) X^0(t)$ almost surely from $P_1(0) = p_1 \epsilon$. -/
theorem echoChamber_mkvPublicOpinion_zero_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε p₁ ν : unitInterval}
    {χ : Fin N → Ω → AgentFeatures 2 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlaw_χ : HasLaw (χ 0) (echoChamberFeatureMeasure ε p₁ ν) P) (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P echoChamberMatrix χ X0 B t ω 0 =
      linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ (p₁ : ℝ) / 2)
        (fun _ ↦ (p₁ : ℝ) * (ε : ℝ))
        (fun s _ ↦ ((p₁ : ℝ) / 2) * opinionVal (X0 s ω 0)) t 0 := by
  induction t with
  | zero =>
      filter_upwards [mkvPublicOpinion_zero_ae_eq echoChamberMatrix hiid hclocks] with ω hω
      have hAm : MeasurableSet {a : AgentFeatures 2 1 | a.initOpinion = 1 ∧ a.community = 0} :=
        (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
          (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
      rw [hω 0, hlaw_χ.measureReal_eq hAm, echoChamberFeatureMeasure_init_prob]; simp
  | succ t ih =>
      filter_upwards [ih, mkvPublicOpinion_succ_ae_eq echoChamberMatrix hiid hclocks t,
        mkvPublicOpinion_ae_mem_communitySimplex echoChamberMatrix hiid hclocks t] with ω hih hrec
        hmem
      rw [hrec 0, sub_self, zero_mul, zero_add, one_mul,
        meanInfluence_echoChamber_zero hlaw_χ hmem (X0 t ω), hih, linearMkvProcess_succ]
      simp [Matrix.mulVec, dotProduct]; ring

/-- Convergence in distribution and exact limiting expectation and variance of class 1 (`k = 0`)
in the echo-chamber model at $h = 1$:
$\mathbb{E}[P_{1,\infty}] = \frac{p_1}{2 - p_1}(1 - \epsilon)$ and
$\mathrm{Var}(P_{1,\infty}) = \frac{p_1^2}{4 - p_1^2}\epsilon(1 - \epsilon)$. -/
theorem echoChamber_classOne_limit_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ε p₁ ν : unitInterval} {χ : Fin N → Ω → AgentFeatures 2 1}
    {X0 : ℕ → Ω → Fin 1 → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {Y : ℕ → Ω' → Fin 1 → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlaw_χ : HasLaw (χ 0) (echoChamberFeatureMeasure ε p₁ ν) P)
    (hlaw_X0 : HasLaw (fun ω t ↦ X0 t ω) (echoChamberInfluencerMeasure ε) P)
    (hlaw_Y : HasLaw (fun ω' t ↦ Y t ω') (echoChamberInfluencerMeasure ε) P')
    (hY_m : ∀ t, Measurable (Y t)) :
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (p₁ : ℝ) / 2
    let C0₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (p₁ : ℝ) / 2
    Tendsto (fun t ↦ P.toProbabilityMeasure.map
        (fun ω ↦ mkvPublicOpinion P echoChamberMatrix χ X0 B t ω 0)) atTop
      (𝓝 (P'.toProbabilityMeasure.map (fun ω' ↦ mkvLimitOpinion C₁ C0₁ Y ω' 0))) ∧
    ∫ ω', mkvLimitOpinion C₁ C0₁ Y ω' 0 ∂P' = ((p₁ : ℝ) / (2 - (p₁ : ℝ))) * (1 - (ε : ℝ)) ∧
    variance (fun ω' ↦ mkvLimitOpinion C₁ C0₁ Y ω' 0) P' =
      ((p₁ : ℝ) ^ 2 / (4 - (p₁ : ℝ) ^ 2)) * (ε : ℝ) * (1 - (ε : ℝ)) := by
  intro C₁ C0₁
  let β_ε := unitInterval.symm ε
  let π := twoStateStationaryMeasure ε β_ε
  let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε β_ε)
  have hpos : 0 < (ε : ℝ) + (β_ε : ℝ) := by dsimp [β_ε]; linarith
  have hsum1 : (ε : ℝ) + (β_ε : ℝ) = 1 := by dsimp [β_ε]; ring
  have hc0 : 0 ≤ C₁ 0 0 := div_nonneg p₁.2.1 zero_le_two
  have hc1 : C₁ 0 0 < 1 := by change (p₁ : ℝ) / 2 < 1; linarith [p₁.2.2]
  have hC_lt : ‖C₁‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  have hX0_mk : HasLaw (fun ω t ↦ X0 t ω) (markovChainLaw π κ) P := by
    rwa [← echoChamberInfluencerMeasure_eq_markovChainLaw ε]
  have hY_mk : HasLaw (fun ω' t ↦ Y t ω') (@markovChainLaw _ _ π (κ.timeReversed π)
      (invariant_twoStateStationaryMeasure ε β_ε).isMarkovKernel_timeReversed) P' := by
    rwa [echoChamberInfluencerMeasure_eq_timeReversed_markovChainLaw ε]
  refine ⟨?_, ?_, ?_⟩
  · have hvec := tendsto_law_linearMkvProcess_mkvLimitOpinion hC_lt C0₁
      (fun _ ↦ (p₁ : ℝ) * (ε : ℝ)) (invariant_twoStateStationaryMeasure ε β_ε)
      hX0_mk hY_mk hiid.2.1 hY_m
    have h0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hvec
      (continuous_apply (0 : Fin 1))
    rw [show (P'.toProbabilityMeasure.map (mkvLimitOpinion C₁ C0₁ Y)).map (fun v ↦ v 0) =
        P'.toProbabilityMeasure.map (fun ω' ↦ mkvLimitOpinion C₁ C0₁ Y ω' 0) from
      ProbabilityMeasure.toMeasure_injective
        (Measure.map_map (measurable_pi_apply 0) (measurable_mkvLimitOpinion hC_lt C0₁ hY_m))] at h0
    refine h0.congr fun t ↦ ProbabilityMeasure.toMeasure_injective ?_
    have hm_lin : Measurable (fun ω ↦ linearMkvProcess C₁ (fun _ ↦ (p₁ : ℝ) * (ε : ℝ))
        (fun s ↦ C0₁.mulVec (fun m ↦ opinionVal (X0 s ω m))) t) := by
      induction t with
      | zero => exact measurable_const
      | succ s ihs =>
          refine measurable_pi_iff.mpr fun k ↦ ?_
          simp only [linearMkvProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_one]
          exact (measurable_const.mul ((measurable_pi_apply 0).comp ihs)).add
            (measurable_const.mul (measurable_opinionVal.comp
              ((measurable_pi_apply 0).comp (hiid.2.1 s))))
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    rw [Measure.map_map (measurable_pi_apply 0) hm_lin]
    refine Measure.map_congr ?_
    filter_upwards [echoChamber_mkvPublicOpinion_zero_ae_eq hiid hclocks hlaw_χ t] with ω hω
    dsimp only [Function.comp_apply]
    rw [hω]; congr 2; funext s k; rw [Subsingleton.elim k 0]
    simp [C0₁, Matrix.mulVec, dotProduct]
  · rw [singleClass_integral_mkvLimitOpinion hc0 hc1 C0₁
      (invariant_twoStateStationaryMeasure ε β_ε) hX0_mk hY_mk hiid.2.1 hY_m,
      show (fun ω ↦ (C0₁.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0) =
        fun ω ↦ ((p₁ : ℝ) / 2) * opinionVal (X0 0 ω 0) by
        ext ω; simp [C0₁, Matrix.mulVec, dotProduct],
      integral_const_mul, integral_opinionVal_stationary hpos hX0_mk hiid.2.1 0, hsum1]
    dsimp [C₁, β_ε]
    have h2p : 2 - (p₁ : ℝ) ≠ 0 := by linarith [p₁.2.2]
    have h1p : 1 - (p₁ : ℝ) / 2 ≠ 0 := by linarith [p₁.2.2]
    field_simp [h2p, h1p]
  · dsimp only [C₁, C0₁]
    rw [twoState_variance_mkvLimitOpinion hpos (div_nonneg p₁.2.1 zero_le_two)
      (by linarith [p₁.2.2]) ((p₁ : ℝ) / 2) hX0_mk hY_mk hiid.2.1 hY_m,
      twoState_variance_weightedInfluencer hpos ((p₁ : ℝ) / 2) hX0_mk hiid.2.1, hsum1]
    dsimp [β_ε]
    rw [show 1 - ((p₁ : ℝ) / 2) ^ 2 = (4 - (p₁ : ℝ) ^ 2) / 4 by ring, inv_div]
    have h4p : 4 - (p₁ : ℝ) ^ 2 ≠ 0 := by nlinarith [p₁.2.1, p₁.2.2]
    field_simp [h4p]; ring

/-- Concrete canonical-model counterexample for the class-1 limiting variance in the echo-chamber
model at $\epsilon = 1/4$, $\nu = 1/2$:
for $p_1 = 1$, $\mathbb{E}[P_{1,\infty}] = 3/4 = 1 - \epsilon$ while
$\mathrm{Var}(P_{1,\infty}) = 1/16 \neq 9/64 = 3\epsilon(1 - \epsilon)/4$; for $p_1 = 1/2$ (both
communities inhabited with mass $1/2$), $\mathbb{E}[P_{1,\infty}] = 1/4$ and
$\mathrm{Var}(P_{1,\infty}) = 1/80 \neq 9/64$ (and even rescaled by $p_1^{-2}$,
$\mathrm{Var}(P_{1,\infty} / p_1) = 1/20 \neq 9/64$). -/
theorem echoChamber_classOne_variance_erratum {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    let ε : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let ν : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P' := echoChamberInfluencerMeasure ε
    let Y : ℕ → (ℕ → Fin 1 → Fin 2) → Fin 1 → Fin 2 := fun t ω' ↦ ω' t
    IsCanonicalModelRealization (N := N) (echoChamberFeatureMeasure ε 1 ν) P' 1 M ∧
    IsCanonicalModelRealization (N := N)
      (echoChamberFeatureMeasure ε ⟨1 / 2, by norm_num, by norm_num⟩ ν) P' 1 M ∧
    ∫ ω', mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) / 2)
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) / 2) Y ω' 0 ∂P' = 3 / 4 ∧
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) / 2)
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) / 2) Y ω' 0) P' = 1 / 16 ∧
    (1 / 16 : ℝ) ≠ 3 * (ε : ℝ) * (1 - (ε : ℝ)) / 4 ∧
    ∫ ω', mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) / 2)
      (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) / 2) Y ω' 0 ∂P' = 1 / 4 ∧
    variance (fun ω' ↦ mkvLimitOpinion (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) / 2)
      (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) / 2) Y ω' 0) P' = 1 / 80 ∧
    (1 / 80 : ℝ) ≠ 3 * (ε : ℝ) * (1 - (ε : ℝ)) / 4 := by
  intro ε ν P' Y
  have hreal1 := echoChamberCanonicalMeasure_realizes_all (N := N) ε 1 ν 1 zero_lt_one hM1 hMN
  let p_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal_half := echoChamberCanonicalMeasure_realizes_all (N := N) ε p_half ν 1
    zero_lt_one hM1 hMN
  have hY_law : HasLaw (fun ω' t ↦ Y t ω') P' P' := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hY_m (t : ℕ) : Measurable (Y t) := measurable_pi_apply t
  have _ : IsProbabilityMeasure (canonicalMeasure (N := N) (echoChamberFeatureMeasure ε 1 ν)
      P' 1 M) := isProbabilityMeasure_canonicalMeasure (echoChamberFeatureMeasure ε 1 ν) P' 1 hMN
  have ⟨hiid1, hcl1, _, _, hχ1, hX01⟩ := hreal1
  have ⟨_, hm1, hv1⟩ := echoChamber_classOne_limit_moments hiid1 hcl1 (hχ1 0) hX01 hY_law hY_m
  simp only [Set.Icc.coe_one] at hm1 hv1
  have _ : IsProbabilityMeasure (canonicalMeasure (N := N) (echoChamberFeatureMeasure ε p_half ν)
      P' 1 M) := isProbabilityMeasure_canonicalMeasure
        (echoChamberFeatureMeasure ε p_half ν) P' 1 hMN
  have ⟨hiidh, hclh, _, _, hχh, hX0h⟩ := hreal_half
  have ⟨_, hmh, hvh⟩ := echoChamber_classOne_limit_moments hiidh hclh (hχh 0) hX0h hY_law hY_m
  refine ⟨hreal1, hreal_half, by rw [hm1]; dsimp [ε]; norm_num,
    by rw [hv1]; dsimp [ε]; norm_num, by dsimp [ε]; norm_num,
    by simpa [p_half, ε] using (hmh.trans (by dsimp [p_half, ε]; norm_num)),
    by simpa [p_half, ε] using (hvh.trans (by dsimp [p_half, ε]; norm_num)),
    by dsimp [ε]; norm_num⟩

/-- One-step multiplicative decay of class-2 (`k = 1`) McKean--Vlasov opinion in the echo-chamber
model at $h = 1$: $P_2(t + 1) = (1 - p_1)(1 - \nu X^0(t)) P_2(t)$ almost surely. -/
theorem echoChamber_mkvPublicOpinion_one_succ_ae_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {ε p₁ ν : unitInterval}
    {χ : Fin N → Ω → AgentFeatures 2 1} {X0 : ℕ → Ω → Fin 1 → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlaw_χ : HasLaw (χ 0) (echoChamberFeatureMeasure ε p₁ ν) P) (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P echoChamberMatrix χ X0 B (t + 1) ω 1 =
      (1 - (p₁ : ℝ)) * (1 - (ν : ℝ) * opinionVal (X0 t ω 0)) *
        mkvPublicOpinion P echoChamberMatrix χ X0 B t ω 1 := by
  filter_upwards [mkvPublicOpinion_succ_ae_eq echoChamberMatrix hiid hclocks t,
    mkvPublicOpinion_ae_mem_communitySimplex echoChamberMatrix hiid hclocks t] with ω hrec hmem
  rw [hrec 1, sub_self, zero_mul, zero_add, one_mul,
    meanInfluence_echoChamber_one hlaw_χ hmem (X0 t ω)]

/-- Almost sure extinction of opinion `1` in class 2 (`k = 1`) of the echo-chamber model at
$h = 1$: whenever $\epsilon < 1$ and $0 < \nu$ (for every $p_1 \in [0, 1]$, including $p_1 = 0$),
$P_2(t) \to 0$ almost surely as $t \to \infty$. -/
theorem echoChamber_mkvPublicOpinion_one_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {ε p₁ ν : unitInterval}
    (hε : (ε : ℝ) < 1) (hν : 0 < (ν : ℝ)) {χ : Fin N → Ω → AgentFeatures 2 1}
    {X0 : ℕ → Ω → Fin 1 → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlaw_χ : HasLaw (χ 0) (echoChamberFeatureMeasure ε p₁ ν) P)
    (hlaw_X0 : HasLaw (fun ω t ↦ X0 t ω) (echoChamberInfluencerMeasure ε) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ mkvPublicOpinion P echoChamberMatrix χ X0 B t ω 1)
      atTop (𝓝 0) := by
  let a : (Fin 1 → Fin 2) → ℝ := fun y ↦ (1 - (p₁ : ℝ)) * (1 - (ν : ℝ) * opinionVal (y 0))
  have ha_m : Measurable a := .of_discrete
  have hνy (y : Fin 1 → Fin 2) : 0 ≤ (ν : ℝ) * opinionVal (y 0) ∧ (ν : ℝ) * opinionVal (y 0) ≤ 1 :=
    ⟨mul_nonneg ν.2.1 (opinionVal_nonneg _),
      by nlinarith [ν.2.2, opinionVal_nonneg (y 0), opinionVal_le_one (y 0)]⟩
  have ha_nn (y : Fin 1 → Fin 2) : 0 ≤ a y :=
    mul_nonneg (by linarith [p₁.2.2]) (by linarith [(hνy y).2])
  have ha_le (y : Fin 1 → Fin 2) : a y ≤ 1 := by
    dsimp [a]; nlinarith [p₁.2.1, p₁.2.2, (hνy y).1, (hνy y).2]
  let prodX : ℕ → Ω → ℝ := fun t ω ↦ ∏ s ∈ Finset.range t, a (X0 s ω)
  have hprod_ae (t : ℕ) : ∀ᵐ ω ∂P, mkvPublicOpinion P echoChamberMatrix χ X0 B t ω 1 =
      (1 - (p₁ : ℝ)) * (ε : ℝ) * prodX t ω := by
    induction t with
    | zero =>
        filter_upwards [mkvPublicOpinion_zero_ae_eq echoChamberMatrix hiid hclocks] with ω hω
        have hAm : MeasurableSet {x : AgentFeatures 2 1 | x.initOpinion = 1 ∧ x.community = 1} :=
          (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
            (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
        rw [hω 1, hlaw_χ.measureReal_eq hAm, echoChamberFeatureMeasure_init_prob]; simp [prodX]
    | succ t ih =>
        filter_upwards [ih, echoChamber_mkvPublicOpinion_one_succ_ae_eq hiid hclocks hlaw_χ t]
          with ω hih hstep
        rw [hstep, hih]; dsimp [prodX, a]; rw [Finset.prod_range_succ]; ring
  let q : ℝ := (1 - (p₁ : ℝ)) * (1 - (ν : ℝ) * (1 - (ε : ℝ)))
  have h1νε_nn : 0 ≤ 1 - (ν : ℝ) * (1 - (ε : ℝ)) := by nlinarith [ν.2.2, ε.2.1, hε]
  have hq0 : 0 ≤ q := mul_nonneg (by linarith [p₁.2.2]) h1νε_nn
  have hq1 : q < 1 := by
    have : 0 < (ν : ℝ) * (1 - (ε : ℝ)) := mul_pos hν (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith [p₁.2.1] : 1 - (p₁ : ℝ) ≤ 1)
      h1νε_nn).trans_lt (by linarith)
  let π := twoStateStationaryMeasure ε (unitInterval.symm ε)
  let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix ε (unitInterval.symm ε))
  have hX0_mk : HasLaw (fun ω t ↦ X0 t ω) (markovChainLaw π κ) P := by
    rwa [← echoChamberInfluencerMeasure_eq_markovChainLaw ε]
  have hpos_sum : 0 < (ε : ℝ) + (unitInterval.symm ε : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hsum1 : (ε : ℝ) + (unitInterval.symm ε : ℝ) = 1 := by rw [unitInterval.coe_symm_eq]; ring
  have hint_prod (t : ℕ) : ∫ ω, prodX t ω ∂P = q ^ t := by
    have h_inf : echoChamberInfluencerMeasure ε = Measure.infinitePi (fun _ : ℕ ↦ π) :=
      congrArg Measure.infinitePi (funext fun _ ↦ (twoStateStationaryMeasure_symm_eq_map ε).symm)
    have hiid_X0 : iIndepFun X0 P := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hiid.2.1, hlaw_X0.map_eq, h_inf]
      congr 1; funext s
      rw [show X0 s = (fun w : ℕ → Fin 1 → Fin 2 ↦ w s) ∘ (fun ω r ↦ X0 r ω) from rfl,
        ← Measure.map_map (measurable_pi_apply s) (measurable_pi_iff.mpr hiid.2.1),
        hlaw_X0.map_eq, h_inf]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ π) s).map_eq.symm
    induction t with
    | zero => simp [prodX]
    | succ t ih =>
        simp_rw [show ∀ ω, prodX (t + 1) ω = prodX t ω * a (X0 t ω) from fun ω ↦ by
          simp [prodX, Finset.prod_range_succ]]
        have hind_t : IndepFun (prodX t) (fun ω ↦ a (X0 t ω)) P := by
          have hfin := hiid_X0.indepFun_finset (Finset.range t) {t}
            (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hiid.2.1
          let Φ₁ : (∀ i : Finset.range t, Fin 1 → Fin 2) → ℝ :=
            fun u ↦ ∏ i : Finset.range t, a (u i)
          have hc := hfin.comp (φ := Φ₁)
            (Finset.measurable_prod Finset.univ fun i _ ↦ ha_m.comp (measurable_pi_apply i))
            (ha_m.comp (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩))
          rwa [show (Φ₁ ∘ fun ω (i : Finset.range t) ↦ X0 i.1 ω) = prodX t by
            ext ω; simp only [Function.comp_apply, Φ₁, prodX, Finset.univ_eq_attach]
            exact Finset.prod_attach (Finset.range t) (fun s ↦ a (X0 s ω))] at hc
        rw [show (fun ω ↦ prodX t ω * a (X0 t ω)) = prodX t * fun ω ↦ a (X0 t ω) from rfl,
          hind_t.integral_mul_eq_mul_integral
            (Finset.measurable_prod _ fun s _ ↦ ha_m.comp (hiid.2.1 s)).aestronglyMeasurable
            (ha_m.comp (hiid.2.1 t)).aestronglyMeasurable, ih]
        have hop_int : Integrable (fun ω ↦ (ν : ℝ) * opinionVal (X0 t ω 0)) P :=
          Integrable.of_bound
            (measurable_const.mul (measurable_opinionVal.comp
              ((measurable_pi_apply 0).comp (hiid.2.1 t)))).aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hνy _).1]; exact (hνy _).2)
        dsimp [a]
        rw [integral_const_mul, integral_sub (integrable_const 1) hop_int, integral_const,
          probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          integral_opinionVal_stationary hpos_sum hX0_mk hiid.2.1 t, hsum1,
          unitInterval.coe_symm_eq, div_one, pow_succ]
  have hprod_m (t : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (prodX t ω)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun s _ ↦ ha_m.comp (hiid.2.1 s))
  have hlint_prod : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (prodX t ω) ∂P) < ⊤ := by
    rw [lintegral_tsum fun t ↦ (hprod_m t).aemeasurable]
    have hterm (t : ℕ) : ∫⁻ ω, ENNReal.ofReal (prodX t ω) ∂P = ENNReal.ofReal (q ^ t) := by
      have hp_int : Integrable (prodX t) P :=
        Integrable.of_bound
          (Finset.measurable_prod _ fun s _ ↦ ha_m.comp (hiid.2.1 s)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun s _ ↦ ha_nn _)]
            exact Finset.prod_le_one₀ (fun s _ ↦ ha_nn _) (fun s _ ↦ ha_le _))
      rw [← ofReal_integral_eq_lintegral_ofReal hp_int
        (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun s _ ↦ ha_nn _), hint_prod t]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ pow_nonneg hq0 t)
      (summable_geometric_of_lt_one hq0 hq1)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.mpr hprod_ae,
    ae_lt_top (Measurable.tsum hprod_m) hlint_prod.ne] with ω hω hfin
  have hsum_prod : Summable (fun t : ℕ ↦ prodX t ω) := by
    refine summable_of_sum_le (c := (∑' t : ℕ, ENNReal.ofReal (prodX t ω)).toReal)
      (fun t ↦ Finset.prod_nonneg fun s _ ↦ ha_nn _) fun u ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ t ∈ u, prodX t ω) ≤ ∑' t : ℕ, ENNReal.ofReal (prodX t ω) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ Finset.prod_nonneg fun s _ ↦ ha_nn _]
      exact sum_le_tsum u
    have hnn_sum : 0 ≤ ∑ t ∈ u, prodX t ω :=
      Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun s _ ↦ ha_nn _
    simpa [ENNReal.toReal_ofReal hnn_sum] using ENNReal.toReal_mono hfin.ne hle_enn
  exact ((by simpa using hsum_prod.tendsto_atTop_zero.const_mul ((1 - (p₁ : ℝ)) * (ε : ℝ)) :
    Tendsto (fun t : ℕ ↦ (1 - (p₁ : ℝ)) * (ε : ℝ) * prodX t ω) atTop (𝓝 0))).congr
    fun t ↦ (hω t).symm

end EchoChamberAsymptotics

end Papers.arxiv_2306_16553
