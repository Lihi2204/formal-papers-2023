module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
public import TauCeti.Probability.Moments.Mixture

import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Covariance

/-!
# Conditional Hypoexponential Waiting-Time Moments and Mixture Identities (Section 3)

Formalizes the conditional hypoexponential waiting-time formulas (`\eqref{cond_wait}`,
`\eqref{cond_mean_wait}`, `\eqref{cond_var_wait}`, `mainArxiv0809.tex:560-580`), the conditional
waiting-time Markov kernel `erlangACondWaitKernel`, the repaired `(Q + 1 - c : ℕ)` mixture mean,
variance, and covariance identities (`mainArxiv0809.tex:642-660, 710-717`), and Poisson-queue
counterexamples refuting the literal `(Q - c)^+` and unscaled covariance formulas
(`arXiv:2308.04684v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_04684.erlangAPhaseRate`, `hasLaw_sum_erlangAPhaseRate`,
  `integral_id_hypoexponentialMeasure_erlangAPhaseRate`,
  `variance_id_hypoexponentialMeasure_erlangAPhaseRate`
- `Papers.arxiv_2308_04684.erlangACondWaitKernel`, `isMarkovKernel_erlangACondWaitKernel`,
  `integral_id_erlangACondWaitKernel`, `variance_id_erlangACondWaitKernel`
- `Papers.arxiv_2308_04684.erlangAJointQueueWaitMeasure`,
  `integral_snd_erlangAJointQueueWaitMeasure`, `variance_snd_erlangAJointQueueWaitMeasure`,
  `covariance_snd_fst_erlangAJointQueueWaitMeasure`
- `Papers.arxiv_2308_04684.literal_mean_wait_lt_true_on_poissonMeasure`,
  `erlangACondWait_literal_formulas_counterexample`

## Source correspondence

- Conditional waiting-time hypoexponential phase sum `\eqref{cond_wait}` and moments
  `\eqref{cond_mean_wait}`, `\eqref{cond_var_wait}` (`arXiv:2308.04684v1`,
  `mainArxiv0809.tex:560-580`)
- Unconditional waiting-time moments `\eqref{mean_wait_digamma}`, `\eqref{var_wait_trigamma}`, and
  queue-wait covariance (`mainArxiv0809.tex:642-660, 710-717`)

## Formalization Notes

Equations `\eqref{mean_wait_digamma}` (`mainArxiv0809.tex:643`), `\eqref{var_wait_trigamma}`
(`mainArxiv0809.tex:657-660`), and the covariance derivation (`mainArxiv0809.tex:714-717`) write
`(Q - c)^+` rather than `(Q + 1 - c : ℕ)`, omitting the `j = 0` in-service phase when `Q ≥ c`,
and lines `714-719` drop the `1 / theta` derivative factor in `Cov[W, Q]`. Both discrepancies are
refuted simultaneously on `poissonMeasure (1 / 2)` (`c = 1, mu = 1, theta = 1 / 2`) in
`erlangACondWait_literal_formulas_counterexample` and repaired in the exact kernel mixture
identities.
-/

public section

namespace Papers.arxiv_2308_04684

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Conditional hypoexponential waiting-time moments -/

section HypoexponentialWait

/-- Exponential phase rate `mu * c + theta * j` for the `j`-th departure/abandonment phase ahead
of a waiting virtual customer in an Erlang-A queue with `c` servers. -/
noncomputable def erlangAPhaseRate (mu theta : ℝ) (c : ℕ) {n : ℕ} (j : Fin n) : ℝ :=
  mu * (c : ℝ) + theta * (j : ℝ)
/-- Unapplied definitional equality for `erlangAPhaseRate`. -/
theorem erlangAPhaseRate_def (mu theta : ℝ) (c n : ℕ) :
    erlangAPhaseRate mu theta c (n := n) = fun j : Fin n ↦ mu * (c : ℝ) + theta * (j : ℝ) := by
  rfl
/-- Evaluation formula for `erlangAPhaseRate`. -/
@[simp] theorem erlangAPhaseRate_apply (mu theta : ℝ) (c : ℕ) {n : ℕ} (j : Fin n) :
    erlangAPhaseRate mu theta c j = mu * (c : ℝ) + theta * (j : ℝ) := by rfl

/-- Strict positivity of every Erlang-A phase rate when `0 < mu`, `0 ≤ theta`, and `0 < c`. -/
theorem erlangAPhaseRate_pos {mu theta : ℝ} {c n : ℕ} (hmu : 0 < mu) (hθ : 0 ≤ theta)
    (hc : 0 < c) (j : Fin n) : 0 < erlangAPhaseRate mu theta c j := by
  simp only [erlangAPhaseRate_apply]
  have hc' : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  positivity

/-- Lower bound `mu * c ≤ erlangAPhaseRate mu theta c j` when `0 ≤ theta`. -/
theorem mul_le_erlangAPhaseRate {mu theta : ℝ} {c n : ℕ} (hθ : 0 ≤ theta) (j : Fin n) :
    mu * (c : ℝ) ≤ erlangAPhaseRate mu theta c j := by
  simp only [erlangAPhaseRate_apply]
  linarith [mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) j)]

/-- A sum of `n` independent exponential phase durations with rates `erlangAPhaseRate mu theta c`
has law `hypoexponentialMeasure (erlangAPhaseRate mu theta c)`. -/
theorem hasLaw_sum_erlangAPhaseRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mu theta : ℝ} {c n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ j : Fin n, HasLaw (Y j) (expMeasure (erlangAPhaseRate mu theta c j)) P) :
    HasLaw (fun ω ↦ ∑ j : Fin n, Y j ω)
      (TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n))) P :=
  hindep.hasLaw_sum_hypoexponentialMeasure hY

/-- Mean of the `n`-phase Erlang-A hypoexponential waiting law as a harmonic-type finite sum. -/
theorem integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 ≤ theta) (hc : 0 < c) (n : ℕ) :
    ∫ x, x ∂TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n)) =
      ∑ j ∈ Finset.range n, 1 / (mu * (c : ℝ) + theta * (j : ℝ)) := by
  rw [TauCeti.Probability.integral_id_hypoexponentialMeasure (erlangAPhaseRate_pos hmu hθ hc)]
  simp only [erlangAPhaseRate_apply, one_div]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (mu * (c : ℝ) + theta * (j : ℝ))⁻¹) n

/-- Exact digamma formula for the mean of the `n`-phase Erlang-A hypoexponential waiting law. -/
theorem integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (n : ℕ) :
    ∫ x, x ∂TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n)) =
      (Real.digamma (mu * (c : ℝ) / theta + (n : ℝ)) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta := by
  rw [integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum hmu hθ.le hc n]
  set x : ℝ := mu * (c : ℝ) / theta
  have hx : 0 < x := div_pos (mul_pos hmu (Nat.cast_pos.mpr hc)) hθ
  have hdig := Real.digamma_apply_add_nat
    (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m] : ∀ m : ℕ, x ≠ -(m : ℝ)) n
  have hsum : ∑ j ∈ Finset.range n, 1 / (mu * (c : ℝ) + theta * (j : ℝ)) =
      (∑ j ∈ Finset.range n, (x + (j : ℝ))⁻¹) / theta := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : mu * (c : ℝ) + theta * (j : ℝ) = theta * (x + (j : ℝ)) := by
      simp only [x]; field_simp [hθ.ne']
    rw [hxj, one_div, mul_inv_rev, div_eq_mul_inv, mul_comm]
  rw [hsum, show ∑ j ∈ Finset.range n, (x + (j : ℝ))⁻¹ =
    Real.digamma (x + (n : ℝ)) - Real.digamma x by linarith]

/-- Conditional mean waiting time for `k` waiting customers ahead (`n = k + 1` phases) as a
finite sum of reciprocal phase rates. -/
theorem integral_id_hypoexponentialMeasure_erlangAPhaseRate_eq_sum {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (k : ℕ) :
    ∫ x, x ∂TauCeti.Probability.hypoexponentialMeasure
        (erlangAPhaseRate mu theta c (n := k + 1)) =
      ∑ j ∈ Finset.range (k + 1), 1 / (mu * (c : ℝ) + theta * (j : ℝ)) :=
  integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum hmu hθ.le hc (k + 1)

/-- Closed-form digamma formula for the conditional mean waiting time with `k` customers ahead
in queue (`k + 1` phases). -/
theorem integral_id_hypoexponentialMeasure_erlangAPhaseRate {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (k : ℕ) :
    ∫ x, x ∂TauCeti.Probability.hypoexponentialMeasure
        (erlangAPhaseRate mu theta c (n := k + 1)) =
      (Real.digamma (mu * (c : ℝ) / theta + (k : ℝ) + 1) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta := by
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
    integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat hmu hθ hc (k + 1)

/-- Variance of the `n`-phase Erlang-A hypoexponential waiting law as a finite sum of squared
reciprocal phase rates. -/
theorem variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 ≤ theta) (hc : 0 < c) (n : ℕ) :
    Var[id; TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n))] =
      ∑ j ∈ Finset.range n, 1 / (mu * (c : ℝ) + theta * (j : ℝ)) ^ 2 := by
  rw [TauCeti.Probability.variance_id_hypoexponentialMeasure (erlangAPhaseRate_pos hmu hθ hc)]
  simp only [erlangAPhaseRate_apply, one_div]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((mu * (c : ℝ) + theta * (j : ℝ)) ^ 2)⁻¹) n

/-- Exact trigamma formula for the variance of the `n`-phase Erlang-A hypoexponential law. -/
theorem variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (n : ℕ) :
    Var[id; TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n))] =
      (Real.polygamma 1 (mu * (c : ℝ) / theta) -
        Real.polygamma 1 (mu * (c : ℝ) / theta + (n : ℝ))) / theta ^ 2 := by
  rw [variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum hmu hθ.le hc n]
  set x : ℝ := mu * (c : ℝ) / theta
  have hx : 0 < x := div_pos (mul_pos hmu (Nat.cast_pos.mpr hc)) hθ
  have hpoly := Real.polygamma_add_nat_of_pos (m := 1) le_rfl hx n
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hpoly
  have hsum : ∑ j ∈ Finset.range n, 1 / (mu * (c : ℝ) + theta * (j : ℝ)) ^ 2 =
      -(∑ j ∈ Finset.range n, (-1 : ℝ) / (x + (j : ℝ)) ^ 2) / theta ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : mu * (c : ℝ) + theta * (j : ℝ) = theta * (x + (j : ℝ)) := by
      simp only [x]; field_simp [hθ.ne']
    have hpos : 0 < x + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hxj]; field_simp [hθ.ne', hpos.ne']
  rw [hsum, show -(∑ j ∈ Finset.range n, (-1 : ℝ) / (x + (j : ℝ)) ^ 2) =
    Real.polygamma 1 x - Real.polygamma 1 (x + (n : ℝ)) by linarith]

/-- Conditional waiting-time variance for `k` waiting customers ahead (`n = k + 1` phases) as a
finite sum of squared reciprocal phase rates. -/
theorem variance_id_hypoexponentialMeasure_erlangAPhaseRate_eq_sum {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (k : ℕ) :
    Var[id; TauCeti.Probability.hypoexponentialMeasure
        (erlangAPhaseRate mu theta c (n := k + 1))] =
      ∑ j ∈ Finset.range (k + 1), 1 / (mu * (c : ℝ) + theta * (j : ℝ)) ^ 2 :=
  variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat_eq_sum hmu hθ.le hc (k + 1)

/-- Closed-form trigamma formula for the conditional waiting-time variance with `k` customers
ahead in queue (`k + 1` phases). -/
theorem variance_id_hypoexponentialMeasure_erlangAPhaseRate {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (k : ℕ) :
    Var[id; TauCeti.Probability.hypoexponentialMeasure
        (erlangAPhaseRate mu theta c (n := k + 1))] =
      (Real.polygamma 1 (mu * (c : ℝ) / theta) -
        Real.polygamma 1 (mu * (c : ℝ) / theta + (k : ℝ) + 1)) / theta ^ 2 := by
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
    variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat hmu hθ hc (k + 1)

/-- Exact mean and variance of a random variable sum `W_k = ∑ j : Fin (k + 1), Y j` of
independent exponential phase durations on an arbitrary probability space. -/
theorem integral_and_variance_sum_erlangAPhaseRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mu theta : ℝ} {c k : ℕ} (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c)
    {Y : Fin (k + 1) → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ j : Fin (k + 1), HasLaw (Y j) (expMeasure (erlangAPhaseRate mu theta c j)) P) :
    (∫ ω, (∑ j : Fin (k + 1), Y j ω) ∂P =
        (Real.digamma (mu * (c : ℝ) / theta + (k : ℝ) + 1) -
          Real.digamma (mu * (c : ℝ) / theta)) / theta) ∧
      (Var[fun ω ↦ ∑ j : Fin (k + 1), Y j ω; P] =
        (Real.polygamma 1 (mu * (c : ℝ) / theta) -
          Real.polygamma 1 (mu * (c : ℝ) / theta + (k : ℝ) + 1)) / theta ^ 2) := by
  have hlaw := hasLaw_sum_erlangAPhaseRate hindep hY
  exact ⟨(hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
    (integral_id_hypoexponentialMeasure_erlangAPhaseRate hmu hθ hc k),
    by rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
      variance_id_hypoexponentialMeasure_erlangAPhaseRate hmu hθ hc k]⟩

end HypoexponentialWait

/-! ### 2. Conditional waiting-time Markov kernel, mixture moments, and source counterexamples -/

section CondWaitKernel

/-- Conditional virtual waiting-time kernel `ℕ → Measure ℝ` for an Erlang-A queue with `c`
servers, service rate `mu`, and abandonment rate `theta`: `Measure.dirac 0` when `q < c` and
the `(q - c + 1)`-phase hypoexponential law when `c ≤ q`. -/
noncomputable def erlangACondWaitKernel (mu theta : ℝ) (c : ℕ) :
    ProbabilityTheory.Kernel ℕ ℝ where
  toFun q :=
    if c ≤ q then
      TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := q - c + 1))
    else Measure.dirac 0
  measurable' := Measurable.of_discrete
/-- Unapplied coercion formula for `erlangACondWaitKernel`. -/
theorem erlangACondWaitKernel_def (mu theta : ℝ) (c : ℕ) :
    ⇑(erlangACondWaitKernel mu theta c) = fun q : ℕ ↦
      if c ≤ q then
        TauCeti.Probability.hypoexponentialMeasure
          (erlangAPhaseRate mu theta c (n := q - c + 1))
      else Measure.dirac 0 := by rfl
/-- Evaluation formula for `erlangACondWaitKernel`. -/
@[simp] theorem erlangACondWaitKernel_apply (mu theta : ℝ) (c q : ℕ) :
    erlangACondWaitKernel mu theta c q =
      if c ≤ q then
        TauCeti.Probability.hypoexponentialMeasure
          (erlangAPhaseRate mu theta c (n := q - c + 1))
      else Measure.dirac 0 := by rfl

private lemma hypoexponentialMeasure_erlangAPhaseRate_congr (mu theta : ℝ) (c : ℕ)
    {n m : ℕ} (h : n = m) :
    TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := n)) =
      TauCeti.Probability.hypoexponentialMeasure (erlangAPhaseRate mu theta c (n := m)) := by
  subst h; rfl

/-- Unified representation of `erlangACondWaitKernel mu theta c q` for all `q : ℕ` as the
`(q + 1 - c)`-phase hypoexponential measure (`0` phases give `Measure.dirac 0` when `q < c`). -/
theorem erlangACondWaitKernel_eq_hypoexponentialMeasure (mu theta : ℝ) (c q : ℕ) :
    erlangACondWaitKernel mu theta c q =
      TauCeti.Probability.hypoexponentialMeasure
        (erlangAPhaseRate mu theta c (n := q + 1 - c)) := by
  simp only [erlangACondWaitKernel_apply]
  split_ifs with hq
  · exact hypoexponentialMeasure_erlangAPhaseRate_congr mu theta c (by omega)
  · rw [hypoexponentialMeasure_erlangAPhaseRate_congr mu theta c
      (show q + 1 - c = 0 by omega), TauCeti.Probability.hypoexponentialMeasure_of_isEmpty]

/-- `erlangACondWaitKernel mu theta c` is a Markov kernel when `0 < mu`, `0 ≤ theta`, `0 < c`. -/
theorem isMarkovKernel_erlangACondWaitKernel {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) : IsMarkovKernel (erlangACondWaitKernel mu theta c) :=
  ⟨fun q ↦ by
    rw [erlangACondWaitKernel_eq_hypoexponentialMeasure]
    exact TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (erlangAPhaseRate_pos hmu hθ hc)⟩

/-- Exact conditional mean waiting time under `erlangACondWaitKernel` for every `q : ℕ`. -/
theorem integral_id_erlangACondWaitKernel {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) (q : ℕ) :
    ∫ w, w ∂erlangACondWaitKernel mu theta c q =
      (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta := by
  rw [erlangACondWaitKernel_eq_hypoexponentialMeasure]
  exact integral_id_hypoexponentialMeasure_erlangAPhaseRate_nat hmu hθ hc (q + 1 - c)

/-- Exact conditional waiting-time variance under `erlangACondWaitKernel` for every `q : ℕ`. -/
theorem variance_id_erlangACondWaitKernel {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) (q : ℕ) :
    Var[id; erlangACondWaitKernel mu theta c q] =
      (Real.polygamma 1 (mu * (c : ℝ) / theta) -
        Real.polygamma 1 (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ))) / theta ^ 2 := by
  rw [erlangACondWaitKernel_eq_hypoexponentialMeasure]
  exact variance_id_hypoexponentialMeasure_erlangAPhaseRate_nat hmu hθ hc (q + 1 - c)

/-- Joint `(Q, W)` distribution on `ℕ × ℝ` formed by mixing `(Measure.dirac q).prod
(erlangACondWaitKernel mu theta c q)` against a queue-length distribution `μQ : Measure ℕ`. -/
noncomputable def erlangAJointQueueWaitMeasure (mu theta : ℝ) (c : ℕ)
    (μQ : Measure ℕ) : Measure (ℕ × ℝ) :=
  μQ.bind fun q ↦ (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)
/-- Definitional expansion of `erlangAJointQueueWaitMeasure`. -/
theorem erlangAJointQueueWaitMeasure_def (mu theta : ℝ) (c : ℕ) (μQ : Measure ℕ) :
    erlangAJointQueueWaitMeasure mu theta c μQ =
      μQ.bind fun q ↦ (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q) := by rfl
/-- Evaluation formula for `erlangAJointQueueWaitMeasure` on measurable sets. -/
@[simp] theorem erlangAJointQueueWaitMeasure_apply (mu theta : ℝ) (c : ℕ) (μQ : Measure ℕ)
    {s : Set (ℕ × ℝ)} (hs : MeasurableSet s) :
    erlangAJointQueueWaitMeasure mu theta c μQ s =
      ∫⁻ q, ((Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)) s ∂μQ :=
  Measure.bind_apply hs Measurable.of_discrete.aemeasurable

/-- `erlangAJointQueueWaitMeasure` is a probability measure whenever `μQ` is a probability
measure and `0 < mu`, `0 ≤ theta`, `0 < c`. -/
theorem isProbabilityMeasure_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ}
    (hmu : 0 < mu) (hθ : 0 ≤ theta) (hc : 0 < c) (μQ : Measure ℕ) [IsProbabilityMeasure μQ] :
    IsProbabilityMeasure (erlangAJointQueueWaitMeasure mu theta c μQ) := by
  have hmk := isMarkovKernel_erlangACondWaitKernel hmu hθ hc
  rw [erlangAJointQueueWaitMeasure_def]
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun q ↦ by have := hmk.isProbabilityMeasure q; infer_instance)

private lemma memLp_id_erlangACondWaitKernel (mu theta : ℝ) (c q : ℕ) :
    MemLp id 2 (erlangACondWaitKernel mu theta c q) := by
  rw [erlangACondWaitKernel_eq_hypoexponentialMeasure]
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_pow_hypoexponentialMeasure _ 2)

private lemma map_snd_dirac_prod_condWait {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) (q : ℕ) :
    ((Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)).map Prod.snd =
      erlangACondWaitKernel mu theta c q := by
  have := (isMarkovKernel_erlangACondWaitKernel hmu hθ hc).isProbabilityMeasure q
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_fst_dirac_prod_condWait {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) (q : ℕ) :
    ((Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)).map Prod.fst =
      Measure.dirac q := by
  have := (isMarkovKernel_erlangACondWaitKernel hmu hθ hc).isProbabilityMeasure q
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma integral_snd_dirac_prod_condWait {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) (q : ℕ) :
    ∫ p, p.2 ∂(Measure.dirac q).prod (erlangACondWaitKernel mu theta c q) =
      (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta := by
  have hint := integral_map (μ := (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q))
    measurable_snd.aemeasurable measurable_id.aestronglyMeasurable
  rw [map_snd_dirac_prod_condWait hmu hθ.le hc q] at hint
  exact hint.symm.trans (integral_id_erlangACondWaitKernel hmu hθ hc q)

private lemma integral_sq_erlangACondWaitKernel_le {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) (q : ℕ) :
    ∫ w, w ^ 2 ∂erlangACondWaitKernel mu theta c q ≤
      ((q : ℝ) + 1) / (mu * (c : ℝ)) ^ 2 + (((q : ℝ) + 1) / (mu * (c : ℝ))) ^ 2 := by
  have := (isMarkovKernel_erlangACondWaitKernel hmu hθ hc).isProbabilityMeasure q
  have hv := variance_eq_sub (memLp_id_erlangACondWaitKernel mu theta c q)
  simp only [Pi.pow_apply, id_eq] at hv
  have hmc : 0 < mu * (c : ℝ) := mul_pos hmu (Nat.cast_pos.mpr hc)
  have hmean_nonneg : 0 ≤ ∫ w, w ∂erlangACondWaitKernel mu theta c q := by
    rw [erlangACondWaitKernel_eq_hypoexponentialMeasure,
      TauCeti.Probability.integral_id_hypoexponentialMeasure (erlangAPhaseRate_pos hmu hθ hc)]
    exact Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (erlangAPhaseRate_pos hmu hθ hc j).le
  have hmean_le : ∫ w, w ∂erlangACondWaitKernel mu theta c q ≤ ((q : ℝ) + 1) / (mu * (c : ℝ)) := by
    rw [erlangACondWaitKernel_eq_hypoexponentialMeasure,
      TauCeti.Probability.integral_id_hypoexponentialMeasure (erlangAPhaseRate_pos hmu hθ hc)]
    calc ∑ j : Fin (q + 1 - c), (erlangAPhaseRate mu theta c j)⁻¹
        ≤ ∑ _ : Fin (q + 1 - c), (mu * (c : ℝ))⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ inv_anti₀ hmc (mul_le_erlangAPhaseRate hθ j)
      _ = ((q + 1 - c : ℕ) : ℝ) / (mu * (c : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ ((q : ℝ) + 1) / (mu * (c : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (q + 1) c) hmc.le
  have hvar_le : Var[id; erlangACondWaitKernel mu theta c q] ≤
      ((q : ℝ) + 1) / (mu * (c : ℝ)) ^ 2 := by
    rw [erlangACondWaitKernel_eq_hypoexponentialMeasure,
      TauCeti.Probability.variance_id_hypoexponentialMeasure (erlangAPhaseRate_pos hmu hθ hc)]
    calc ∑ j : Fin (q + 1 - c), ((erlangAPhaseRate mu theta c j) ^ 2)⁻¹
        ≤ ∑ _ : Fin (q + 1 - c), ((mu * (c : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ inv_anti₀ (sq_pos_of_pos hmc)
            (pow_le_pow_left₀ hmc.le (mul_le_erlangAPhaseRate hθ j) 2)
      _ = ((q + 1 - c : ℕ) : ℝ) / (mu * (c : ℝ)) ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ ((q : ℝ) + 1) / (mu * (c : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (q + 1) c) (sq_nonneg _)
  linarith [pow_le_pow_left₀ hmean_nonneg hmean_le 2]

/-- Square-integrability of the waiting-time coordinate `Prod.snd` under
`erlangAJointQueueWaitMeasure` whenever the queue length has finite second moment. -/
theorem memLp_snd_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) {μQ : Measure ℕ} [IsProbabilityMeasure μQ]
    (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    MemLp Prod.snd 2 (erlangAJointQueueWaitMeasure mu theta c μQ) := by
  rw [erlangAJointQueueWaitMeasure_def]
  refine (Measure.memLp_two_bind_iff Measurable.of_discrete
    measurable_snd.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun q ↦ ?_, ?_⟩
  · exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by
        rw [map_snd_dirac_prod_condWait hmu hθ hc q]
        exact memLp_id_erlangACondWaitKernel mu theta c q)
  · have hqp1 : MemLp (fun q : ℕ ↦ (q : ℝ) + 1) 2 μQ := hQ.add (memLp_const 1)
    have hdom : Integrable (fun q : ℕ ↦
        ((q : ℝ) + 1) / (mu * (c : ℝ)) ^ 2 + (((q : ℝ) + 1) / (mu * (c : ℝ))) ^ 2) μQ :=
      ((hqp1.integrable one_le_two).div_const _).add (by
        simpa [div_eq_inv_mul] using (hqp1.const_mul (mu * (c : ℝ))⁻¹).integrable_sq)
    refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have heq : ∫ p, ‖p.2‖ ^ 2 ∂(Measure.dirac q).prod (erlangACondWaitKernel mu theta c q) =
        ∫ w, w ^ 2 ∂erlangACondWaitKernel mu theta c q := by
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hint := integral_map (μ := (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q))
        measurable_snd.aemeasurable (by fun_prop : AEStronglyMeasurable (fun w : ℝ ↦ w ^ 2) _)
      rw [map_snd_dirac_prod_condWait hmu hθ hc q] at hint; exact hint.symm
    exact heq.trans_le (integral_sq_erlangACondWaitKernel_le hmu hθ hc q)

/-- Square-integrability of the queue-length coordinate `fun p ↦ (p.1 : ℝ)` under
`erlangAJointQueueWaitMeasure` whenever `μQ` has finite second moment. -/
theorem memLp_fst_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 ≤ theta) (hc : 0 < c) {μQ : Measure ℕ} (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    MemLp (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) 2 (erlangAJointQueueWaitMeasure mu theta c μQ) := by
  have hmap : (erlangAJointQueueWaitMeasure mu theta c μQ).map Prod.fst = μQ := by
    rw [erlangAJointQueueWaitMeasure_def, Measure.map_bind Measurable.of_discrete.aemeasurable
      measurable_fst.aemeasurable]
    simp_rw [map_fst_dirac_prod_condWait hmu hθ hc]; exact Measure.bind_dirac
  exact (memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable
    measurable_fst.aemeasurable).mp (hmap.symm ▸ hQ)

/-- Square-integrability of `q ↦ digamma (mu * c / theta + (q + 1 - c : ℕ))` under `μQ`
whenever `μQ` has finite second moment. -/
theorem memLp_digamma_queue_shift {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) {μQ : Measure ℕ} [IsProbabilityMeasure μQ]
    (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    MemLp (fun q : ℕ ↦ Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ))) 2 μQ := by
  have hmk := isMarkovKernel_erlangACondWaitKernel hmu hθ.le hc
  have hsnd := memLp_snd_erlangAJointQueueWaitMeasure hmu hθ.le hc hQ
  rw [erlangAJointQueueWaitMeasure_def] at hsnd
  have hm := TauCeti.Probability.memLp_integral_bind Measurable.of_discrete
    (Eventually.of_forall fun q ↦ by have := hmk.isProbabilityMeasure q; infer_instance) hsnd
  simp_rw [integral_snd_dirac_prod_condWait hmu hθ hc] at hm
  exact ((hm.const_mul theta).add (memLp_const (Real.digamma (mu * (c : ℝ) / theta)))).ae_eq
    (Eventually.of_forall fun q ↦ by simp only [Pi.add_apply]; field_simp [hθ.ne']; ring)

private lemma integrable_polygamma_one_nat_shift {x : ℝ} (hx : 0 < x) (f : ℕ → ℕ)
    (μQ : Measure ℕ) [IsFiniteMeasure μQ] :
    Integrable (fun q : ℕ ↦ Real.polygamma 1 (x + (f q : ℝ))) μQ := by
  refine (integrable_const (Real.polygamma 1 x)).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  have hpos : 0 < Real.polygamma 1 (x + (f q : ℝ)) := by
    simpa using Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl
      (by linarith [Nat.cast_nonneg (α := ℝ) (f q)])
  have hp := Real.polygamma_add_nat_of_pos (m := 1) le_rfl hx (f q)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hp
  have hsum_nonpos : ∑ k ∈ Finset.range (f q), (-1 : ℝ) / (x + (k : ℝ)) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  rw [Real.norm_of_nonneg hpos.le]; linarith

/-- Exact unconditional mean waiting time via the law of total expectation, repairing the
off-by-one shift from `(Q - c)^+` to `(Q + 1 - c : ℕ)`. -/
theorem integral_snd_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) {μQ : Measure ℕ} [IsProbabilityMeasure μQ]
    (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    ∫ p, p.2 ∂erlangAJointQueueWaitMeasure mu theta c μQ =
      ((∫ q, Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) ∂μQ) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta := by
  have := isProbabilityMeasure_erlangAJointQueueWaitMeasure hmu hθ.le hc μQ
  have hint := (memLp_snd_erlangAJointQueueWaitMeasure hmu hθ.le hc hQ).integrable one_le_two
  rw [erlangAJointQueueWaitMeasure_def] at hint ⊢
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [integral_snd_dirac_prod_condWait hmu hθ hc, integral_div]
  congr 1
  rw [integral_sub ((memLp_digamma_queue_shift hmu hθ hc hQ).integrable one_le_two)
    (integrable_const _)]
  simp

/-- Exact unconditional waiting-time variance via the law of total variance, repairing the
off-by-one shift from `(Q - c)^+` to `(Q + 1 - c : ℕ)`. -/
theorem variance_snd_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) {μQ : Measure ℕ} [IsProbabilityMeasure μQ]
    (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    Var[Prod.snd; erlangAJointQueueWaitMeasure mu theta c μQ] =
      (Real.polygamma 1 (mu * (c : ℝ) / theta) -
          ∫ q, Real.polygamma 1 (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) ∂μQ) /
        theta ^ 2 +
      Var[fun q : ℕ ↦
        Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)); μQ] / theta ^ 2 := by
  have hmk := isMarkovKernel_erlangACondWaitKernel hmu hθ.le hc
  have hsnd := memLp_snd_erlangAJointQueueWaitMeasure hmu hθ.le hc hQ
  rw [erlangAJointQueueWaitMeasure_def] at hsnd ⊢
  rw [TauCeti.Probability.variance_bind Measurable.of_discrete
    (Eventually.of_forall fun q ↦ by have := hmk.isProbabilityMeasure q; infer_instance) hsnd]
  have hvar_slice (q : ℕ) :
      Var[Prod.snd; (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)] =
        (Real.polygamma 1 (mu * (c : ℝ) / theta) -
          Real.polygamma 1 (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ))) / theta ^ 2 := by
    rw [← variance_id_map measurable_snd.aemeasurable,
      map_snd_dirac_prod_condWait hmu hθ.le hc q, variance_id_erlangACondWaitKernel hmu hθ hc q]
  simp_rw [hvar_slice, integral_snd_dirac_prod_condWait hmu hθ hc]
  congr 1
  · rw [integral_div]; congr 1
    rw [integral_sub (integrable_const _) (integrable_polygamma_one_nat_shift
      (div_pos (mul_pos hmu (Nat.cast_pos.mpr hc)) hθ) (fun q ↦ q + 1 - c) μQ)]
    simp
  · rw [show (fun q : ℕ ↦
        (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
          Real.digamma (mu * (c : ℝ) / theta)) / theta) =
        fun q : ℕ ↦ (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
          Real.digamma (mu * (c : ℝ) / theta)) * theta⁻¹ by ext q; rw [div_eq_mul_inv]]
    rw [variance_mul_const, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
      inv_pow, ← div_eq_mul_inv]

/-- Exact covariance between virtual waiting time and queue length via the law of total
covariance, repairing both the `(Q + 1 - c : ℕ)` shift and the `1 / theta` prefactor. -/
theorem covariance_snd_fst_erlangAJointQueueWaitMeasure {mu theta : ℝ} {c : ℕ} (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) {μQ : Measure ℕ} [IsProbabilityMeasure μQ]
    (hQ : MemLp (fun q : ℕ ↦ (q : ℝ)) 2 μQ) :
    cov[Prod.snd, fun p : ℕ × ℝ ↦ (p.1 : ℝ);
        erlangAJointQueueWaitMeasure mu theta c μQ] =
      cov[fun q : ℕ ↦ Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)),
        fun q : ℕ ↦ (q : ℝ); μQ] / theta := by
  have hmk := isMarkovKernel_erlangACondWaitKernel hmu hθ.le hc
  have hsnd := memLp_snd_erlangAJointQueueWaitMeasure hmu hθ.le hc hQ
  have hfst := memLp_fst_erlangAJointQueueWaitMeasure hmu hθ.le hc hQ
  rw [erlangAJointQueueWaitMeasure_def] at hsnd hfst ⊢
  rw [TauCeti.Probability.covariance_bind Measurable.of_discrete
    (Eventually.of_forall fun q ↦ by have := hmk.isProbabilityMeasure q; infer_instance) hsnd hfst]
  have hcov_slice (q : ℕ) :
      cov[Prod.snd, fun p : ℕ × ℝ ↦ (p.1 : ℝ);
          (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q)] = 0 := by
    have := hmk.isProbabilityMeasure q
    rw [covariance_comm]
    exact covariance_fst_snd_prod (X := fun n : ℕ ↦ (n : ℝ)) (Y := id)
      ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
        (integrable_dirac (by simp))) (memLp_id_erlangACondWaitKernel mu theta c q)
  have hmean_fst (q : ℕ) :
      ∫ p : ℕ × ℝ, (p.1 : ℝ) ∂(Measure.dirac q).prod (erlangACondWaitKernel mu theta c q) =
        (q : ℝ) := by
    have hint := integral_map (μ := (Measure.dirac q).prod (erlangACondWaitKernel mu theta c q))
      measurable_fst.aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable
    rw [map_fst_dirac_prod_condWait hmu hθ.le hc q] at hint
    exact hint.symm.trans (integral_dirac _ q)
  simp_rw [hcov_slice, integral_zero, zero_add,
    integral_snd_dirac_prod_condWait hmu hθ hc, hmean_fst]
  rw [show (fun q : ℕ ↦
      (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta) =
      fun q : ℕ ↦ (Real.digamma (mu * (c : ℝ) / theta + ((q + 1 - c : ℕ) : ℝ)) -
        Real.digamma (mu * (c : ℝ) / theta)) * theta⁻¹ by ext q; rw [div_eq_mul_inv]]
  rw [covariance_mul_const_left,
    covariance_sub_const_left ((memLp_digamma_queue_shift hmu hθ hc hQ).integrable one_le_two),
    ← div_eq_mul_inv]

private lemma memLp_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun q : ℕ ↦ (q : ℝ)) 2 (poissonMeasure r) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)

private lemma memLp_of_linear_growth_poissonMeasure (r : ℝ≥0) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ q : ℕ, |f q| ≤ C * ((q : ℝ) + 1)) : MemLp f 2 (poissonMeasure r) :=
  (((memLp_natCast_poissonMeasure r).add (memLp_const 1)).const_mul C).mono'
    Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hf q)

/-- Poisson Stein-type covariance identity: for any linearly bounded `f : ℕ → ℝ`,
`cov[f, Nat.cast; poissonMeasure r] = r * ∫ q, (f (q + 1) - f q) ∂poissonMeasure r`. -/
theorem covariance_natCast_poissonMeasure (r : ℝ≥0) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ q : ℕ, |f q| ≤ C * ((q : ℝ) + 1)) :
    cov[f, fun q : ℕ ↦ (q : ℝ); poissonMeasure r] =
      (r : ℝ) * ∫ q, (f (q + 1) - f q) ∂poissonMeasure r := by
  have hf2 : MemLp f 2 (poissonMeasure r) := memLp_of_linear_growth_poissonMeasure r hf
  have hfs2 : MemLp (fun q : ℕ ↦ f (q + 1)) 2 (poissonMeasure r) := by
    have hC0 : 0 ≤ C := by
      have h0 := hf 0; simp only [Nat.cast_zero, zero_add, mul_one] at h0
      exact (abs_nonneg _).trans h0
    refine memLp_of_linear_growth_poissonMeasure r (C := 2 * C) fun q ↦ ?_
    calc |f (q + 1)| ≤ C * (((q + 1 : ℕ) : ℝ) + 1) := hf (q + 1)
      _ ≤ 2 * C * ((q : ℝ) + 1) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hQ2 := memLp_natCast_poissonMeasure r
  rw [covariance_eq_sub hf2 hQ2, TauCeti.Probability.integral_natCast_poissonMeasure r]
  have hsum : Summable (fun q : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ q / (Nat.factorial q : ℝ) * (f q * (q : ℝ))) :=
    Summable.of_norm ((integrable_poissonMeasure_iff.mp (hf2.integrable_mul hQ2)).congr fun q ↦ by
      have hw : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ q / (Nat.factorial q : ℝ) := by positivity
      simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hw])
  have hstein : ∫ q, (f * fun q : ℕ ↦ (q : ℝ)) q ∂poissonMeasure r =
      (r : ℝ) * ∫ q, f (q + 1) ∂poissonMeasure r := by
    simp only [Pi.mul_apply]
    rw [integral_poissonMeasure, integral_poissonMeasure]
    simp only [smul_eq_mul]
    rw [hsum.tsum_eq_zero_add, Nat.cast_zero, mul_zero, mul_zero, zero_add, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hqf : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; field_simp [hq1, hqf]
  rw [hstein, integral_sub (hfs2.integrable one_le_two) (hf2.integrable one_le_two)]; ring

private lemma digamma_add_nat_linear_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |Real.digamma (x + (n : ℝ))| ≤ |Real.digamma x| + (n : ℝ) / x := by
  rw [Real.digamma_apply_add_nat
    (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m] : ∀ m : ℕ, x ≠ -(m : ℝ)) n]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ :=
    Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsum_le : ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ ≤ (n : ℝ) / x := by
    calc ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹
        ≤ ∑ _ ∈ Finset.range n, x⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ inv_anti₀ hx (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = (n : ℝ) / x := by simp [div_eq_mul_inv]
  linarith [abs_add_le (Real.digamma x) (∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹),
    abs_of_nonneg hsum_nonneg]

private lemma singleton_mul_le_integral_nat {μ : Measure ℕ} {g : ℕ → ℝ}
    (hg_int : Integrable g μ) (hg_nonneg : ∀ q : ℕ, 0 ≤ g q) (a : ℕ) :
    μ.real {a} * g a ≤ ∫ q, g q ∂μ :=
  (by rw [integral_singleton, smul_eq_mul] :
      μ.real {a} * g a = ∫ q in ({a} : Set ℕ), g q ∂μ).trans_le
    (setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg))

/-- For every positive Poisson arrival/queue rate `0 < r` and positive Erlang-A parameters
`0 < mu`, `0 < theta`, `0 < c`, the literal `(Q - c)^+` mean waiting-time formula is strictly
smaller than the true unconditional mean waiting time. -/
theorem literal_mean_wait_lt_true_on_poissonMeasure {mu theta : ℝ} {c : ℕ} {r : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (hr : 0 < r) :
    ((∫ q, Real.digamma (mu * (c : ℝ) / theta + ((q - c : ℕ) : ℝ)) ∂poissonMeasure r) -
        Real.digamma (mu * (c : ℝ) / theta)) / theta <
      ∫ p, p.2 ∂erlangAJointQueueWaitMeasure mu theta c (poissonMeasure r) := by
  have hQ := memLp_natCast_poissonMeasure r
  rw [integral_snd_erlangAJointQueueWaitMeasure hmu hθ hc hQ]
  refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) hθ
  set x : ℝ := mu * (c : ℝ) / theta
  have hx : 0 < x := div_pos (mul_pos hmu (Nat.cast_pos.mpr hc)) hθ
  have hint_lit : Integrable (fun q : ℕ ↦ Real.digamma (x + ((q - c : ℕ) : ℝ)))
      (poissonMeasure r) :=
    (memLp_of_linear_growth_poissonMeasure r (C := |Real.digamma x| + x⁻¹) fun q ↦ by
      have hsub : ((q - c : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q c
      have hb := digamma_add_nat_linear_bound hx (q - c)
      rw [div_eq_mul_inv] at hb
      nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg (Real.digamma x),
        inv_nonneg.mpr hx.le]).integrable one_le_two
  have hint_true : Integrable (fun q : ℕ ↦ Real.digamma (x + ((q + 1 - c : ℕ) : ℝ)))
      (poissonMeasure r) := (memLp_digamma_queue_shift hmu hθ hc hQ).integrable one_le_two
  rw [← sub_pos, ← integral_sub hint_true hint_lit]
  have hdiff_nonneg (q : ℕ) :
      0 ≤ Real.digamma (x + ((q + 1 - c : ℕ) : ℝ)) -
        Real.digamma (x + ((q - c : ℕ) : ℝ)) := by
    by_cases hcq : c ≤ q
    · have hne : ∀ m : ℕ, x + ((q - c : ℕ) : ℝ) ≠ -(m : ℝ) := fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) (q - c), Nat.cast_nonneg (α := ℝ) m]
      rw [show q + 1 - c = (q - c) + 1 by omega, Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.digamma_apply_add_one hne]
      linarith [one_div_pos.mpr (show 0 < x + ((q - c : ℕ) : ℝ) by
        linarith [Nat.cast_nonneg (α := ℝ) (q - c)])]
    · simp [show q + 1 - c = 0 by omega, show q - c = 0 by omega]
  have hdiff_at_c :
      Real.digamma (x + ((c + 1 - c : ℕ) : ℝ)) -
        Real.digamma (x + ((c - c : ℕ) : ℝ)) = 1 / x := by
    rw [show c + 1 - c = 1 by omega, Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero,
      Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
    ring
  have hle := singleton_mul_le_integral_nat (g := fun q : ℕ ↦
    Real.digamma (x + ((q + 1 - c : ℕ) : ℝ)) - Real.digamma (x + ((q - c : ℕ) : ℝ)))
    (hint_true.sub hint_lit) hdiff_nonneg c
  rw [hdiff_at_c] at hle
  linarith [mul_pos (poissonMeasure_real_singleton_pos c hr) (one_div_pos.mpr hx)]

/-- Genuine non-degenerate counterexample at `c = 1, mu = 1, theta = 1 / 2, μQ =
poissonMeasure (1 / 2)` (`Var[Q] = 1 / 2 > 0`, full support on `ℕ`) showing that all three
literal `(Q - c)^+` / unscaled formulas (mean, variance, and covariance) fail simultaneously. -/
theorem erlangACondWait_literal_formulas_counterexample :
    let c : ℕ := 1
    let mu : ℝ := 1
    let theta : ℝ := 1 / 2
    let r : ℝ≥0 := 1 / 2
    let μQ : Measure ℕ := poissonMeasure r
    let μQW : Measure (ℕ × ℝ) := erlangAJointQueueWaitMeasure mu theta c μQ
    Var[fun q : ℕ ↦ (q : ℝ); μQ] = 1 / 2 ∧
      (((∫ q, Real.digamma (mu * (c : ℝ) / theta + ((q - c : ℕ) : ℝ)) ∂μQ) -
          Real.digamma (mu * (c : ℝ) / theta)) / theta <
        ∫ p, p.2 ∂μQW) ∧
      ((Real.polygamma 1 (mu * (c : ℝ) / theta) -
            ∫ q, Real.polygamma 1 (mu * (c : ℝ) / theta + ((q - c : ℕ) : ℝ)) ∂μQ) /
          theta ^ 2 +
        Var[fun q : ℕ ↦
          Real.digamma (mu * (c : ℝ) / theta + ((q - c : ℕ) : ℝ)); μQ] / theta ^ 2 <
        Var[Prod.snd; μQW]) ∧
      (cov[fun q : ℕ ↦ Real.digamma (mu * (c : ℝ) / theta + ((q - c : ℕ) : ℝ)),
          fun q : ℕ ↦ (q : ℝ); μQ] <
        cov[Prod.snd, fun p : ℕ × ℝ ↦ (p.1 : ℝ); μQW]) := by
  intro c mu theta r μQ μQW
  have hmu : 0 < mu := by norm_num [mu]
  have hθ : 0 < theta := by norm_num [theta]
  have hc : 0 < c := by decide
  have hr : 0 < r := by norm_num [r]
  have hx_eq : mu * (c : ℝ) / theta = 2 := by norm_num [mu, theta, c]
  have hQ := memLp_natCast_poissonMeasure r
  refine ⟨by rw [TauCeti.Probability.variance_natCast_poissonMeasure r]; norm_num [r],
    literal_mean_wait_lt_true_on_poissonMeasure hmu hθ hc hr, ?_, ?_⟩
  · rw [show μQW = erlangAJointQueueWaitMeasure mu theta c μQ from rfl,
      variance_snd_erlangAJointQueueWaitMeasure hmu hθ hc hQ]
    simp only [hx_eq]
    simp_rw [show ∀ q : ℕ, q + 1 - c = q from fun _ ↦ by omega]
    have hpoly_int_true :=
      integrable_polygamma_one_nat_shift (by norm_num : (0 : ℝ) < 2) (fun q ↦ q) μQ
    have hpoly_int_lit :=
      integrable_polygamma_one_nat_shift (by norm_num : (0 : ℝ) < 2) (fun q ↦ q - c) μQ
    have hterm1 : (r : ℝ) * Real.exp (-(r : ℝ)) ≤
        ((Real.polygamma 1 2 - ∫ q, Real.polygamma 1 (2 + (q : ℝ)) ∂μQ) / theta ^ 2) -
          ((Real.polygamma 1 2 - ∫ q, Real.polygamma 1 (2 + ((q - c : ℕ) : ℝ)) ∂μQ) /
            theta ^ 2) := by
      rw [← sub_div, sub_sub_sub_cancel_left, ← integral_sub hpoly_int_lit hpoly_int_true]
      have hnonneg (q : ℕ) : 0 ≤ Real.polygamma 1 (2 + ((q - c : ℕ) : ℝ)) -
          Real.polygamma 1 (2 + (q : ℝ)) := by
        cases q with
        | zero => simp [c]
        | succ m =>
          have hp := Real.polygamma_add_one_of_pos (m := 1) le_rfl
            (by linarith [Nat.cast_nonneg (α := ℝ) m] : (0 : ℝ) < 2 + (m : ℝ))
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hp
          rw [show (m + 1) - c = m by omega,
            show (2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (2 + (m : ℝ)) + 1 by push_cast; ring, hp]
          linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ^ 1 ≤ 0)
            (sq_nonneg (2 + (m : ℝ)))]
      have hat1 : Real.polygamma 1 (2 + ((1 - c : ℕ) : ℝ)) -
          Real.polygamma 1 (2 + ((1 : ℕ) : ℝ)) = 1 / 4 := by
        have hp := Real.polygamma_add_one_of_pos (m := 1) le_rfl (by norm_num : (0 : ℝ) < 2)
        simp only [c, Nat.sub_self, Nat.cast_zero, add_zero, Nat.cast_one]
        norm_num at hp ⊢; linarith
      have hge1 := singleton_mul_le_integral_nat (g := fun q : ℕ ↦
        Real.polygamma 1 (2 + ((q - c : ℕ) : ℝ)) - Real.polygamma 1 (2 + (q : ℝ)))
        (hpoly_int_lit.sub hpoly_int_true) hnonneg 1
      rw [hat1] at hge1
      have hsing1 : μQ.real {1} = (r : ℝ) * Real.exp (-(r : ℝ)) := by
        simp [μQ, poissonMeasure_real_singleton]; ring
      rw [show theta ^ 2 = 1 / 4 by norm_num [theta]]; linarith
    have hvar_lit_le : Var[fun q : ℕ ↦ Real.digamma (2 + ((q - c : ℕ) : ℝ)); μQ] / theta ^ 2 ≤
        (r : ℝ) ^ 2 := by
      let g : ℕ → ℝ := fun q ↦ (Real.digamma (2 + ((q - c : ℕ) : ℝ)) - Real.digamma 2) / theta
      have hvg : Var[fun q : ℕ ↦ Real.digamma (2 + ((q - c : ℕ) : ℝ)); μQ] / theta ^ 2 =
          Var[g; μQ] := by
        simp only [g, div_eq_mul_inv]
        rw [variance_mul_const, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
          inv_pow]
      rw [hvg]
      have hg_bound (q : ℕ) : g q ^ 2 ≤ (q.descFactorial 2 : ℝ) := by
        rcases q with _ | _ | m
        · simp [g, c]
        · simp [g, c]
        · have hm : (m + 2) - c = m + 1 := by omega
          have hd := Real.digamma_apply_add_nat
            (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k] : ∀ k : ℕ, (2 : ℝ) ≠ -(k : ℝ))
            (m + 1)
          have hg_eq : g (m + 2) =
              (∑ k ∈ Finset.range (m + 1), ((2 : ℝ) + (k : ℝ))⁻¹) / theta := by
            simp only [g, hm, show Real.digamma (2 + ((m + 1 : ℕ) : ℝ)) - Real.digamma 2 =
              ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) + (k : ℝ))⁻¹ by linarith]
          have hg_nonneg : 0 ≤ g (m + 2) := by
            rw [hg_eq]
            exact div_nonneg (Finset.sum_nonneg fun k _ ↦
              inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])) hθ.le
          have hg_le : g (m + 2) ≤ (m : ℝ) + 1 := by
            rw [hg_eq, show theta = 1 / 2 from rfl]
            have hsum_le : ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) + (k : ℝ))⁻¹ ≤
                ((m : ℝ) + 1) / 2 := by
              calc ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) + (k : ℝ))⁻¹
                  ≤ ∑ _ ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ :=
                    Finset.sum_le_sum fun k _ ↦ inv_anti₀ (by norm_num)
                      (by linarith [Nat.cast_nonneg (α := ℝ) k])
                _ = ((m : ℝ) + 1) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hdesc : ((m + 2).descFactorial 2 : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
            simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
          rw [hdesc]; nlinarith [Nat.cast_nonneg (α := ℝ) m, pow_le_pow_left₀ hg_nonneg hg_le 2]
      have hdesc_sum := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
      have hdesc_int : Integrable (fun q : ℕ ↦ (q.descFactorial 2 : ℝ)) μQ :=
        integrable_poissonMeasure_iff.mpr (hdesc_sum.summable.congr fun q ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)])
      calc Var[g; μQ] ≤ ∫ q, g q ^ 2 ∂μQ :=
            variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable
        _ ≤ ∫ q, (q.descFactorial 2 : ℝ) ∂μQ :=
            integral_mono (hdesc_int.mono' Measurable.of_discrete.aestronglyMeasurable
              (Eventually.of_forall fun q ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_bound q)) hdesc_int hg_bound
        _ = (r : ℝ) ^ 2 := by
            rw [integral_poissonMeasure]; simp only [smul_eq_mul]; exact hdesc_sum.tsum_eq
    have hexp_gt : (r : ℝ) ^ 2 < (r : ℝ) * Real.exp (-(r : ℝ)) := by
      have hr_val : (r : ℝ) = 1 / 2 := by norm_num [r]
      have hlt : -(r : ℝ) + 1 < Real.exp (-(r : ℝ)) :=
        Real.add_one_lt_exp (by rw [hr_val]; norm_num)
      rw [hr_val] at hlt ⊢; nlinarith
    linarith [div_nonneg (variance_nonneg (fun q : ℕ ↦ Real.digamma (2 + (q : ℝ))) μQ)
      (sq_nonneg theta)]
  · rw [show μQW = erlangAJointQueueWaitMeasure mu theta c μQ from rfl,
      covariance_snd_fst_erlangAJointQueueWaitMeasure hmu hθ hc hQ]
    simp only [hx_eq]
    simp_rw [show ∀ q : ℕ, q + 1 - c = q from fun _ ↦ by omega]
    let f₁ : ℕ → ℝ := fun q ↦ Real.digamma (2 + (q : ℝ)) / theta
    let f₀ : ℕ → ℝ := fun q ↦ Real.digamma (2 + ((q - c : ℕ) : ℝ))
    rw [show cov[fun q : ℕ ↦ Real.digamma (2 + (q : ℝ)), fun q : ℕ ↦ (q : ℝ); μQ] / theta =
      cov[f₁, fun q : ℕ ↦ (q : ℝ); μQ] by
      simp only [f₁, div_eq_mul_inv]; rw [covariance_mul_const_left]]
    have hf₁_lin : ∀ q : ℕ, |f₁ q| ≤ (2 * |Real.digamma 2| + 1) * ((q : ℝ) + 1) := fun q ↦ by
      have hb := digamma_add_nat_linear_bound (by norm_num : (0 : ℝ) < 2) q
      simp only [f₁, show theta = 1 / 2 from rfl, abs_div, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg (Real.digamma 2)]
    have hf₀_lin : ∀ q : ℕ, |f₀ q| ≤ (|Real.digamma 2| + 1) * ((q : ℝ) + 1) := fun q ↦ by
      have hb := digamma_add_nat_linear_bound (by norm_num : (0 : ℝ) < 2) (q - c)
      have hsub : ((q - c : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q c
      simp only [f₀]; nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg (Real.digamma 2)]
    rw [covariance_natCast_poissonMeasure r hf₀_lin, covariance_natCast_poissonMeasure r hf₁_lin]
    refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast hr)
    have hinc₁_int : Integrable (fun q : ℕ ↦ f₁ (q + 1) - f₁ q) μQ :=
      ((memLp_of_linear_growth_poissonMeasure r (C := 4 * |Real.digamma 2| + 2) fun q ↦ by
        have h1 := hf₁_lin (q + 1); push_cast at h1
        nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg (Real.digamma 2)]
        ).integrable one_le_two).sub
          ((memLp_of_linear_growth_poissonMeasure r hf₁_lin).integrable one_le_two)
    have hinc₀_int : Integrable (fun q : ℕ ↦ f₀ (q + 1) - f₀ q) μQ :=
      ((memLp_of_linear_growth_poissonMeasure r (C := 2 * |Real.digamma 2| + 2) fun q ↦ by
        have h0 := hf₀_lin (q + 1); push_cast at h0
        nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg (Real.digamma 2)]
        ).integrable one_le_two).sub
          ((memLp_of_linear_growth_poissonMeasure r hf₀_lin).integrable one_le_two)
    rw [← sub_pos, ← integral_sub hinc₁_int hinc₀_int]
    have hinc₁ (q : ℕ) : f₁ (q + 1) - f₁ q = 2 / (2 + (q : ℝ)) := by
      have hd := Real.digamma_apply_add_one (x := 2 + (q : ℝ))
        (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) m])
      simp only [f₁, show theta = 1 / 2 from rfl]
      rw [show (2 : ℝ) + ((q + 1 : ℕ) : ℝ) = (2 + (q : ℝ)) + 1 by push_cast; ring, hd]; ring
    have hdiff_nonneg (q : ℕ) : 0 ≤ (f₁ (q + 1) - f₁ q) - (f₀ (q + 1) - f₀ q) := by
      rw [hinc₁ q]
      cases q with
      | zero => simp [f₀, c]
      | succ m =>
        have hf0_inc : f₀ (m + 1 + 1) - f₀ (m + 1) = 1 / (2 + (m : ℝ)) := by
          have hd := Real.digamma_apply_add_one (x := 2 + (m : ℝ))
            (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k])
          simp only [f₀, show m + 1 + 1 - c = m + 1 by omega, show m + 1 - c = m by omega]
          rw [show (2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (2 + (m : ℝ)) + 1 by push_cast; ring, hd]; ring
        rw [hf0_inc, Nat.cast_add, Nat.cast_one, sub_nonneg,
          div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (by linarith [Nat.cast_nonneg (α := ℝ) m])]
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hge0 := singleton_mul_le_integral_nat (g := fun q : ℕ ↦
      (f₁ (q + 1) - f₁ q) - (f₀ (q + 1) - f₀ q))
      (hinc₁_int.sub hinc₀_int) hdiff_nonneg 0
    have hat0 : (f₁ 1 - f₁ 0) - (f₀ 1 - f₀ 0) = 1 := by rw [hinc₁ 0]; simp [f₀, c]
    rw [hat0] at hge0
    linarith [poissonMeasure_real_singleton_pos 0 hr]

end CondWaitKernel


end Papers.arxiv_2308_04684
