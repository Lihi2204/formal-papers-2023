module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Kernel.Invariance

/-!
# Steady-State Distribution and Waiting-Customer Asymptotics of the $M/M/n$ Queue

This module formalizes the continuous-time $M/M/n$ (Erlang-C) queue on `ℕ`, its birth-and-death
generator and uniformized Markov kernel, the unique stationary Erlang-C probability measure, the
steady-state moment-generating functions of idle servers and waiting customers, the unconditional
centered idle-server MGF bound, and the heavy-traffic and large-deviation asymptotics of waiting
customers from `arXiv:2306.10187v1`.

## Main declarations

- `mmnWaiting`, `mmnIdle`, `mmnCenteredIdle`, `mmnEta`: queue observables `[q - n]⁺`,
  `[n - q]⁺`, `r_n - n ε`, and scaling `1 / √(n (1 - ε))`.
- `mmnGen`, `mmnDriftOp`, `mmnKernel`, `mmnErlangWeight`, `mmnStationaryMeasure`: $M/M/n$
  generator, drift operator, uniformized Markov kernel at rate `λ + n μ`, Erlang-C weights, and
  unique stationary probability measure (`mmnStationaryMeasure_isReversible`,
  `mmnStationaryMeasure_invariant`, `isIrreducible_mmnKernel`, `mmnStationaryMeasure_unique`).
- `mmnG`, `integrableOn_mmnG_Iic`, `mmnG_integral_Iic_pos`, `mmnG_mul_sum_eq_integral_Iic`,
  `mmn_cond_mgf_idle`, `mmn_cond_mgf_waiting`, `mmn_prob_eq_n`, `mmn_prob_waiting_pos`,
  `mmn_prob_idle_pos`: auxiliary integrand `G_n`, telescoping FTC identity, conditional MGFs of
  `r_n` and `w_n`, and exact steady-state regime probabilities.
- `mmn_prob_scaled_centeredIdle_gt_eq_zero`, `mmn_mgf_centeredIdle_le`: pre-limit support cutoff
  above `√(n (1 - ε))` and unconditional two-sided MGF upper bound for `r_n - n ε`.
- `mmn_waiting_cond_mgf_tendsto`, `mmn_waiting_cond_tendstoInDistribution`,
  `mmn_waiting_cond_tail_bounds`, `mmn_waiting_large_deviation_cond`,
  `mmn_waiting_large_deviation_uncond`, `exists_mmn_counterexample_waiting_lowerbound`,
  `exists_mmn_counterexample_waiting_unlogged_ld`: heavy-traffic MGF and distributional
  convergence of `[ε_n w_n | w_n > 0]` to `Exp(1)`, sharp geometric tail bounds, logarithmic
  large-deviation decay rates, and counterexamples for `arXiv:2306.10187v1`.

## Source correspondence

- `MMn.tex`: `\label{sec: mmn}`,
  pre-limit idle-server support remark (`MMn.tex`, lines 110–114),
  `\label{cor: mmn_waitingcustomers}` (`MMn.tex`, lines 118–132), and
  `\label{lem: mmn_steady_state_mgf}` (`\label{lem: mmn_steady_state_mgf_a}`, `MMn.tex`, lines
  156–191).
- `MMn_appendix.tex`: `\label{app: mmn}` (lines 1–145).

## Formalization Notes

In `arXiv:2306.10187v1` (`MMn.tex`, lines 125–131):
1. The conditional tail lower prefactor `(1 - ε_n)⁻² > (1 - ε_n)⁻¹` strictly exceeds the true
   upper bound `(1 - ε_n)⁻¹ exp(-θ_n x)` for all `x > ε_n`
   (`mmn_waiting_cond_tail_lt_paper_lowerbound`, `exists_mmn_counterexample_waiting_lowerbound`);
   the sharp lower prefactor is `1` (`mmn_waiting_cond_tail_bounds`).
2. Equation `\eqref{eq: mmn_wn_largedeviation}` omits `-log`; both unlogged ratios tend to
   `0 ≠ θ_n` (`mmn_waiting_unlogged_ld_tendsto_zero`,
   `exists_mmn_counterexample_waiting_unlogged_ld`), while `-(1 / x) log ℙ(...) → θ_n`
   (`mmn_waiting_large_deviation_uncond`, `mmn_waiting_large_deviation_cond`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Queue Observables and Scaling Parameters -/

/-- Waiting-customer count `[q - n]⁺` in an $M/M/n$ queue with `n` servers and queue length `q`. -/
def mmnWaiting (n q : ℕ) : ℕ := q - n

/-- Unfolding formula for `mmnWaiting`. -/
theorem mmnWaiting_def (n q : ℕ) : mmnWaiting n q = q - n := by unfold mmnWaiting; rfl

@[simp, grind =] theorem mmnWaiting_of_le {n q : ℕ} (hq : q ≤ n) : mmnWaiting n q = 0 := by
  rw [mmnWaiting_def]; exact Nat.sub_eq_zero_of_le hq

@[grind =] theorem mmnWaiting_self (n : ℕ) : mmnWaiting n n = 0 := by simp

@[simp, grind =] theorem mmnWaiting_add_left (n k : ℕ) : mmnWaiting n (n + k) = k := by
  rw [mmnWaiting_def]; exact Nat.add_sub_cancel_left n k

@[simp, grind =] theorem mmnWaiting_pos_iff {n q : ℕ} : 0 < mmnWaiting n q ↔ n < q := by
  rw [mmnWaiting_def]; exact Nat.sub_pos_iff_lt

/-- Idle-server count `[n - q]⁺` in an $M/M/n$ queue with `n` servers and queue length `q`. -/
def mmnIdle (n q : ℕ) : ℕ := n - q

/-- Unfolding formula for `mmnIdle`. -/
theorem mmnIdle_def (n q : ℕ) : mmnIdle n q = n - q := by unfold mmnIdle; rfl

@[simp, grind =] theorem mmnIdle_of_le {n q : ℕ} (hq : n ≤ q) : mmnIdle n q = 0 := by
  rw [mmnIdle_def]; exact Nat.sub_eq_zero_of_le hq

@[grind =] theorem mmnIdle_self (n : ℕ) : mmnIdle n n = 0 := by simp

@[simp, grind =] theorem mmnIdle_zero (n : ℕ) : mmnIdle n 0 = n := by
  rw [mmnIdle_def]; exact Nat.sub_zero n

/-- The number of idle servers never exceeds `n`. -/
theorem mmnIdle_le (n q : ℕ) : mmnIdle n q ≤ n := by rw [mmnIdle_def]; exact Nat.sub_le n q

@[simp, grind =] theorem mmnIdle_pos_iff {n q : ℕ} : 0 < mmnIdle n q ↔ q < n := by
  rw [mmnIdle_def]; exact Nat.sub_pos_iff_lt

/-- Decomposition `(q : ℝ) - n = mmnWaiting n q - mmnIdle n q` for all `n q : ℕ`. -/
theorem mmnWaiting_sub_mmnIdle (n q : ℕ) :
    (mmnWaiting n q : ℝ) - (mmnIdle n q : ℝ) = (q : ℝ) - (n : ℝ) := by
  rw [mmnWaiting_def, mmnIdle_def]; rcases le_total n q with h | h <;>
    simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

/-- Centered number of idle servers `\tilde r_n = r_n - n ε` in an $M/M/n$ system. -/
def mmnCenteredIdle (n : ℕ) (ε : ℝ) (q : ℕ) : ℝ := (mmnIdle n q : ℝ) - (n : ℝ) * ε

/-- Unfolding formula for `mmnCenteredIdle`. -/
theorem mmnCenteredIdle_def (n : ℕ) (ε : ℝ) (q : ℕ) :
    mmnCenteredIdle n ε q = (mmnIdle n q : ℝ) - (n : ℝ) * ε := by unfold mmnCenteredIdle; rfl

@[simp, grind =] theorem mmnCenteredIdle_of_le {n q : ℕ} (hq : n ≤ q) (ε : ℝ) :
    mmnCenteredIdle n ε q = -(n : ℝ) * ε := by simp [mmnCenteredIdle_def, mmnIdle_of_le hq]

@[simp, grind =] theorem mmnCenteredIdle_zero (n : ℕ) (ε : ℝ) :
    mmnCenteredIdle n ε 0 = (n : ℝ) * (1 - ε) := by rw [mmnCenteredIdle_def, mmnIdle_zero]; ring

/-- Upper bound `mmnCenteredIdle n ε q ≤ n (1 - ε)` from `mmnIdle n q ≤ n`. -/
theorem mmnCenteredIdle_le (n : ℕ) (ε : ℝ) (q : ℕ) :
    mmnCenteredIdle n ε q ≤ (n : ℝ) * (1 - ε) := by
  rw [mmnCenteredIdle_def]
  linarith [show (mmnIdle n q : ℝ) ≤ n from Nat.cast_le.mpr (mmnIdle_le n q)]

/-- Lower bound `-(n * ε) ≤ mmnCenteredIdle n ε q` from `0 ≤ mmnIdle n q`. -/
theorem neg_mul_le_mmnCenteredIdle (n : ℕ) (ε : ℝ) (q : ℕ) :
    -(n : ℝ) * ε ≤ mmnCenteredIdle n ε q := by
  rw [mmnCenteredIdle_def]; linarith [show (0 : ℝ) ≤ (mmnIdle n q : ℝ) from Nat.cast_nonneg _]

/-- Scaling factor `η_n = 1 / √(n (1 - ε))` for the centered idle-server count. -/
def mmnEta (n : ℕ) (ε : ℝ) : ℝ := 1 / Real.sqrt ((n : ℝ) * (1 - ε))

/-- Unfolding formula for `mmnEta`. -/
theorem mmnEta_def (n : ℕ) (ε : ℝ) : mmnEta n ε = 1 / Real.sqrt ((n : ℝ) * (1 - ε)) := by
  unfold mmnEta; rfl

/-- Nonnegativity of `mmnEta n ε`. -/
theorem mmnEta_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ mmnEta n ε := by
  rw [mmnEta_def]; exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- Strict positivity of `mmnEta n ε` when `n ≥ 1` and `ε < 1`. -/
theorem mmnEta_pos (n : ℕ) [NeZero n] {ε : ℝ} (hε : ε < 1) : 0 < mmnEta n ε := by
  rw [mmnEta_def]
  exact div_pos zero_lt_one
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε)))

/-- Square identity `mmnEta n ε ^ 2 = 1 / (n * (1 - ε))` for `ε ≤ 1`. -/
theorem mmnEta_sq (n : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    mmnEta n ε ^ 2 = 1 / ((n : ℝ) * (1 - ε)) := by
  rw [mmnEta_def, div_pow, one_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hε))]

/-! ### Birth-and-Death Generator, Drift Operator, and Uniformized Markov Kernel -/

/-- Infinitesimal generator `Q(q, q')` of the continuous-time $M/M/n$ birth-and-death process. -/
def mmnGen (n : ℕ) (lam mu : ℝ) (q q' : ℕ) : ℝ :=
  if q' = q + 1 then lam
  else if 0 < q ∧ q' + 1 = q then ((min n q : ℕ) : ℝ) * mu
  else if q' = q then -(lam + ((min n q : ℕ) : ℝ) * mu)
  else 0

/-- Unfolding formula for `mmnGen`. -/
theorem mmnGen_def (n : ℕ) (lam mu : ℝ) (q q' : ℕ) :
    mmnGen n lam mu q q' =
      if q' = q + 1 then lam
      else if 0 < q ∧ q' + 1 = q then ((min n q : ℕ) : ℝ) * mu
      else if q' = q then -(lam + ((min n q : ℕ) : ℝ) * mu)
      else 0 := by unfold mmnGen; rfl

@[simp, grind =] theorem mmnGen_succ (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnGen n lam mu q (q + 1) = lam := by simp [mmnGen_def]

@[simp, grind =] theorem mmnGen_pred (n : ℕ) (lam mu : ℝ) {q : ℕ} (hq : 0 < q) :
    mmnGen n lam mu q (q - 1) = ((min n q : ℕ) : ℝ) * mu := by
  rw [mmnGen_def, ite_eq_right (by omega : ¬ q - 1 = q + 1), ite_eq_left ⟨hq, by omega⟩]

@[simp, grind =] theorem mmnGen_self (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnGen n lam mu q q = -(lam + ((min n q : ℕ) : ℝ) * mu) := by
  rw [mmnGen_def, ite_eq_right (by omega : ¬ q = q + 1),
    ite_eq_right (by omega : ¬ (0 < q ∧ q + 1 = q)), ite_eq_left rfl]

/-- Off-tridiagonal entries of `mmnGen` vanish. -/
theorem mmnGen_eq_zero_of_not_mem (n : ℕ) (lam mu : ℝ) {q q' : ℕ}
    (h : q' ∉ ({q - 1, q, q + 1} : Finset ℕ)) : mmnGen n lam mu q q' = 0 := by
  rw [mmnGen_def]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rw [ite_eq_right h.2.2, ite_eq_right (fun ⟨_, heq⟩ ↦ h.1 (by omega)), ite_eq_right h.2.1]

private lemma sum_tridiag_mmnGen (n : ℕ) (lam mu : ℝ) (q : ℕ) (g : ℕ → ℝ) :
    (∑ q' ∈ ({q - 1, q, q + 1} : Finset ℕ), mmnGen n lam mu q q' * g q') =
      lam * g (q + 1) + ((min n q : ℕ) : ℝ) * mu * g (q - 1) -
        (lam + ((min n q : ℕ) : ℝ) * mu) * g q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [show ({0 - 1, 0, 0 + 1} : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp; ring
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
      mmnGen_pred n lam mu (Nat.pos_of_ne_zero hq), mmnGen_self, mmnGen_succ]; ring

/-- Each row of the $M/M/n$ generator sums to `0`. -/
@[simp] theorem tsum_mmnGen (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    (∑' q' : ℕ, mmnGen n lam mu q q') = 0 := by
  rw [tsum_eq_sum (s := {q - 1, q, q + 1}) fun q' hq' ↦ mmnGen_eq_zero_of_not_mem n lam mu hq']
  simpa using sum_tridiag_mmnGen n lam mu q (fun _ ↦ 1)

/-- Infinitesimal generator (drift) operator `(ΔV)(q) = ∑_{q'} Q(q, q') (V(q') - V(q))`. -/
def mmnDriftOp (n : ℕ) (lam mu : ℝ) (V : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑' q' : ℕ, mmnGen n lam mu q q' * (V q' - V q)

/-- Unfolding formula for `mmnDriftOp`. -/
theorem mmnDriftOp_def (n : ℕ) (lam mu : ℝ) (V : ℕ → ℝ) (q : ℕ) :
    mmnDriftOp n lam mu V q = ∑' q' : ℕ, mmnGen n lam mu q q' * (V q' - V q) := by
  unfold mmnDriftOp; rfl

/-- Closed-form three-term birth-and-death expression for `mmnDriftOp`. -/
@[simp, grind =] theorem mmnDriftOp_eq (n : ℕ) (lam mu : ℝ) (V : ℕ → ℝ) (q : ℕ) :
    mmnDriftOp n lam mu V q =
      lam * V (q + 1) + ((min n q : ℕ) : ℝ) * mu * V (q - 1) -
        (lam + ((min n q : ℕ) : ℝ) * mu) * V q := by
  rw [mmnDriftOp_def, tsum_eq_sum (s := {q - 1, q, q + 1}) fun q' hq' ↦ by
    rw [mmnGen_eq_zero_of_not_mem n lam mu hq', zero_mul], sum_tridiag_mmnGen]; ring

private def mmnStepMeasure (n : ℕ) (lam mu : ℝ) (q : ℕ) : Measure ℕ :=
  ENNReal.ofReal (((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) • Measure.dirac (q - 1) +
    ENNReal.ofReal (((n - min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) • Measure.dirac q +
    ENNReal.ofReal (lam / (lam + (n : ℝ) * mu)) • Measure.dirac (q + 1)

private theorem isProbabilityMeasure_mmnStepMeasure {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : ℕ) :
    IsProbabilityMeasure (mmnStepMeasure n lam mu q) := by
  refine ⟨?_⟩
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hmu)
  have hc1 : 0 ≤ ((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu) := by positivity
  have hc2 : 0 ≤ ((n - min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu) := by positivity
  have hc3 : 0 ≤ lam / (lam + (n : ℝ) * mu) := by positivity
  simp only [mmnStepMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3,
    Nat.cast_sub (Nat.min_le_left n q),
    show ((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu) +
      ((n : ℝ) - ((min n q : ℕ) : ℝ)) * mu / (lam + (n : ℝ) * mu) +
      lam / (lam + (n : ℝ) * mu) = 1 by field_simp [hΛ.ne']; ring, ENNReal.ofReal_one]

/-- Uniformized discrete-time Markov transition kernel of the $M/M/n$ CTMC at uniformization rate
`lam + n * mu`. -/
def mmnKernel {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) : Kernel ℕ ℕ :=
  Kernel.ofPMF fun q ↦
    have : IsProbabilityMeasure (mmnStepMeasure n lam mu q) :=
      isProbabilityMeasure_mmnStepMeasure hlam hmu q
    (mmnStepMeasure n lam mu q).toPMF

/-- Explicit three-atom Dirac decomposition of `mmnKernel hlam hmu q`. -/
theorem mmnKernel_def {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (q : ℕ) :
    mmnKernel (n := n) hlam hmu q =
      ENNReal.ofReal (((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) • Measure.dirac (q - 1) +
        ENNReal.ofReal (((n - min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) • Measure.dirac q +
        ENNReal.ofReal (lam / (lam + (n : ℝ) * mu)) • Measure.dirac (q + 1) := by
  have : IsProbabilityMeasure (mmnStepMeasure n lam mu q) :=
    isProbabilityMeasure_mmnStepMeasure hlam hmu q
  unfold mmnKernel; rw [Kernel.ofPMF_apply, Measure.toPMF_toMeasure]; rfl

/-- `mmnKernel hlam hmu` is a Markov kernel. -/
instance instIsMarkovKernelMmnKernel {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) : IsMarkovKernel (mmnKernel (n := n) hlam hmu) := by
  unfold mmnKernel; infer_instance

@[simp, grind =] theorem mmnKernel_apply_succ {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : ℕ) :
    mmnKernel (n := n) hlam hmu q {q + 1} = ENNReal.ofReal (lam / (lam + (n : ℝ) * mu)) := by
  rw [mmnKernel_def]; simp [show q - 1 ≠ q + 1 by omega]

@[simp, grind =] theorem mmnKernel_apply_pred {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {q : ℕ} (hq : 0 < q) :
    mmnKernel (n := n) hlam hmu q {q - 1} =
      ENNReal.ofReal (((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) := by
  rw [mmnKernel_def]
  simp [show q ≠ q - 1 by omega, show q + 1 ≠ q - 1 by omega]

@[simp, grind =] theorem mmnKernel_apply_self {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : ℕ) :
    mmnKernel (n := n) hlam hmu q {q} =
      ENNReal.ofReal (((n - min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) := by
  rw [mmnKernel_def]; rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [show q - 1 ≠ q by omega]

/-- Off-tridiagonal transition probabilities of `mmnKernel` vanish. -/
theorem mmnKernel_apply_eq_zero_of_not_mem {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {q q' : ℕ} (h : q' ∉ ({q - 1, q, q + 1} : Finset ℕ)) :
    mmnKernel (n := n) hlam hmu q {q'} = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rw [mmnKernel_def]; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]

/-- Uniformization identity relating one-step expectation under `mmnKernel` to `mmnDriftOp`. -/
theorem integral_mmnKernel_eq_add_mmnDriftOp {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (V : ℕ → ℝ) (q : ℕ) :
    ∫ q', V q' ∂(mmnKernel (n := n) hlam hmu q) =
      V q + (lam + (n : ℝ) * mu)⁻¹ * mmnDriftOp n lam mu V q := by
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hmu)
  have hc1 : 0 ≤ ((min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu) := by positivity
  have hc2 : 0 ≤ ((n - min n q : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu) := by positivity
  have hc3 : 0 ≤ lam / (lam + (n : ℝ) * mu) := by positivity
  have hd (w : ℝ) (k : ℕ) : Integrable V (ENNReal.ofReal w • Measure.dirac k) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [mmnKernel_def, integral_add_measure ((hd _ _).add_measure (hd _ _)) (hd _ _),
    integral_add_measure (hd _ _) (hd _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hc1, ENNReal.toReal_ofReal hc2, ENNReal.toReal_ofReal hc3,
    Nat.cast_sub (Nat.min_le_left n q), mmnDriftOp_eq]
  simp only [smul_eq_mul]; field_simp [hΛ.ne']; ring

/-- Counting-measure irreducibility of the uniformized $M/M/n$ Markov kernel on `ℕ`. -/
theorem isIrreducible_mmnKernel {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Kernel.IsIrreducible Measure.count (mmnKernel (n := n) hlam hmu) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hn_pos : 0 < n := NeZero.pos n
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos (Nat.cast_pos.mpr hn_pos) hmu)
  have hup_step (q : ℕ) : (mmnKernel (n := n) hlam hmu).Reaches q (q + 1) :=
    Kernel.reaches_of_pos (by rw [mmnKernel_apply_succ, ENNReal.ofReal_pos]; exact div_pos hlam hΛ)
  have hdown_step (q : ℕ) : (mmnKernel (n := n) hlam hmu).Reaches (q + 1) q := by
    have hp : mmnKernel (n := n) hlam hmu (q + 1) {q} =
        ENNReal.ofReal (((min n (q + 1) : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) :=
      mmnKernel_apply_pred (n := n) (q := q + 1) hlam hmu (Nat.succ_pos q)
    refine Kernel.reaches_of_pos ?_; rw [hp, ENNReal.ofReal_pos]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.lt_min.mpr ⟨hn_pos, Nat.succ_pos q⟩)) hmu) hΛ
  have hup (a d : ℕ) : (mmnKernel (n := n) hlam hmu).Reaches a (a + d) := by
    induction d with | zero => simp | succ d ih => exact ih.trans (hup_step (a + d))
  have hdown (b d : ℕ) : (mmnKernel (n := n) hlam hmu).Reaches (b + d) b := by
    induction d with | zero => simp | succ d ih => exact (hdown_step (b + d)).trans ih
  intro x y; rcases le_total x y with hxy | hyx
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy; exact hup x d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx; exact hdown y d

/-- Typeclass instance for counting-measure irreducibility of `mmnKernel`. -/
instance instIsIrreducibleMmnKernel {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Kernel.IsIrreducible Measure.count (mmnKernel (n := n) hlam hmu) :=
  isIrreducible_mmnKernel hlam hmu

/-! ### Erlang-C Stationary Probability Measure, Reversibility, and Uniqueness -/

/-- Unnormalized Erlang-C weight at queue length `q` for an $M/M/n$ system. -/
def mmnErlangWeight (n : ℕ) (lam mu : ℝ) (q : ℕ) : ℝ :=
  if q < n then (lam / mu) ^ q / (q.factorial : ℝ)
  else ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ (q - n)

/-- Unfolding formula for `mmnErlangWeight`. -/
theorem mmnErlangWeight_def (n : ℕ) (lam mu : ℝ) (q : ℕ) :
    mmnErlangWeight n lam mu q =
      if q < n then (lam / mu) ^ q / (q.factorial : ℝ)
      else ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ (q - n) := by
  unfold mmnErlangWeight; rfl

private lemma mmnErlangWeight_of_le {n : ℕ} {lam mu : ℝ} {q : ℕ} (hq : q ≤ n) :
    mmnErlangWeight n lam mu q = (lam / mu) ^ q / (q.factorial : ℝ) := by
  rw [mmnErlangWeight_def]; rcases lt_or_eq_of_le hq with hlt | rfl <;> simp [*]

private lemma mmnErlangWeight_add_left (n : ℕ) (lam mu : ℝ) (k : ℕ) :
    mmnErlangWeight n lam mu (n + k) =
      ((lam / mu) ^ n / (n.factorial : ℝ)) * (lam / ((n : ℝ) * mu)) ^ k := by
  rw [mmnErlangWeight_def, ite_eq_right (by omega : ¬ n + k < n), Nat.add_sub_cancel_left]

private lemma mmnErlangWeight_nonneg {n : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (q : ℕ) : 0 ≤ mmnErlangWeight n lam mu q := by
  rw [mmnErlangWeight_def]; split_ifs <;> positivity

private lemma mmnErlangWeight_step {n : ℕ} [NeZero n] {lam mu : ℝ} (hmu : mu ≠ 0) (q : ℕ) :
    mmnErlangWeight n lam mu (q + 1) * (((min n (q + 1) : ℕ) : ℝ) * mu) =
      mmnErlangWeight n lam mu q * lam := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rcases lt_or_ge q n with hqn | hnq
  · rw [mmnErlangWeight_of_le hqn, mmnErlangWeight_of_le hqn.le, min_eq_right hqn,
      Nat.factorial_succ, pow_succ]
    have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hmu, hfac, hq1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnq
    rw [show n + k + 1 = n + (k + 1) by omega, mmnErlangWeight_add_left, mmnErlangWeight_add_left,
      min_eq_left (by omega : n ≤ n + (k + 1)), pow_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hmu, hn0, hfac]

private lemma summable_mmnErlangWeight {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    Summable (mmnErlangWeight n lam mu) := by
  rw [← summable_nat_add_iff n]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (mul_pos hn hmu)).mpr hstab)).mul_left
    ((lam / mu) ^ n / (n.factorial : ℝ))).congr fun k ↦ by
    rw [Nat.add_comm, mmnErlangWeight_add_left]

private lemma tsum_mmnErlangWeight_eq {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (∑' q : ℕ, mmnErlangWeight n lam mu q) =
      (∑ q ∈ Finset.range n, (lam / mu) ^ q / (q.factorial : ℝ)) +
        ((lam / mu) ^ n / (n.factorial : ℝ)) * (1 - lam / ((n : ℝ) * mu))⁻¹ := by
  rw [← (summable_mmnErlangWeight (n := n) hlam hmu hstab).sum_add_tsum_nat_add n]; congr 1
  · exact Finset.sum_congr rfl fun q hq ↦ mmnErlangWeight_of_le (Finset.mem_range.mp hq).le
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [tsum_congr fun k ↦ by rw [Nat.add_comm, mmnErlangWeight_add_left], tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) ((div_lt_one (mul_pos hn hmu)).mpr hstab)]

private lemma tsum_mmnErlangWeight_pos {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    0 < ∑' q : ℕ, mmnErlangWeight n lam mu q := by
  rw [tsum_mmnErlangWeight_eq hlam hmu hstab]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hρ1 : 0 < 1 - lam / ((n : ℝ) * mu) := sub_pos.mpr ((div_lt_one (mul_pos hn hmu)).mpr hstab)
  have hsum0 : 0 ≤ ∑ q ∈ Finset.range n, (lam / mu) ^ q / (q.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htail : 0 < ((lam / mu) ^ n / (n.factorial : ℝ)) * (1 - lam / ((n : ℝ) * mu))⁻¹ := by
    positivity
  linarith

/-- Stationary Erlang-C probability measure on `ℕ` of the $M/M/n$ queue (totalized to
`Measure.dirac 0` outside `0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < n * mu`). -/
def mmnStationaryMeasure (n : ℕ) (lam mu : ℝ) : Measure ℕ :=
  if 0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu then
    Measure.sum fun q : ℕ ↦
      ENNReal.ofReal (mmnErlangWeight n lam mu q / ∑' k : ℕ, mmnErlangWeight n lam mu k) •
        Measure.dirac q
  else Measure.dirac 0

/-- Unfolding formula for `mmnStationaryMeasure`. -/
theorem mmnStationaryMeasure_def (n : ℕ) (lam mu : ℝ) :
    mmnStationaryMeasure n lam mu =
      if 0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu then
        Measure.sum fun q : ℕ ↦
          ENNReal.ofReal (mmnErlangWeight n lam mu q / ∑' k : ℕ, mmnErlangWeight n lam mu k) •
            Measure.dirac q
      else Measure.dirac 0 := by unfold mmnStationaryMeasure; rfl

/-- Outside `0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < n * mu`, `mmnStationaryMeasure` is `dirac 0`. -/
theorem mmnStationaryMeasure_of_not_stable {n : ℕ} {lam mu : ℝ}
    (h : ¬ (0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu)) :
    mmnStationaryMeasure n lam mu = Measure.dirac 0 := by
  rw [mmnStationaryMeasure_def, ite_eq_right h]

private lemma mmnStationaryMeasure_apply_singleton {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (q : ℕ) :
    mmnStationaryMeasure n lam mu {q} =
      ENNReal.ofReal (mmnErlangWeight n lam mu q / ∑' k : ℕ, mmnErlangWeight n lam mu k) := by
  rw [mmnStationaryMeasure_def, ite_eq_left ⟨NeZero.pos n, hlam, hmu, hstab⟩,
    Measure.sum_apply _ (measurableSet_singleton q), tsum_eq_single q]
  · simp
  · intro m hm; simp [hm]

private lemma mmnStationaryMeasure_real_singleton {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (q : ℕ) :
    (mmnStationaryMeasure n lam mu).real {q} =
      mmnErlangWeight n lam mu q / ∑' k : ℕ, mmnErlangWeight n lam mu k := by
  rw [measureReal_def, mmnStationaryMeasure_apply_singleton hlam hmu hstab q,
    ENNReal.toReal_ofReal (div_nonneg (mmnErlangWeight_nonneg hlam.le hmu.le q)
      (tsum_mmnErlangWeight_pos hlam hmu hstab).le)]

/-- `mmnStationaryMeasure n lam mu` is a probability measure for all `(n, lam, mu)`. -/
instance instIsProbabilityMeasureMmnStationaryMeasure (n : ℕ) (lam mu : ℝ) :
    IsProbabilityMeasure (mmnStationaryMeasure n lam mu) := by
  rw [mmnStationaryMeasure_def]; split_ifs with h
  · obtain ⟨hn, hlam, hmu, hstab⟩ := h; have : NeZero n := ⟨hn.ne'⟩
    refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    have hZ := tsum_mmnErlangWeight_pos (n := n) hlam hmu hstab
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun q ↦ div_nonneg (mmnErlangWeight_nonneg hlam.le hmu.le q) hZ.le)
      ((summable_mmnErlangWeight hlam hmu hstab).div_const _),
      tsum_div_const, div_self hZ.ne', ENNReal.ofReal_one]
  · infer_instance

/-- Detailed balance (reversibility) of `mmnKernel` with respect to `mmnStationaryMeasure`. -/
theorem mmnStationaryMeasure_isReversible {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (mmnKernel (n := n) hlam hmu).IsReversible (mmnStationaryMeasure n lam mu) := by
  rw [Kernel.isReversible_iff_singleton]
  have hZ_pos := tsum_mmnErlangWeight_pos (n := n) hlam hmu hstab
  have hlt (x y : ℕ) (hxy : x < y) :
      mmnStationaryMeasure n lam mu {x} * mmnKernel (n := n) hlam hmu x {y} =
        mmnStationaryMeasure n lam mu {y} * mmnKernel (n := n) hlam hmu y {x} := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxy) with rfl | hgt
    · have hp : mmnKernel (n := n) hlam hmu (x + 1) {x} =
          ENNReal.ofReal (((min n (x + 1) : ℕ) : ℝ) * mu / (lam + (n : ℝ) * mu)) :=
        mmnKernel_apply_pred (n := n) (q := x + 1) hlam hmu (Nat.succ_pos x)
      rw [mmnStationaryMeasure_apply_singleton hlam hmu hstab x,
        mmnStationaryMeasure_apply_singleton hlam hmu hstab (x + 1), mmnKernel_apply_succ, hp,
        ← ENNReal.ofReal_mul (div_nonneg (mmnErlangWeight_nonneg hlam.le hmu.le x) hZ_pos.le),
        ← ENNReal.ofReal_mul (div_nonneg (mmnErlangWeight_nonneg hlam.le hmu.le (x + 1))
          hZ_pos.le)]
      congr 1; rw [div_mul_div_comm, div_mul_div_comm, mmnErlangWeight_step (n := n) hmu.ne' x]
    · rw [mmnKernel_apply_eq_zero_of_not_mem hlam hmu (by simp; omega),
        mmnKernel_apply_eq_zero_of_not_mem hlam hmu (by simp; omega), mul_zero, mul_zero]
  intro x y; rcases lt_trichotomy x y with h | rfl | h
  · exact hlt x y h
  · rfl
  · exact (hlt y x h).symm

/-- Stationarity (`Kernel.Invariant`) of `mmnStationaryMeasure` under `mmnKernel`. -/
theorem mmnStationaryMeasure_invariant {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (mmnKernel (n := n) hlam hmu).Invariant (mmnStationaryMeasure n lam mu) :=
  (mmnStationaryMeasure_isReversible hlam hmu hstab).invariant

/-- Every state `q : ℕ` is positive recurrent for `mmnKernel` when `lam < n * mu`. -/
theorem mmnKernel_isPositiveRecurrent {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (q : ℕ) :
    (mmnKernel (n := n) hlam hmu).IsPositiveRecurrent q :=
  (mmnStationaryMeasure_invariant hlam hmu hstab).isPositiveRecurrent_of_isIrreducible q

/-- Uniqueness of `mmnStationaryMeasure n lam mu` as the unique invariant probability measure of
`mmnKernel hlam hmu` when `lam < n * mu`. -/
theorem mmnStationaryMeasure_unique {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu)
    {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : (mmnKernel (n := n) hlam hmu).Invariant ν) :
    ν = mmnStationaryMeasure n lam mu :=
  hν.eq_of_isProbabilityMeasure (mmnStationaryMeasure_invariant hlam hmu hstab)

/-- Existence and uniqueness of the stationary probability measure of `mmnKernel hlam hmu`. -/
theorem existsUnique_mmnKernel_invariant_probabilityMeasure {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    ∃! ν : Measure ℕ, IsProbabilityMeasure ν ∧ (mmnKernel (n := n) hlam hmu).Invariant ν :=
  ⟨mmnStationaryMeasure n lam mu, ⟨inferInstance, mmnStationaryMeasure_invariant hlam hmu hstab⟩,
    fun _ ⟨hprob, hinv⟩ ↦ by have := hprob; exact mmnStationaryMeasure_unique hlam hmu hstab hinv⟩

/-! ### Steady-State Auxiliary Function `mmnG` and Telescoping FTC Identity -/

/-- Auxiliary steady-state integrand
`G_n(t) = exp(-n ε t - n (1 - ε) (exp(-t) + t - 1))` governing the idle-server distribution. -/
def mmnG (n : ℕ) (ε t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * ε * t - (n : ℝ) * (1 - ε) * (Real.exp (-t) + t - 1))

/-- Unfolding formula for `mmnG`. -/
theorem mmnG_def (n : ℕ) (ε t : ℝ) :
    mmnG n ε t = Real.exp (-(n : ℝ) * ε * t - (n : ℝ) * (1 - ε) * (Real.exp (-t) + t - 1)) := by
  unfold mmnG; rfl

private lemma mmnG_eq_exp_sub (n : ℕ) (ε t : ℝ) :
    mmnG n ε t = Real.exp (-(n : ℝ) * t - (n : ℝ) * (1 - ε) * (Real.exp (-t) - 1)) := by
  rw [mmnG_def]; congr 1; ring

@[simp, grind =] theorem mmnG_zero (n : ℕ) (ε : ℝ) : mmnG n ε 0 = 1 := by simp [mmnG_def]

/-- `mmnG n ε t` is strictly positive for all `(n, ε, t)`. -/
theorem mmnG_pos (n : ℕ) (ε t : ℝ) : 0 < mmnG n ε t := by rw [mmnG_def]; exact Real.exp_pos _

/-- Continuity of `t ↦ mmnG n ε t`. -/
theorem continuous_mmnG (n : ℕ) (ε : ℝ) : Continuous (mmnG n ε) := by
  rw [funext (mmnG_def n ε)]; fun_prop

private lemma mmnG_mul_exp_le_exp_of_le {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (C : ℝ) : ∃ T₀ : ℝ, T₀ ≤ 0 ∧ ∀ t ≤ T₀, mmnG n ε t * Real.exp (C * t) ≤ Real.exp t := by
  set a : ℝ := (n : ℝ) * (1 - ε)
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε.2)
  let B : ℝ := |(n : ℝ) * ε| + |C| + 1
  have hB : 0 < B := by positivity
  refine ⟨-(2 * B / a), neg_nonpos.mpr (by positivity), fun t ht ↦ ?_⟩
  have hnt : 0 ≤ -t := by linarith [ht.trans (neg_nonpos.mpr (by positivity : 0 ≤ 2 * B / a))]
  have hquad : t ^ 2 / 2 ≤ Real.exp (-t) + t - 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := -t) hnt 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num, neg_sq] at h; linarith
  rw [mmnG_def, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have h_at : B ≤ a * (-t) / 2 := by linarith [(div_le_iff₀ ha).mp (by linarith : 2 * B / a ≤ -t)]
  have hsq : B * (-t) ≤ a * (t ^ 2 / 2) := (mul_le_mul_of_nonneg_right h_at hnt).trans_eq (by ring)
  have habs1 : -(n : ℝ) * ε * t ≤ |(n : ℝ) * ε| * (-t) :=
    (by ring : -(n : ℝ) * ε * t = ((n : ℝ) * ε) * (-t)).trans_le
      (mul_le_mul_of_nonneg_right (le_abs_self _) hnt)
  have habs2 : C * t ≤ |C| * (-t) :=
    (by ring : C * t = (-C) * (-t)).trans_le (mul_le_mul_of_nonneg_right (neg_le_abs C) hnt)
  have ha_quad := mul_le_mul_of_nonneg_left hquad ha.le
  dsimp only [B] at hsq; linarith

private lemma tendsto_mmnG_mul_exp_atBot {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (C : ℝ) : Tendsto (fun t ↦ mmnG n ε t * Real.exp (C * t)) atBot (𝓝 0) := by
  obtain ⟨T₀, _, hT₀⟩ := mmnG_mul_exp_le_exp_of_le (n := n) hε C
  exact squeeze_zero'
    (Eventually.of_forall fun t ↦ mul_nonneg (mmnG_pos n ε t).le (Real.exp_pos _).le)
    ((eventually_le_atBot T₀).mono hT₀) Real.tendsto_exp_atBot

/-- For `n ≥ 1`, `ε ∈ (0, 1)`, and every `θ : ℝ`, `mmnG n ε` is integrable on `(-∞, θ]`. -/
theorem integrableOn_mmnG_Iic {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (θ : ℝ) :
    IntegrableOn (mmnG n ε) (Set.Iic θ) := by
  obtain ⟨T₀, _, hT₀⟩ := mmnG_mul_exp_le_exp_of_le (n := n) hε 0
  set a := min θ T₀
  have hsub : Set.Iic θ = Set.Iic a ∪ Set.Icc a θ := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
    exact ⟨fun hx ↦ (le_total x a).elim Or.inl (fun hax ↦ Or.inr ⟨hax, hx⟩),
      fun h ↦ h.elim (fun hxa ↦ hxa.trans (min_le_left _ _)) And.right⟩
  rw [hsub]
  refine IntegrableOn.union ?_ (continuous_mmnG n ε).continuousOn.integrableOn_Icc
  refine (integrableOn_exp_Iic a).mono' (continuous_mmnG n ε).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  exact Eventually.of_forall fun t ht ↦ by
    rw [Real.norm_of_nonneg (mmnG_pos n ε t).le]; simpa using hT₀ t (ht.trans (min_le_right _ _))

/-- Strict positivity `0 < ∫ t in Set.Iic θ, mmnG n ε t` for `n ≥ 1`, `ε ∈ (0, 1)`, and `θ : ℝ`. -/
theorem mmnG_integral_Iic_pos {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (θ : ℝ) :
    0 < ∫ t in Set.Iic θ, mmnG n ε t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ (mmnG_pos n ε t).le) (integrableOn_mmnG_Iic hε θ),
    Set.inter_eq_right.mpr fun t _ ↦ (mmnG_pos n ε t).ne', Real.volume_Iic]
  exact ENNReal.zero_lt_top

private lemma hasDerivAt_exp_linear_sub_exp (c a θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t - a * (Real.exp (-t) - 1)))
      ((-c + a * Real.exp (-θ)) * Real.exp (-c * θ - a * (Real.exp (-θ) - 1))) θ := by
  convert ((((hasDerivAt_id θ).const_mul (-c)).sub
    ((((hasDerivAt_id θ).neg.exp).sub_const 1).const_mul a)).exp) using 1
  · ext t; simp only [Pi.sub_apply, Pi.neg_apply, id_eq]
  · simp only [Pi.sub_apply, Pi.neg_apply, id_eq]; ring

private def mmnPoissonTerm (a : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (a ^ k / (k.factorial : ℝ)) * Real.exp (-(k : ℝ) * θ - a * (Real.exp (-θ) - 1))

private lemma hasDerivAt_mmnPoissonTerm (a : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (mmnPoissonTerm a k)
      (((k + 1 : ℕ) : ℝ) * mmnPoissonTerm a (k + 1) θ - (k : ℝ) * mmnPoissonTerm a k θ) θ := by
  refine ((hasDerivAt_exp_linear_sub_exp (k : ℝ) a θ).const_mul
    (a ^ k / (k.factorial : ℝ))).congr_deriv ?_
  dsimp only [mmnPoissonTerm]
  rw [Nat.factorial_succ, pow_succ,
    show -((k + 1 : ℕ) : ℝ) * θ - a * (Real.exp (-θ) - 1) =
      (-(k : ℝ) * θ - a * (Real.exp (-θ) - 1)) + (-θ) by push_cast; ring, Real.exp_add]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hfac, hk1]; ring

private lemma hasDerivAt_mmnG_mul_sum (n : ℕ) (ε θ : ℝ) :
    HasDerivAt
      (fun t ↦ mmnG n ε t * ∑ k ∈ Finset.range n,
        (((n : ℝ) * (1 - ε)) ^ k / (k.factorial : ℝ)) * Real.exp (t * ((n - k : ℕ) : ℝ)))
      ((n : ℝ) * (((n : ℝ) * (1 - ε)) ^ n / (n.factorial : ℝ)) * mmnG n ε θ) θ := by
  set a : ℝ := (n : ℝ) * (1 - ε)
  have hfn_eq : (fun t ↦ mmnG n ε t * ∑ k ∈ Finset.range n,
      (a ^ k / (k.factorial : ℝ)) * Real.exp (t * ((n - k : ℕ) : ℝ))) =
      fun t ↦ ∑ k ∈ Finset.range n, mmnPoissonTerm a k t := by
    ext t; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mmnG_eq_exp_sub, mmnPoissonTerm, Nat.cast_sub (Finset.mem_range.mp hk).le,
        mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hfn_eq]
  refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) ↦
    hasDerivAt_mmnPoissonTerm a k θ).congr_deriv ?_
  rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) * mmnPoissonTerm a k θ) n]
  simp only [Nat.cast_zero, zero_mul, sub_zero, mmnPoissonTerm, mmnG_eq_exp_sub, a]; ring

/-- **Telescoping fundamental-theorem-of-calculus identity for `mmnG`**: for `n ≥ 1`, `ε ∈ (0, 1)`,
`a = n (1 - ε)`, and every `θ : ℝ`,
`mmnG n ε θ * ∑ k < n, (a ^ k / k!) * exp (θ * (n - k)) = n * (a ^ n / n!) * ∫_{(-∞, θ]} mmnG`. -/
theorem mmnG_mul_sum_eq_integral_Iic {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (θ : ℝ) :
    mmnG n ε θ * (∑ k ∈ Finset.range n,
        (((n : ℝ) * (1 - ε)) ^ k / (k.factorial : ℝ)) * Real.exp (θ * ((n - k : ℕ) : ℝ))) =
      (n : ℝ) * (((n : ℝ) * (1 - ε)) ^ n / (n.factorial : ℝ)) *
        ∫ t in Set.Iic θ, mmnG n ε t := by
  set a : ℝ := (n : ℝ) * (1 - ε)
  have hsum_bot (s : Finset ℕ) :
      Tendsto (fun t ↦ ∑ k ∈ s, (a ^ k / (k.factorial : ℝ)) *
        (mmnG n ε t * Real.exp (((n - k : ℕ) : ℝ) * t))) atBot (𝓝 0) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      simpa using ((tendsto_mmnG_mul_exp_atBot (n := n) hε ((n - k : ℕ) : ℝ)).const_mul
        (a ^ k / (k.factorial : ℝ))).add ih
  have hbot : Tendsto (fun t ↦ mmnG n ε t * ∑ k ∈ Finset.range n,
      (a ^ k / (k.factorial : ℝ)) * Real.exp (t * ((n - k : ℕ) : ℝ))) atBot (𝓝 0) :=
    (hsum_bot (Finset.range n)).congr fun t ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm t]; ring
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_mmnG_mul_sum n ε t) ((integrableOn_mmnG_Iic hε θ).const_mul _) hbot
  rw [sub_zero, integral_const_mul] at hftc; exact hftc.symm

/-! ### Exact Steady-State Regime Probabilities and Conditional MGFs (Lemma 10) -/

/-- Exponential moments of `mmnIdle n` exist for all `θ : ℝ` under `mmnStationaryMeasure`. -/
theorem integrable_exp_mul_mmnIdle (n : ℕ) (lam mu θ : ℝ) :
    Integrable (fun q : ℕ ↦ Real.exp (θ * (mmnIdle n q : ℝ))) (mmnStationaryMeasure n lam mu) :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (Real.exp (|θ| * (n : ℝ))) (Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self θ) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mmnIdle_le n q)) (abs_nonneg θ))))

/-- Exponential moments of `mmnCenteredIdle n ε` exist for all `θ : ℝ`. -/
theorem integrable_exp_mul_mmnCenteredIdle (n : ℕ) (lam mu ε θ : ℝ) :
    Integrable (fun q : ℕ ↦ Real.exp (θ * mmnCenteredIdle n ε q))
      (mmnStationaryMeasure n lam mu) := by
  rw [show (fun q : ℕ ↦ Real.exp (θ * mmnCenteredIdle n ε q)) =
    fun q : ℕ ↦ Real.exp (-(θ * ((n : ℝ) * ε))) * Real.exp (θ * (mmnIdle n q : ℝ)) from
    funext fun q ↦ by rw [← Real.exp_add, mmnCenteredIdle_def]; congr 1; ring]
  exact (integrable_exp_mul_mmnIdle n lam mu θ).const_mul _

/-- Partition of total steady-state probability into `{r_n > 0}`, `{q_n = n}`, and `{w_n > 0}`. -/
theorem mmn_prob_waiting_add_prob_eq_n_add_prob_idle (n : ℕ) (lam mu : ℝ) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q} +
      (mmnStationaryMeasure n lam mu).real {n} +
      (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} = 1 := by
  have hd1 : Disjoint {q : ℕ | 0 < mmnWaiting n q} ({n} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]; simp
  have hd2 : Disjoint ({q : ℕ | 0 < mmnWaiting n q} ∪ {n}) {q : ℕ | 0 < mmnIdle n q} := by
    rw [Set.disjoint_left]; rintro q (hq | rfl) hlt <;>
      simp only [Set.mem_ofPred_eq, mmnWaiting_pos_iff, mmnIdle_pos_iff] at * <;> omega
  have huniv : ({q : ℕ | 0 < mmnWaiting n q} ∪ {n}) ∪ {q : ℕ | 0 < mmnIdle n q} = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, mmnWaiting_pos_iff,
      mmnIdle_pos_iff, Set.mem_univ, iff_true]; omega
  rw [← measureReal_union hd1 (measurableSet_singleton n),
    ← measureReal_union hd2 MeasurableSet.of_discrete, huniv, probReal_univ]

/-- Complementary probability inequality `ℙ(w_n > 0) ≤ 1 - ℙ(r_n > 0)`. -/
theorem mmn_prob_waiting_le_one_sub_prob_idle (n : ℕ) (lam mu : ℝ) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q} ≤
      1 - (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} := by
  linarith [mmn_prob_waiting_add_prob_eq_n_add_prob_idle n lam mu,
    measureReal_nonneg (μ := mmnStationaryMeasure n lam mu) (s := {n})]

private lemma mmn_param_identities {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    0 < lam ∧ lam < (n : ℝ) * mu ∧ lam / mu = (n : ℝ) * (1 - ε) ∧
      lam / ((n : ℝ) * mu) = 1 - ε := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact ⟨by rw [hlam]; exact mul_pos (mul_pos hn hmu) (sub_pos.mpr hε.2),
    by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1],
    by rw [hlam]; field_simp [hmu.ne'], by rw [hlam]; field_simp [hn.ne', hmu.ne']⟩

/-- Exact steady-state boundary probability
`ℙ(q_n = n) = (1 / ε + n ∫_{(-∞, 0]} G_n(t) dt)⁻¹`. -/
theorem mmn_prob_eq_n {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    (mmnStationaryMeasure n lam mu).real {n} =
      (1 / ε + (n : ℝ) * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t)⁻¹ := by
  obtain ⟨hlam_pos, hstab, hdiv_mu, hdiv_nmu⟩ := mmn_param_identities (n := n) hmu hε hlam
  set a : ℝ := (n : ℝ) * (1 - ε)
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε.2)
  have han : a ^ n / (n.factorial : ℝ) ≠ 0 := by positivity
  have hftc0 := mmnG_mul_sum_eq_integral_Iic (n := n) hε 0
  simp only [mmnG_zero, one_mul, zero_mul, Real.exp_zero, mul_one] at hftc0
  rw [mmnStationaryMeasure_real_singleton hlam_pos hmu hstab n, mmnErlangWeight_of_le le_rfl,
    tsum_mmnErlangWeight_eq hlam_pos hmu hstab, hdiv_mu, hdiv_nmu,
    show 1 - (1 - ε) = ε by ring, hftc0,
    show (n : ℝ) * (a ^ n / (n.factorial : ℝ)) * (∫ t in Set.Iic (0 : ℝ), mmnG n ε t) +
      a ^ n / (n.factorial : ℝ) * ε⁻¹ =
      (a ^ n / (n.factorial : ℝ)) * (1 / ε + (n : ℝ) * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t) by
      rw [one_div]; ring,
    div_mul_eq_div_div, div_self han, one_div]

/-- Strict positivity of `(mmnStationaryMeasure n lam mu).real {n}` in the heavy-traffic regime. -/
theorem mmn_prob_eq_n_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    0 < (mmnStationaryMeasure n lam mu).real {n} := by
  rw [mmn_prob_eq_n hmu hε hlam]
  exact inv_pos.mpr (add_pos (div_pos zero_lt_one hε.1)
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (mmnG_integral_Iic_pos hε 0)))

private lemma setIntegral_exp_mmnIdle_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (θ : ℝ) :
    ∫ q in {q : ℕ | 0 < mmnIdle n q}, Real.exp (θ * (mmnIdle n q : ℝ))
      ∂(mmnStationaryMeasure n lam mu) =
      (n : ℝ) * (mmnStationaryMeasure n lam mu).real {n} *
        (mmnG n ε θ)⁻¹ * ∫ t in Set.Iic θ, mmnG n ε t := by
  obtain ⟨hlam_pos, hstab, hdiv_mu, _⟩ := mmn_param_identities (n := n) hmu hε hlam
  have hrange : {q : ℕ | 0 < mmnIdle n q} = (Finset.range n : Set ℕ) := by
    ext q; simp [mmnIdle_pos_iff]
  rw [hrange, setIntegral_finset (Finset.range n)
    (integrable_exp_mul_mmnIdle n lam mu θ).integrableOn]
  simp only [smul_eq_mul]
  have hsum : (∑ k ∈ Finset.range n,
      (mmnStationaryMeasure n lam mu).real {k} * Real.exp (θ * (mmnIdle n k : ℝ))) =
      (∑ k ∈ Finset.range n,
        (((n : ℝ) * (1 - ε)) ^ k / (k.factorial : ℝ)) * Real.exp (θ * ((n - k : ℕ) : ℝ))) /
        ∑' m : ℕ, mmnErlangWeight n lam mu m := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mmnStationaryMeasure_real_singleton hlam_pos hmu hstab k,
        mmnErlangWeight_of_le (Finset.mem_range.mp hk).le, hdiv_mu, mmnIdle_def,
        div_mul_eq_mul_div]
  have hG_ne : mmnG n ε θ ≠ 0 := (mmnG_pos n ε θ).ne'
  rw [hsum, show (∑ k ∈ Finset.range n,
      (((n : ℝ) * (1 - ε)) ^ k / (k.factorial : ℝ)) * Real.exp (θ * ((n - k : ℕ) : ℝ))) =
      (mmnG n ε θ)⁻¹ * ((n : ℝ) * (((n : ℝ) * (1 - ε)) ^ n / (n.factorial : ℝ)) *
        ∫ t in Set.Iic θ, mmnG n ε t) by
      rw [← mmnG_mul_sum_eq_integral_Iic (n := n) hε θ, inv_mul_cancel_left₀ hG_ne],
    mmnStationaryMeasure_real_singleton hlam_pos hmu hstab n, mmnErlangWeight_of_le le_rfl,
    hdiv_mu]
  ring

/-- Exact steady-state idle-server probability
`ℙ(r_n > 0) = n ℙ(q_n = n) ∫_{(-∞, 0]} G_n(t) dt`. -/
theorem mmn_prob_idle_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} =
      (n : ℝ) * (mmnStationaryMeasure n lam mu).real {n} *
        ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := by
  have h := setIntegral_exp_mmnIdle_pos hmu hε hlam 0
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, mmnG_zero, inv_one]
    at h
  exact h

/-- Exact steady-state waiting-customer probability `ℙ(w_n > 0) = ((1 - ε) / ε) ℙ(q_n = n)`. -/
theorem mmn_prob_waiting_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q} =
      ((1 - ε) / ε) * (mmnStationaryMeasure n lam mu).real {n} := by
  have hpart := mmn_prob_waiting_add_prob_eq_n_add_prob_idle n lam mu
  have hidle := mmn_prob_idle_pos (n := n) hmu hε hlam
  set I₀ : ℝ := ∫ t in Set.Iic (0 : ℝ), mmnG n ε t
  have hden_pos : 0 < 1 / ε + (n : ℝ) * I₀ :=
    add_pos (div_pos zero_lt_one hε.1)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (mmnG_integral_Iic_pos hε 0))
  have h1 : (1 / ε + (n : ℝ) * I₀) * (mmnStationaryMeasure n lam mu).real {n} = 1 := by
    rw [mmn_prob_eq_n hmu hε hlam, mul_inv_cancel₀ hden_pos.ne']
  rw [show (1 - ε) / ε = 1 / ε - 1 by have := hε.1.ne'; field_simp]; linarith

/-- Closed-form ratio `ℙ(r_n > 0) = (n ε ∫_{(-∞, 0]} G_n) / (1 + n ε ∫_{(-∞, 0]} G_n)`. -/
theorem mmn_prob_idle_eq_div {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} =
      ((n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t) /
        (1 + (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t) := by
  rw [mmn_prob_idle_pos hmu hε hlam, mmn_prob_eq_n hmu hε hlam]
  have hI₀ : 0 < ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := mmnG_integral_Iic_pos hε 0
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < ε := hε.1
  have h1 : 1 / ε + (n : ℝ) * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t ≠ 0 := by positivity
  have h2 : 1 + (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t ≠ 0 := by positivity
  field_simp [hε_pos.ne', h1, h2]

/-- Closed-form complement `1 - ℙ(r_n > 0) = 1 / (1 + n ε ∫_{(-∞, 0]} G_n)`. -/
theorem mmn_one_sub_prob_idle {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    1 - (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} =
      1 / (1 + (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t) := by
  rw [mmn_prob_idle_eq_div hmu hε hlam]
  have hI₀ : 0 < ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := mmnG_integral_Iic_pos hε 0
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < ε := hε.1
  have h2 : 1 + (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t ≠ 0 := by positivity
  field_simp [h2]; ring

/-- Strict positivity of `ℙ(r_n > 0)` in the heavy-traffic parametrization. -/
theorem mmn_measureReal_idle_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} := by
  rw [mmn_prob_idle_pos hmu hε hlam]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (mmn_prob_eq_n_pos hmu hε hlam))
    (mmnG_integral_Iic_pos hε 0)

/-- Nonvanishing measure of `{q | 0 < mmnIdle n q}` under `mmnStationaryMeasure`. -/
theorem mmn_measure_idle_ne_zero {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    mmnStationaryMeasure n lam mu {q : ℕ | 0 < mmnIdle n q} ≠ 0 := fun h0 ↦ by
  have hpos := mmn_measureReal_idle_pos (n := n) hmu hε hlam
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

/-- Strict positivity of `ℙ(w_n > 0)` in the heavy-traffic parametrization. -/
theorem mmn_measureReal_waiting_pos {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q} := by
  rw [mmn_prob_waiting_pos hmu hε hlam]
  exact mul_pos (div_pos (sub_pos.mpr hε.2) hε.1) (mmn_prob_eq_n_pos hmu hε hlam)

/-- Nonvanishing measure of `{q | 0 < mmnWaiting n q}` under `mmnStationaryMeasure`. -/
theorem mmn_measure_waiting_ne_zero {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    mmnStationaryMeasure n lam mu {q : ℕ | 0 < mmnWaiting n q} ≠ 0 := fun h0 ↦ by
  have hpos := mmn_measureReal_waiting_pos (n := n) hmu hε hlam
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Conditional MGF of idle servers**: for all `θ : ℝ`,
`𝔼[exp(θ r_n) | r_n > 0] = G_n(θ)⁻¹ * (∫_{(-∞, 0]} G_n)⁻¹ * ∫_{(-∞, θ]} G_n`. -/
theorem mmn_cond_mgf_idle {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (θ : ℝ) :
    ∫ q, Real.exp (θ * (mmnIdle n q : ℝ))
      ∂((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnIdle n q}]) =
      (mmnG n ε θ)⁻¹ * (∫ t in Set.Iic (0 : ℝ), mmnG n ε t)⁻¹ *
        (∫ t in Set.Iic θ, mmnG n ε t) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, mmn_prob_idle_pos hmu hε hlam, setIntegral_exp_mmnIdle_pos hmu hε hlam θ]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hνn_ne : (mmnStationaryMeasure n lam mu).real {n} ≠ 0 := (mmn_prob_eq_n_pos hmu hε hlam).ne'
  have hI0_ne : (∫ t in Set.Iic (0 : ℝ), mmnG n ε t) ≠ 0 := (mmnG_integral_Iic_pos hε 0).ne'
  have hG_ne : mmnG n ε θ ≠ 0 := (mmnG_pos n ε θ).ne'
  field_simp [hn_ne, hνn_ne, hI0_ne, hG_ne]

private lemma mmn_cond_waiting_real_singleton_of_le {n : ℕ} {lam mu : ℝ} {q : ℕ} (hq : q ≤ n) :
    ((mmnStationaryMeasure n lam mu)[|{q' : ℕ | 0 < mmnWaiting n q'}]).real {q} = 0 := by
  have hempty : {q' : ℕ | 0 < mmnWaiting n q'} ∩ {q} = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr (by simp [hq]))
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hempty, measure_empty, mul_zero,
    ENNReal.toReal_zero]

private lemma mmn_cond_waiting_real_singleton_add {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (k : ℕ) :
    ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real {n + 1 + k} =
      ε * (1 - ε) ^ k := by
  obtain ⟨hlam_pos, hstab, _, hdiv_nmu⟩ := mmn_param_identities (n := n) hmu hε hlam
  have hinter : {q : ℕ | 0 < mmnWaiting n q} ∩ {n + 1 + k} = {n + 1 + k} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (by simp; omega))
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, mmn_prob_waiting_pos hmu hε hlam,
    show n + 1 + k = n + (k + 1) by omega,
    mmnStationaryMeasure_real_singleton hlam_pos hmu hstab (n + (k + 1)), mmnErlangWeight_add_left,
    hdiv_nmu]
  have hνn : (mmnStationaryMeasure n lam mu).real {n} =
      ((lam / mu) ^ n / (n.factorial : ℝ)) / ∑' m : ℕ, mmnErlangWeight n lam mu m := by
    rw [mmnStationaryMeasure_real_singleton hlam_pos hmu hstab n, mmnErlangWeight_of_le le_rfl]
  have hνn_ne : (mmnStationaryMeasure n lam mu).real {n} ≠ 0 := (mmn_prob_eq_n_pos hmu hε hlam).ne'
  have h1e : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have hε0 : ε ≠ 0 := hε.1.ne'
  rw [show ((lam / mu) ^ n / (n.factorial : ℝ) * (1 - ε) ^ (k + 1)) /
      (∑' m : ℕ, mmnErlangWeight n lam mu m) =
      (mmnStationaryMeasure n lam mu).real {n} * (1 - ε) ^ (k + 1) by rw [hνn]; ring, pow_succ]
  field_simp [hνn_ne, h1e, hε0]

private lemma integrable_and_integral_mmn_cond_waiting {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {f : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ ε * (1 - ε) ^ k * ‖f (n + 1 + k)‖)) :
    Integrable f ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]) ∧
      ∫ q, f q ∂((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]) =
        ∑' k : ℕ, ε * (1 - ε) ^ k * f (n + 1 + k) := by
  set μc := (mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]
  have : IsProbabilityMeasure μc :=
    cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu hε hlam)
  have hsum_all : Summable (fun q : ℕ ↦ (μc {q}).toReal * ‖f q‖) := by
    rw [← summable_nat_add_iff (n + 1)]
    exact hsum.congr fun k ↦ by
      rw [show k + (n + 1) = n + 1 + k by omega, ← measureReal_def,
        mmn_cond_waiting_real_singleton_add hmu hε hlam k]
  have hint : Integrable f μc := by
    rw [← Measure.sum_smul_dirac μc]
    exact (integrable_sum_dirac_iff fun q ↦ measure_ne_top μc {q}).mpr hsum_all
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]; simp only [smul_eq_mul]
  have hsum_val : Summable (fun q : ℕ ↦ μc.real {q} * f q) :=
    Summable.of_norm_bounded (hsum_all.congr fun q ↦ by rw [← measureReal_def]) fun q ↦ by
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
  rw [← hsum_val.sum_add_tsum_nat_add (n + 1),
    Finset.sum_eq_zero fun q hq ↦ by
      rw [mmn_cond_waiting_real_singleton_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)),
        zero_mul], zero_add]
  exact tsum_congr fun k ↦ by
    rw [show k + (n + 1) = n + 1 + k by omega, mmn_cond_waiting_real_singleton_add hmu hε hlam k]

private lemma geom_mgf_algebra {ε θ : ℝ} (hε0 : ε ≠ 0) (hr1 : (1 - ε) * Real.exp θ < 1) :
    ε * Real.exp θ * (1 - (1 - ε) * Real.exp θ)⁻¹ =
      1 / (1 - (1 / ε) * (1 - Real.exp (-θ))) := by
  have h1r : 1 - (1 - ε) * Real.exp θ ≠ 0 := (sub_pos.mpr hr1).ne'
  have hexp_mul : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : (ε * Real.exp θ) * (1 - (1 / ε) * (1 - Real.exp (-θ))) =
      1 - (1 - ε) * Real.exp θ := by
    calc (ε * Real.exp θ) * (1 - (1 / ε) * (1 - Real.exp (-θ)))
        = ε * Real.exp θ - (ε * (1 / ε)) * Real.exp θ * (1 - Real.exp (-θ)) := by ring
      _ = ε * Real.exp θ - Real.exp θ * (1 - Real.exp (-θ)) := by
          rw [mul_one_div_cancel hε0, one_mul]
      _ = 1 - (1 - ε) * Real.exp θ := by linear_combination hexp_mul
  have hden2 : 1 - (1 / ε) * (1 - Real.exp (-θ)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod; exact h1r hprod.symm
  rw [eq_div_iff hden2, mul_right_comm, hprod, mul_inv_cancel₀ h1r]

/-- **Conditional MGF of waiting customers**: for all `θ < log (1 / (1 - ε))`, `exp (θ * w_n)` is
conditionally integrable given `w_n > 0` and
`𝔼[exp(θ w_n) | w_n > 0] = 1 / (1 - (1 / ε) * (1 - exp(-θ)))`. -/
theorem mmn_cond_mgf_waiting {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {θ : ℝ} (hθ : θ < Real.log (1 / (1 - ε))) :
    Integrable (fun q : ℕ ↦ Real.exp (θ * (mmnWaiting n q : ℝ)))
        ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]) ∧
      ∫ q, Real.exp (θ * (mmnWaiting n q : ℝ))
        ∂((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]) =
        1 / (1 - (1 / ε) * (1 - Real.exp (-θ))) := by
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hexp_lt : Real.exp θ < 1 / (1 - ε) := by
    have h1 := Real.exp_lt_exp.mpr hθ; rwa [Real.exp_log (div_pos zero_lt_one h1e_pos)] at h1
  have hr0 : 0 ≤ (1 - ε) * Real.exp θ := by positivity
  have hr1 : (1 - ε) * Real.exp θ < 1 :=
    (mul_lt_mul_of_pos_left hexp_lt h1e_pos).trans_eq (mul_one_div_cancel h1e_pos.ne')
  let f : ℕ → ℝ := fun q ↦ Real.exp (θ * (mmnWaiting n q : ℝ))
  have hterm (k : ℕ) : ε * (1 - ε) ^ k * f (n + 1 + k) =
      (ε * Real.exp θ) * ((1 - ε) * Real.exp θ) ^ k := by
    dsimp only [f]
    rw [show n + 1 + k = n + (k + 1) by omega, mmnWaiting_add_left,
      show θ * ((k + 1 : ℕ) : ℝ) = θ + (k : ℝ) * θ by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul]
    conv_rhs => rw [mul_pow]
    ring
  have hsum_norm : Summable (fun k : ℕ ↦ ε * (1 - ε) ^ k * ‖f (n + 1 + k)‖) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (ε * Real.exp θ)).congr fun k ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← hterm k]
  obtain ⟨hint, heq⟩ := integrable_and_integral_mmn_cond_waiting hmu hε hlam hsum_norm
  refine ⟨hint, ?_⟩
  rw [heq, tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  exact geom_mgf_algebra hε.1.ne' hr1

/-! ### Support Cutoff (Remark 2) and Unconditional Centered Idle-Server MGF Bound -/

/-- **Pre-limit idle-server support cutoff**: for `n ≥ 1`, `ε < 1`, and every
`x > √(n (1 - ε))`, `ℙ(η_n \tilde r_n > x) = 0`. -/
theorem mmn_prob_scaled_centeredIdle_gt_eq_zero {n : ℕ} [NeZero n] (lam mu : ℝ) {ε x : ℝ}
    (hε : ε < 1) (hx : Real.sqrt ((n : ℝ) * (1 - ε)) < x) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} = 0 := by
  have ha : 0 < (n : ℝ) * (1 - ε) := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε)
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * (1 - ε)) := Real.sqrt_pos.mpr ha
  have hempty : {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (mul_le_mul_of_nonneg_left (mmnCenteredIdle_le n ε q) (mmnEta_nonneg n ε)).trans
      (by rw [mmnEta_def, one_div_mul_eq_div, div_le_iff₀ hsqrt_pos]
          nlinarith [Real.mul_self_sqrt ha.le])
  rw [hempty, measureReal_empty]

/-- **Unconditional two-sided Gronwall MGF upper bound for `\tilde r_n`**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and ALL `θ : ℝ`,
`∫ q, exp(θ * mmnCenteredIdle n ε q) ∂π_n ≤ exp(n (1 - ε) (exp(-θ) + θ - 1))`. -/
theorem mmn_mgf_centeredIdle_le {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (θ : ℝ) :
    ∫ q, Real.exp (θ * mmnCenteredIdle n ε q) ∂(mmnStationaryMeasure n lam mu) ≤
      Real.exp ((n : ℝ) * (1 - ε) * (Real.exp (-θ) + θ - 1)) := by
  obtain ⟨hlam_pos, hstab, hdiv_mu, _⟩ := mmn_param_identities (n := n) hmu hε hlam
  set ν := mmnStationaryMeasure n lam mu
  set a : ℝ := (n : ℝ) * (1 - ε)
  set Z : ℝ := ∑' m : ℕ, mmnErlangWeight n lam mu m
  have hZ_pos : 0 < Z := tsum_mmnErlangWeight_pos hlam_pos hmu hstab
  have hνn : ν.real {n} = (a ^ n / (n.factorial : ℝ)) / Z := by
    rw [mmnStationaryMeasure_real_singleton hlam_pos hmu hstab n, mmnErlangWeight_of_le le_rfl,
      hdiv_mu]
  let H : ℝ → ℝ := fun t ↦ (ν.real {n} / ε) * mmnG n ε t +
    (1 / Z) * (mmnG n ε t * ∑ k ∈ Finset.range n,
      (a ^ k / (k.factorial : ℝ)) * Real.exp (t * ((n - k : ℕ) : ℝ)))
  have hH_eq (t : ℝ) : H t = mmnG n ε t * ∫ q, Real.exp (t * (mmnIdle n q : ℝ)) ∂ν := by
    set s : Set ℕ := {q : ℕ | 0 < mmnIdle n q}
    have hs_meas : MeasurableSet s := MeasurableSet.of_discrete
    rw [← integral_add_compl hs_meas (integrable_exp_mul_mmnIdle n lam mu t),
      setIntegral_exp_mmnIdle_pos hmu hε hlam t]
    have h_on_compl : ∫ q in sᶜ, Real.exp (t * (mmnIdle n q : ℝ)) ∂ν = ν.real {n} / ε := by
      have hcongr : Set.EqOn (fun q : ℕ ↦ Real.exp (t * (mmnIdle n q : ℝ)))
          (fun _ ↦ (1 : ℝ)) sᶜ := fun q hq ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mmnIdle_pos_iff, not_lt, s] at hq
        simp [mmnIdle_of_le hq]
      rw [setIntegral_congr_fun hs_meas.compl hcongr, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_compl hs_meas, probReal_univ]
      have hpart := mmn_prob_waiting_add_prob_eq_n_add_prob_idle n lam mu
      have hw := mmn_prob_waiting_pos (n := n) hmu hε hlam
      have h1 : ((1 - ε) / ε) * ν.real {n} + ν.real {n} = ν.real {n} / ε := by
        have := hε.1.ne'; field_simp; ring
      linarith
    rw [h_on_compl]; dsimp only [H]
    rw [mmnG_mul_sum_eq_integral_Iic (n := n) hε t, hνn]
    have hG_ne : mmnG n ε t ≠ 0 := (mmnG_pos n ε t).ne'
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'
    dsimp only [a]; field_simp [hG_ne, hZ_ne]; ring
  have hH_zero : H 0 = 1 := by rw [hH_eq 0, mmnG_zero, one_mul]; simp [probReal_univ]
  have hH_deriv (t : ℝ) : HasDerivAt H
      ((ν.real {n} * a / ε) * (Real.exp (-t) - 1) * mmnG n ε t) t := by
    have hdG : HasDerivAt (mmnG n ε) ((-(n : ℝ) + a * Real.exp (-t)) * mmnG n ε t) t := by
      have hd := hasDerivAt_exp_linear_sub_exp (n : ℝ) a t
      rwa [show (fun u ↦ Real.exp (-(n : ℝ) * u - a * (Real.exp (-u) - 1))) = mmnG n ε from
        (funext (mmnG_eq_exp_sub n ε)).symm, ← mmnG_eq_exp_sub n ε t] at hd
    refine ((hdG.const_mul (ν.real {n} / ε)).add
      ((hasDerivAt_mmnG_mul_sum n ε t).const_mul (1 / Z))).congr_deriv ?_
    have hε0 : ε ≠ 0 := hε.1.ne'; have hZ0 : Z ≠ 0 := hZ_pos.ne'
    rw [hνn]; dsimp only [a]; field_simp [hε0, hZ0]; ring
  have hH_diff : Differentiable ℝ H := fun t ↦ (hH_deriv t).differentiableAt
  have hc_pos : 0 < ν.real {n} * a / ε :=
    div_pos (mul_pos (mmn_prob_eq_n_pos hmu hε hlam)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε.2))) hε.1
  have hH_le_one : H θ ≤ 1 := by
    rcases le_total θ 0 with hθ0 | h0θ
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Iic (0 : ℝ)) hH_diff.continuous.continuousOn
        hH_diff.differentiableOn fun t ht ↦ by
          rw [(hH_deriv t).deriv]
          have ht0 : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
          exact mul_nonneg (mul_nonneg hc_pos.le
            (sub_nonneg.mpr (Real.one_le_exp (by linarith)))) (mmnG_pos n ε t).le
      simpa only [hH_zero] using hmono hθ0 (Set.mem_Iic.mpr le_rfl) hθ0
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hH_diff.continuous.continuousOn
        hH_diff.differentiableOn fun t ht ↦ by
          rw [(hH_deriv t).deriv]
          have h0t : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos.le
            (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))) (mmnG_pos n ε t).le
      simpa only [hH_zero] using hanti (Set.mem_Ici.mpr le_rfl) h0θ h0θ
  have h_center_eq : ∫ q, Real.exp (θ * mmnCenteredIdle n ε q) ∂ν =
      Real.exp (-(n : ℝ) * ε * θ) * ∫ q, Real.exp (θ * (mmnIdle n q : ℝ)) ∂ν := by
    rw [show (fun q : ℕ ↦ Real.exp (θ * mmnCenteredIdle n ε q)) =
      fun q : ℕ ↦ Real.exp (-(n : ℝ) * ε * θ) * Real.exp (θ * (mmnIdle n q : ℝ)) from
      funext fun q ↦ by rw [← Real.exp_add, mmnCenteredIdle_def]; congr 1; ring,
      integral_const_mul]
  have hH_prod : Real.exp (a * (Real.exp (-θ) + θ - 1)) * H θ =
      ∫ q, Real.exp (θ * mmnCenteredIdle n ε q) ∂ν := by
    rw [hH_eq θ, h_center_eq, mmnG_def, ← mul_assoc]
    congr 1; rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  exact hH_prod ▸ (mul_le_mul_of_nonneg_left hH_le_one (Real.exp_pos _).le).trans_eq (mul_one _)

/-! ### Heavy-Traffic Waiting-Customer Asymptotics, Tail Bounds, and Large Deviations -/

private lemma eps_lt_log_one_div_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ε < Real.log (1 / (1 - ε)) := by
  have hlt_exp : 1 - ε < Real.exp (-ε) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hε.1.ne')
  have hdiv : Real.exp ε < 1 / (1 - ε) := by
    have h1 := one_div_lt_one_div_of_lt (sub_pos.mpr hε.2) hlt_exp
    rwa [one_div, ← Real.exp_neg, neg_neg] at h1
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos ε) hdiv

/-- **Many-server heavy-traffic conditional MGF convergence of waiting customers**: for any
`ε : ℕ → ℝ` with `ε_n → 0` and `∀ᶠ n in atTop, 1 ≤ n ∧ ε_n ∈ (0, 1)`, and any `θ < 1`,
`𝔼[exp(θ ε_n w_n) | w_n > 0] → 1 / (1 - θ)`. -/
theorem mmn_waiting_cond_mgf_tendsto {mu : ℝ} (hmu : 0 < mu) {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0)) (hε_ev : ∀ᶠ n in atTop, 1 ≤ n ∧ ε n ∈ Set.Ioo 0 1)
    {θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun n : ℕ ↦ ∫ q, Real.exp (θ * ε n * (mmnWaiting n q : ℝ))
      ∂((mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε n)) mu)[|{q | 0 < mmnWaiting n q}]))
      atTop (𝓝 (1 / (1 - θ))) := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -θ * u) (-θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-θ)
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-θ * u)) θ 0 := by
    simpa using hlin.exp.const_sub 1
  have hslope : Tendsto (fun u : ℝ ↦ (1 / u) * (1 - Real.exp (-θ * u))) (𝓝[≠] 0) (𝓝 θ) := by
    simpa [one_div, smul_eq_mul] using hd.tendsto_slope_zero
  have hε_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, hε_ev.mono fun _ hn ↦ hn.2.1.ne'⟩
  have hfrac : Tendsto (fun n : ℕ ↦ 1 / (1 - (1 / ε n) * (1 - Real.exp (-(θ * ε n)))))
      atTop (𝓝 (1 / (1 - θ))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      ((hslope.comp hε_nhds).congr fun n ↦ by simp [Function.comp_apply, neg_mul]))
      (sub_ne_zero.mpr hθ.ne')
  refine hfrac.congr' (hε_ev.mono fun n ⟨hn1, hεn⟩ ↦ ?_)
  have : NeZero n := ⟨by omega⟩
  exact ((mmn_cond_mgf_waiting hmu hεn rfl
    ((mul_lt_of_lt_one_left hεn.1 hθ).trans (eps_lt_log_one_div_one_sub hεn))).2).symm

/-- **Conditional distributional convergence of `[ε_{n+1} w_{n+1} | w_{n+1} > 0]` to `Exp(1)`**:
via Curtiss's MGF continuity theorem, the scaled conditional waiting-customer count converges in
distribution to `expMeasure 1` as `n → ∞`. -/
theorem mmn_waiting_cond_tendstoInDistribution {mu : ℝ} (hmu : 0 < mu) {ε : ℕ → ℝ}
    (hε_mem : ∀ n, ε (n + 1) ∈ Set.Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    have : ∀ n, IsProbabilityMeasure
      ((mmnStationaryMeasure (n + 1) (((n + 1 : ℕ) : ℝ) * mu * (1 - ε (n + 1))) mu)[|{q : ℕ |
        0 < mmnWaiting (n + 1) q}]) := fun n ↦
      cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu (hε_mem n) rfl)
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution
      (fun n (q : ℕ) ↦ ε (n + 1) * (mmnWaiting (n + 1) q : ℝ)) atTop id
      (fun n ↦ (mmnStationaryMeasure (n + 1)
        (((n + 1 : ℕ) : ℝ) * mu * (1 - ε (n + 1))) mu)[|{q : ℕ | 0 < mmnWaiting (n + 1) q}])
      (expMeasure 1) := by
  have : ∀ n, IsProbabilityMeasure
    ((mmnStationaryMeasure (n + 1) (((n + 1 : ℕ) : ℝ) * mu * (1 - ε (n + 1))) mu)[|{q : ℕ |
      0 < mmnWaiting (n + 1) q}]) := fun n ↦
    cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu (hε_mem n) rfl)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine tendstoInDistribution_of_tendsto_mgf (δ := 1 / 2)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id (by norm_num)
    (fun t ht ↦ (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr
      (by linarith [ht.2]))
    (fun t ht ↦ Eventually.of_forall fun n ↦ ?_) (fun t ht ↦ ?_)
  · simpa only [mul_assoc] using (mmn_cond_mgf_waiting hmu (hε_mem n) rfl
      ((mul_lt_of_lt_one_left (hε_mem n).1 (by linarith [ht.2])).trans
        (eps_lt_log_one_div_one_sub (hε_mem n)))).1
  · have ht1 : t < 1 := by linarith [ht.2]
    rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one ht1]
    exact ((mmn_waiting_cond_mgf_tendsto hmu hε_lim
      ((eventually_ge_atTop 1).mono fun m hm ↦ ⟨hm, by
        simpa [Nat.sub_add_cancel hm] using hε_mem (m - 1)⟩) ht1).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp only [Function.comp_apply, mgf, mul_assoc]

/-- Exact geometric conditional survival probability
`ℙ(w_n ≥ m | w_n > 0) = (1 - ε) ^ (m - 1)` for every integer `m ≥ 1`. -/
theorem mmn_cond_waiting_ge_nat {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {m : ℕ} (hm : 1 ≤ m) :
    ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
      {q : ℕ | m ≤ mmnWaiting n q} = (1 - ε) ^ (m - 1) := by
  set μc := (mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]
  have : IsProbabilityMeasure μc :=
    cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu hε hlam)
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Nat.add_sub_cancel_left]
  let f : ℕ → ℝ := {q : ℕ | 1 + m₀ ≤ mmnWaiting n q}.indicator 1
  have h1e0 : 0 ≤ 1 - ε := (sub_pos.mpr hε.2).le
  have hsum_norm : Summable (fun k : ℕ ↦ ε * (1 - ε) ^ k * ‖f (n + 1 + k)‖) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg hε.1.le (pow_nonneg h1e0 k)) (norm_nonneg _))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one h1e0 (by linarith [hε.1])).mul_left ε)
    have hle1 : ‖f (n + 1 + k)‖ ≤ 1 := by
      dsimp only [f]; by_cases hk : n + 1 + k ∈ {q : ℕ | 1 + m₀ ≤ mmnWaiting n q} <;> simp [hk]
    exact mul_le_of_le_one_right (mul_nonneg hε.1.le (pow_nonneg h1e0 k)) hle1
  obtain ⟨_, hint_eq⟩ := integrable_and_integral_mmn_cond_waiting hmu hε hlam hsum_norm
  rw [← integral_indicator_one (μ := μc) MeasurableSet.of_discrete, hint_eq]
  have hg_sum : Summable (fun k : ℕ ↦ ε * (1 - ε) ^ k * f (n + 1 + k)) :=
    Summable.of_norm_bounded hsum_norm fun k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hε.1.le (pow_nonneg h1e0 k))]
  rw [← hg_sum.sum_add_tsum_nat_add m₀,
    Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k < m₀ := Finset.mem_range.mp hk
      have hnot : n + 1 + k ∉ {q : ℕ | 1 + m₀ ≤ mmnWaiting n q} := by
        simp [show n + 1 + k = n + (k + 1) by omega]; omega
      simp [f, Set.indicator_of_notMem hnot], zero_add]
  have htail (j : ℕ) : ε * (1 - ε) ^ (j + m₀) * f (n + 1 + (j + m₀)) =
      (ε * (1 - ε) ^ m₀) * (1 - ε) ^ j := by
    have hmem : n + 1 + (j + m₀) ∈ {q : ℕ | 1 + m₀ ≤ mmnWaiting n q} := by
      simp [show n + 1 + (j + m₀) = n + (j + m₀ + 1) by omega]; omega
    simp only [f, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, pow_add]; ring
  rw [tsum_congr htail, tsum_mul_left, tsum_geometric_of_lt_one h1e0 (by linarith [hε.1]),
    show 1 - (1 - ε) = ε by ring]
  have hε0 : ε ≠ 0 := hε.1.ne'; field_simp [hε0]

/-- **Sharp conditional waiting-customer tail bounds**: for `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)`,
`lam = n * mu * (1 - ε)`, `θ_n = (1 / ε) log (1 / (1 - ε))`, and every `x > 0` (hence every
`x > ε`),
`exp(-θ_n x) ≤ ℙ(ε w_n ≥ x | w_n > 0) ≤ (1 / (1 - ε)) exp(-θ_n x)`. -/
theorem mmn_waiting_cond_tail_bounds {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {x : ℝ} (hx : 0 < x) :
    Real.exp (-((1 / ε) * Real.log (1 / (1 - ε))) * x) ≤
        ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
          {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} ∧
      ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
          {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} ≤
        (1 / (1 - ε)) * Real.exp (-((1 / ε) * Real.log (1 / (1 - ε))) * x) := by
  have hxε : 0 < x / ε := div_pos hx hε.1
  set m : ℕ := Nat.ceil (x / ε)
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hxε)
  have hset : {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} = {q : ℕ | m ≤ mmnWaiting n q} := by
    ext q; simp only [Set.mem_ofPred_eq]; rw [mul_comm, ← div_le_iff₀ hε.1, Nat.ceil_le]
  rw [hset, mmn_cond_waiting_ge_nat hmu hε hlam hm_pos]
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1e_div_pos : 0 < 1 / (1 - ε) := div_pos zero_lt_one h1e_pos
  have hlog_pos : 0 < Real.log (1 / (1 - ε)) :=
    Real.log_pos (by rw [one_lt_div h1e_pos]; linarith [hε.1])
  have hpow_eq : (1 - ε) ^ (m - 1) =
      Real.exp (-(((m - 1 : ℕ) : ℝ) * Real.log (1 / (1 - ε)))) := by
    symm; rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log h1e_pos]
  have hm_lo : x / ε - 1 ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith [Nat.le_ceil (x / ε)]
  have hm_hi : ((m - 1 : ℕ) : ℝ) ≤ x / ε := by
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith [(Nat.ceil_lt_add_one hxε.le).le]
  rw [hpow_eq]; have hε0 : ε ≠ 0 := hε.1.ne'
  refine ⟨Real.exp_le_exp.mpr ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hm_hi hlog_pos.le
    have h1 : (x / ε) * Real.log (1 / (1 - ε)) = ((1 / ε) * Real.log (1 / (1 - ε))) * x := by
      field_simp [hε0]
    linarith
  · conv_rhs => lhs; rw [← Real.exp_log h1e_div_pos]
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hm_lo hlog_pos.le
    have h1 : (x / ε - 1) * Real.log (1 / (1 - ε)) =
        ((1 / ε) * Real.log (1 / (1 - ε))) * x - Real.log (1 / (1 - ε)) := by field_simp [hε0]
    linarith

/-- **General refutation of the unadjusted lower-bound prefactor `(1 - ε)⁻²`**: for every `n ≥ 1`,
`0 < mu`, `ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and `x > ε`, the conditional tail probability is
strictly smaller than `(1 / (1 - ε) ^ 2) exp(-θ_n x)`. -/
theorem mmn_waiting_cond_tail_lt_paper_lowerbound {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {x : ℝ} (hx : ε < x) :
    ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
      {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} <
      (1 / (1 - ε) ^ 2) * Real.exp (-((1 / ε) * Real.log (1 / (1 - ε))) * x) := by
  have hup := (mmn_waiting_cond_tail_bounds (n := n) hmu hε hlam (hε.1.trans hx)).2
  have h1e_gt_one : 1 < 1 / (1 - ε) := (one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])
  have hpref_lt : 1 / (1 - ε) < 1 / (1 - ε) ^ 2 := by
    simpa [one_div] using lt_self_pow₀ h1e_gt_one (by norm_num : 1 < 2)
  exact hup.trans_lt (mul_lt_mul_of_pos_right hpref_lt (Real.exp_pos _))

/-- **Concrete counterexample (`n = 2, mu = 1, ε = 1 / 5, x = 3 / 10`) to the `(1 - ε)⁻²`
conditional waiting-customer tail lower-bound prefactor**. -/
theorem exists_mmn_counterexample_waiting_lowerbound :
    ∃ (n : ℕ) (_ : NeZero n) (lam mu ε x : ℝ),
      0 < mu ∧ ε ∈ Set.Ioo 0 1 ∧ lam = (n : ℝ) * mu * (1 - ε) ∧ ε < x ∧
      ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
        {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} <
        (1 / (1 - ε) ^ 2) * Real.exp (-((1 / ε) * Real.log (1 / (1 - ε))) * x) :=
  ⟨2, inferInstance, 8 / 5, 1, 1 / 5, 3 / 10, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, mmn_waiting_cond_tail_lt_paper_lowerbound (n := 2) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩

/-- **Conditional logarithmic large-deviation decay rate of waiting customers**:
`-(1 / x) log ℙ(ε w_n ≥ x | w_n > 0) → (1 / ε) log (1 / (1 - ε))` as `x → ∞`. -/
theorem mmn_waiting_large_deviation_cond {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log
      (((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
        {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)}))
      atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) := by
  set θ_n : ℝ := (1 / ε) * Real.log (1 / (1 - ε))
  set C : ℝ := Real.log (1 / (1 - ε))
  have h1e_div_pos : 0 < 1 / (1 - ε) := div_pos zero_lt_one (sub_pos.mpr hε.2)
  have hlo_lim : Tendsto (fun x : ℝ ↦ θ_n - C / x) atTop (𝓝 θ_n) := by
    simpa using (tendsto_const_nhds (x := θ_n)).sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  · obtain ⟨hlo, hhi⟩ := mmn_waiting_cond_tail_bounds (n := n) hmu hε hlam hx
    have hlog_hi : Real.log (((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
        {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)}) ≤ C - θ_n * x := by
      have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi
      rwa [Real.log_mul h1e_div_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
        show C + -θ_n * x = C - θ_n * x by ring] at h1
    have hmul := mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hx.le)
    rw [show x⁻¹ * (C - θ_n * x) = C / x - θ_n by have := hx.ne'; field_simp] at hmul
    rw [one_div]; linarith
  · obtain ⟨hlo, _⟩ := mmn_waiting_cond_tail_bounds (n := n) hmu hε hlam hx
    have hlog_lo : -θ_n * x ≤
        Real.log (((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
          {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)}) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
    have hmul := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hx.le)
    rw [show x⁻¹ * (-θ_n * x) = -θ_n by have := hx.ne'; field_simp] at hmul
    rw [one_div]; linarith

/-- **Unconditional logarithmic large-deviation decay rate of waiting customers**:
`-(1 / x) log ℙ(ε w_n ≥ x) → (1 / ε) log (1 / (1 - ε))` as `x → ∞`. -/
theorem mmn_waiting_large_deviation_uncond {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log
      ((mmnStationaryMeasure n lam mu).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)}))
      atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) := by
  set ν := mmnStationaryMeasure n lam mu
  set s : Set ℕ := {q : ℕ | 0 < mmnWaiting n q}
  have hp_pos : 0 < ν.real s := mmn_measureReal_waiting_pos hmu hε hlam
  have hcond_ld : Tendsto (fun x : ℝ ↦ -(1 / x) *
      Real.log ((ν[|s]).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)}))
      atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) :=
    mmn_waiting_large_deviation_cond (n := n) hmu hε hlam
  have hshift : Tendsto (fun x : ℝ ↦ -(Real.log (ν.real s) / x) +
      (-(1 / x) * Real.log ((ν[|s]).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})))
      atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) := by
    simpa using (((tendsto_const_nhds (x := Real.log (ν.real s))).div_atTop tendsto_id).neg).add
      hcond_ld
  refine hshift.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hsub : {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} ⊆ s := fun q hq ↦ by
    simp only [Set.mem_ofPred_eq, s] at hq ⊢; by_contra hnot
    have h0 : mmnWaiting n q = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hq; linarith
  have hcond_eq : (ν[|s]).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} =
      (ν.real s)⁻¹ * ν.real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} := by
    rw [measureReal_def, cond_apply MeasurableSet.of_discrete, Set.inter_eq_right.mpr hsub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  have hP_pos : 0 < (ν[|s]).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} :=
    (Real.exp_pos _).trans_le (mmn_waiting_cond_tail_bounds (n := n) hmu hε hlam hx).1
  have huncond_eq : ν.real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} =
      ν.real s * (ν[|s]).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)} := by
    rw [hcond_eq, mul_inv_cancel_left₀ hp_pos.ne']
  dsimp only; rw [huncond_eq, Real.log_mul hp_pos.ne' hP_pos.ne']; ring

/-- **Vanishing of unlogged waiting-customer tail ratios**: without `-log`, both
`(1 / x) ℙ(ε w_n ≥ x)` and `(1 / x) ℙ(ε w_n ≥ x | w_n > 0)` converge to `0` as `x → ∞`, whereas
`θ_n = (1 / ε) log (1 / (1 - ε)) > 0`. -/
theorem mmn_waiting_unlogged_ld_tendsto_zero {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    Tendsto (fun x : ℝ ↦ (1 / x) *
        (mmnStationaryMeasure n lam mu).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})
        atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (1 / x) *
        ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
          {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})
        atTop (𝓝 0) ∧
      0 < (1 / ε) * Real.log (1 / (1 - ε)) := by
  let ν := mmnStationaryMeasure n lam mu
  let μc := ν[|{q : ℕ | 0 < mmnWaiting n q}]
  have : IsProbabilityMeasure μc :=
    cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu hε hlam)
  have hinv_zero : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have hsqueeze (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
      Tendsto (fun x : ℝ ↦ (1 / x) * ρ.real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})
        atTop (𝓝 0) :=
    squeeze_zero'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        mul_nonneg (div_nonneg zero_le_one hx.le) measureReal_nonneg)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        mul_le_of_le_one_right (div_nonneg zero_le_one hx.le) measureReal_le_one)
      hinv_zero
  exact ⟨hsqueeze ν, hsqueeze μc, mul_pos (div_pos zero_lt_one hε.1)
    (Real.log_pos ((one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1])))⟩

/-- **Concrete counterexample (`n = 2, mu = 1, ε = 1 / 5`) refuting the unlogged waiting-customer
large-deviation ratio**. -/
theorem exists_mmn_counterexample_waiting_unlogged_ld :
    ∃ (n : ℕ) (_ : NeZero n) (lam mu ε : ℝ),
      0 < mu ∧ ε ∈ Set.Ioo 0 1 ∧ lam = (n : ℝ) * mu * (1 - ε) ∧
      ¬ Tendsto (fun x : ℝ ↦ (1 / x) *
          (mmnStationaryMeasure n lam mu).real {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})
          atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) ∧
      ¬ Tendsto (fun x : ℝ ↦ (1 / x) *
          ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnWaiting n q}]).real
            {q : ℕ | x ≤ ε * (mmnWaiting n q : ℝ)})
          atTop (𝓝 ((1 / ε) * Real.log (1 / (1 - ε)))) := by
  obtain ⟨h1, h2, hpos⟩ := mmn_waiting_unlogged_ld_tendsto_zero (n := 2) (lam := 8 / 5)
    (mu := 1) (ε := 1 / 5) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact ⟨2, inferInstance, 8 / 5, 1, 1 / 5, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun h ↦ hpos.ne' (tendsto_nhds_unique h h1), fun h ↦ hpos.ne' (tendsto_nhds_unique h h2)⟩

end Papers.arxiv_2306_10187

end

end
