module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Papers.arxiv_2301_08180.ConditionalVariational
public import Papers.arxiv_2301_08180.OptimalProb

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.ConditionalProbability
import Papers.arxiv_2301_08180.IBRateEquivalence
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Conditional Attempt Rate `a_p(s)`, Variational Characterization, and Derivative Formula

1D success tilt `C(s)`, variational minimizer `alohaMinAttemptRate` (`a_p(s)`) realizing the
contracted rate `alohaSuccessRateLIB` for `s ∈ [0, κ)`, its derivative identity on `(0, κ)`,
the exact derivative `a_p'(s_p)` at `s_p = alohaThroughputIB b p κ`, and the counterexample at
`κ = 1` to the source's missing denominator factor `∂_C^2 φ(0, 0)` from Wolfgang König and
Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of
bad events* (`arXiv:2301.08180v1`, `main.tex`). All results are
proved under standard Lean axioms.

## Main declarations

- **1D success tilt (`§3.2`, `\eqref{schar}`)**: `strictMono_alohaTiltedDerivC_zero`,
  `existsUnique_alohaTiltedDerivC_zero_eq`, `alohaSuccessTilt`,
  `alohaTiltedDerivC_zero_alohaSuccessTilt`, `alohaSuccessTilt_unique`,
  `alohaThroughputIB_mem_Ioo`, `alohaSuccessTilt_throughput`, `alohaSuccessTilt_ne_zero`,
  `alohaSuccessTilt_neg_of_lt`, `alohaSuccessTilt_pos_of_gt`, `continuousAt_alohaSuccessTilt`,
  `hasDerivAt_alohaSuccessTilt`.
- **Variational minimizer `a_p(s)` (`§1.4.4`, `§3.2`)**: `alohaMinAttemptRate`,
  `exists_exp_tilt_pos_of_ne_integral`, `alohaSuccessRateLIB_eq_klDiv_alohaTiltedProb`,
  `alohaMinAttemptRate_eq_of_isMin`, `alohaMinAttemptRate_eq_alohaTiltedDerivB`,
  `alohaMinAttemptRate_throughput`, `alohaZeroSuccessProb`, `alohaMinAttemptRate_zero`,
  `alohaMinAttemptRate_zero_sub`.
- **Derivative of `a_p(s)` (`\eqref{Min5}` and `main.tex:856`)**: `hasDerivAt_alohaMinAttemptRate`,
  `alohaTiltedDerivBC_zero_zero`, `deriv_alohaMinAttemptRate_throughput`,
  `alohaTiltedDerivCC_zero_zero_lt_one_at_one`,
  `not_deriv_alohaMinAttemptRate_throughput_eq_mul_deriv`.

## Source correspondence

- `main.tex`, §1.4.4: variational
  definition of `a_p(s)`.
- `main.tex`, §3.2 (`\label{sec-fewsuccesses}`, `\eqref{Min5}`,
  `main.tex:856`): 1D success tilt `C(s)`, characterization `a_p(s) = ∂_B φ(0, C(s))`, derivative
  formula `a_p'(s) = ∂_B ∂_C φ(0, C(s)) / ∂_C^2 φ(0, C(s))`, and evaluation at `s = s_p`.

## Formalization Notes

- At `main.tex:856`, the source writes `a_p'(s_p) = ∂_B ∂_C φ(0, 0) = p (d/dp) s_p`, omitting
  the denominator `∂_C^2 φ(0, 0)` from `\eqref{Min5}`. In fact
  `a_p'(s_p) = (p / ∂_C^2 φ(0, 0)) (d/dp) s_p`; at `κ = 1`, `0 < ∂_C^2 φ(0, 0) < 1`, so equality
  fails for every `p ≠ p_*` (`not_deriv_alohaMinAttemptRate_throughput_eq_mul_deriv`). Further
  errata for `Lemma 3.1` and `Theorem 1.15` are formalized in
  `ConditionalThroughputAnalysis.lean`. -/

public section
noncomputable section

namespace Papers.arxiv_2301_08180

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. 1D success tilt `C(s)` and its inverse-function derivative -/

/-- Strict monotonicity of `C ↦ alohaTiltedDerivC b p κ 0 C` for `0 < b`, `0 < p`, `1 ≤ κ`. -/
theorem strictMono_alohaTiltedDerivC_zero {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) : StrictMono (fun C ↦ alohaTiltedDerivC b p κ 0 C) :=
  strictMono_of_deriv_pos fun C ↦ by
    rw [(hasDerivAt_alohaTiltedDerivC_right b p κ 0 C).deriv]
    exact alohaTiltedDerivCC_pos hb hp hκ 0 C

/-- Existence and uniqueness of the 1D success tilt `C` solving `∂_C φ(0, C) = s` for
`s ∈ (0, κ)`. -/
theorem existsUnique_alohaTiltedDerivC_zero_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    ∃! C : ℝ, alohaTiltedDerivC b p κ 0 C = s := by
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  let q := fun k ↦ (poissonMeasure r).real {k}
  let f : ℝ → ℝ := fun C ↦ alohaTiltedDerivC b p κ 0 C
  have hf_mono := strictMono_alohaTiltedDerivC_zero hb hp hκ
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun C ↦
    (hasDerivAt_alohaTiltedDerivC_right b p κ 0 C).continuousAt
  have hf_bot : Tendsto f atBot (𝓝 0) := by
    have hnum_bot : Tendsto (fun C : ℝ ↦ ∑ k ∈ Finset.Iic κ,
        (k : ℝ) * q k * Real.exp ((0 + C) * (k : ℝ))) atBot (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Iic κ, (0 : ℝ) by simp]
      refine tendsto_finset_sum' _ fun k _ ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) tendsto_id)).const_mul ((k : ℝ) * q k)
    have hZ_ge : ∀ C : ℝ, q 0 ≤ alohaTiltedPartition b p κ 0 C := fun C ↦ by
      rw [alohaTiltedPartition_def]
      have h0 := Finset.single_le_sum (f := fun k ↦ q k * Real.exp ((0 + C) * (k : ℝ)))
        (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
      exact h0.trans (le_add_of_nonneg_right (tsum_nonneg fun _ ↦
        mul_nonneg measureReal_nonneg (Real.exp_pos _).le))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hnum_bot.div_const (q 0)) (fun C ↦ by
        rw [show f C = _ from alohaTiltedDerivC_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          measureReal_nonneg) (Real.exp_pos _).le) (alohaTiltedPartition_pos _ _ _ _ _).le)
      (fun C ↦ by
        rw [show f C = _ from alohaTiltedDerivC_def]
        dsimp only [q, r]; simp only [zero_add]
        exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (Real.exp_pos _).le)
          (poissonMeasure_real_singleton_pos 0 hr) (hZ_ge C))
  have hf_top : Tendsto f atTop (𝓝 (κ : ℝ)) := by
    let M : ℝ := (∑ k ∈ Finset.range κ, ((κ : ℝ) - (k : ℝ)) * q k) + (κ : ℝ)
    have hM_nonneg : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)) measureReal_nonneg)
      (Nat.cast_nonneg κ)
    have hqκ : 0 < q κ := poissonMeasure_real_singleton_pos κ hr
    have hIic : Finset.Iic κ = insert κ (Finset.range κ) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
    have h1_sub : 0 ≤ 1 - ∑ k ∈ Finset.Iic κ, q k := by
      dsimp only [q]
      rw [sub_nonneg, sum_measureReal_singleton (Finset.Iic κ) (μ := poissonMeasure r)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hdiff_le : ∀ C : ℝ, 0 ≤ C →
        0 ≤ (κ : ℝ) - f C ∧ (κ : ℝ) - f C ≤ (M / q κ) * Real.exp (-C) := fun C hC ↦ by
      have hZ_pos := alohaTiltedPartition_pos b p κ 0 C
      have hZ_eq : alohaTiltedPartition b p κ 0 C =
          (∑ k ∈ Finset.Iic κ, q k * Real.exp (C * (k : ℝ))) +
          (1 - ∑ k ∈ Finset.Iic κ, q k) := by
        rw [alohaTiltedPartition_eq_exp_add_sum]; dsimp only [q, r]
        have hsub : ∀ k ∈ Finset.Iic κ,
            q k * (Real.exp ((0 + C) * (k : ℝ)) - Real.exp (0 * (k : ℝ))) =
            q k * Real.exp (C * (k : ℝ)) - q k := fun _ _ ↦ by
          rw [zero_add, zero_mul, Real.exp_zero, mul_sub, mul_one]
        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Real.exp_zero, sub_self, mul_zero,
          Real.exp_zero]; ring
      have hnum_eq : (κ : ℝ) * alohaTiltedPartition b p κ 0 C -
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ)) =
          (∑ k ∈ Finset.range κ, ((κ : ℝ) - (k : ℝ)) * q k * Real.exp (C * (k : ℝ))) +
          (κ : ℝ) * (1 - ∑ k ∈ Finset.Iic κ, q k) := by
        have hdiff_sum : (κ : ℝ) * (∑ k ∈ Finset.Iic κ, q k * Real.exp (C * (k : ℝ))) -
            ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ)) =
            ∑ k ∈ Finset.range κ, ((κ : ℝ) - (k : ℝ)) * q k * Real.exp (C * (k : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hIic, Finset.sum_insert (by simp)]
          have hzero : (κ : ℝ) * (q κ * Real.exp (C * (κ : ℝ))) -
              (κ : ℝ) * q κ * Real.exp (C * (κ : ℝ)) = 0 := by ring
          rw [hzero, zero_add]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hZ_eq, mul_add]; linarith
      have hnum_nonneg : 0 ≤ (κ : ℝ) * alohaTiltedPartition b p κ 0 C -
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ)) := by
        rw [hnum_eq]
        exact add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg (mul_nonneg
          (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)) measureReal_nonneg)
          (Real.exp_pos _).le) (mul_nonneg (Nat.cast_nonneg κ) h1_sub)
      have hnum_le : (κ : ℝ) * alohaTiltedPartition b p κ 0 C -
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ)) ≤
          M * Real.exp (C * ((κ - 1 : ℕ) : ℝ)) := by
        rw [hnum_eq]; dsimp only [M]; rw [add_mul, Finset.sum_mul]
        refine add_le_add (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) hC))
          (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk).le))
            measureReal_nonneg)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg κ))
        have hexp1 := Real.one_le_exp (mul_nonneg hC (Nat.cast_nonneg (κ - 1)))
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.Iic κ, q k :=
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        linarith
      have hZ_low : q κ * Real.exp (C * (κ : ℝ)) ≤ alohaTiltedPartition b p κ 0 C := by
        rw [alohaTiltedPartition_def]
        exact ((Finset.single_le_sum (f := fun k ↦ q k * Real.exp ((0 + C) * (k : ℝ)))
          (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
          (Finset.mem_Iic.mpr le_rfl)).trans' (by simp)).trans
          (le_add_of_nonneg_right (tsum_nonneg fun _ ↦
            mul_nonneg measureReal_nonneg (Real.exp_pos _).le))
      have hdiff_eq : (κ : ℝ) - f C = ((κ : ℝ) * alohaTiltedPartition b p κ 0 C -
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ))) /
          alohaTiltedPartition b p κ 0 C := by
        dsimp only [f]; rw [alohaTiltedDerivC_def]; simp only [zero_add]
        rw [sub_div' hZ_pos.ne']
      rw [hdiff_eq]
      refine ⟨div_nonneg hnum_nonneg hZ_pos.le, ?_⟩
      calc ((κ : ℝ) * alohaTiltedPartition b p κ 0 C -
            ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (C * (k : ℝ))) /
            alohaTiltedPartition b p κ 0 C
          ≤ (M * Real.exp (C * ((κ - 1 : ℕ) : ℝ))) / (q κ * Real.exp (C * (κ : ℝ))) :=
            div_le_div₀ (mul_nonneg hM_nonneg (Real.exp_pos _).le) hnum_le
              (mul_pos hqκ (Real.exp_pos _)) hZ_low
        _ = (M / q κ) * Real.exp (-C) := by
            have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub hκ, Nat.cast_one]; ring
            rw [hκ_eq, mul_add, mul_one, Real.exp_add, Real.exp_neg]
            field_simp [hqκ.ne', (Real.exp_pos _).ne']
    simpa using tendsto_const_nhds (x := (κ : ℝ)) |>.sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (M / q κ))
        (eventually_ge_atTop 0 |>.mono fun C hC ↦ (hdiff_le C hC).1)
        (eventually_ge_atTop 0 |>.mono fun C hC ↦ (hdiff_le C hC).2))
  obtain ⟨C_lo, hC_lo⟩ := ((tendsto_order.mp hf_bot).2 s hs₀).exists
  obtain ⟨C_hi, hC_hi⟩ := ((tendsto_order.mp hf_top).1 s hsκ).exists
  have hle : C_lo ≤ C_hi := by
    by_contra hgt; linarith [hf_mono (not_le.mp hgt)]
  obtain ⟨C, _, hC⟩ := intermediate_value_Icc hle hf_cont.continuousOn ⟨hC_lo.le, hC_hi.le⟩
  exact ⟨C, hC, fun _ hC' ↦ hf_mono.injective (hC'.trans hC.symm)⟩

/-- Unique 1D success tilt `C(s)` solving `∂_C φ(0, C) = s` for `s ∈ (0, κ)` (and `0` outside). -/
def alohaSuccessTilt (b p : ℝ) (κ : ℕ) (s : ℝ) : ℝ :=
  if h : 0 < b ∧ 0 < p ∧ 1 ≤ κ ∧ 0 < s ∧ s < (κ : ℝ) then
    Classical.choose (existsUnique_alohaTiltedDerivC_zero_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

theorem alohaSuccessTilt_def {b p : ℝ} {κ : ℕ} {s : ℝ} :
    alohaSuccessTilt b p κ s =
      if h : 0 < b ∧ 0 < p ∧ 1 ≤ κ ∧ 0 < s ∧ s < (κ : ℝ) then
        Classical.choose
          (existsUnique_alohaTiltedDerivC_zero_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      else 0 := (rfl)

/-- Characterizing equation `∂_C φ(0, alohaSuccessTilt b p κ s) = s` for `s ∈ (0, κ)`. -/
@[simp, grind =] theorem alohaTiltedDerivC_zero_alohaSuccessTilt {b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    alohaTiltedDerivC b p κ 0 (alohaSuccessTilt b p κ s) = s := by
  have h : 0 < b ∧ 0 < p ∧ 1 ≤ κ ∧ 0 < s ∧ s < (κ : ℝ) := ⟨hb, hp, hκ, hs₀, hsκ⟩
  rw [alohaSuccessTilt_def, dite_eq_left h]
  exact (Classical.choose_spec
    (existsUnique_alohaTiltedDerivC_zero_eq hb hp hκ hs₀ hsκ)).1

/-- Uniqueness characterization of `alohaSuccessTilt b p κ s`. -/
theorem alohaSuccessTilt_unique {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s C : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) (hC : alohaTiltedDerivC b p κ 0 C = s) :
    C = alohaSuccessTilt b p κ s :=
  (strictMono_alohaTiltedDerivC_zero hb hp hκ).injective
    (hC.trans (alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ).symm)

/-- Positivity and strict upper bound `alohaThroughputIB b p κ ∈ (0, κ)` for `0 < b, 0 < p`
and `1 ≤ κ`. -/
theorem alohaThroughputIB_mem_Ioo {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaThroughputIB b p κ ∈ Set.Ioo 0 (κ : ℝ) := by
  rw [← alohaTiltedDerivC_zero_zero hb.le hp.le κ]
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  constructor
  · rw [alohaTiltedDerivC_def, alohaTiltedPartition_zero_zero, div_one]
    exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      measureReal_nonneg) (Real.exp_pos _).le)
      ⟨1, Finset.mem_Iic.mpr hκ, by simpa using poissonMeasure_real_singleton_pos 1 hr⟩
  · rw [alohaTiltedDerivC_def, alohaTiltedPartition_zero_zero, div_one]
    have hle : ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure r).real {k} *
        Real.exp ((0 + 0) * (k : ℝ)) ≤
        (κ : ℝ) * ∑ k ∈ Finset.Iic κ, (poissonMeasure r).real {k} := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ by
        simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)) measureReal_nonneg
    have hlt1 : ∑ k ∈ Finset.Iic κ, (poissonMeasure r).real {k} < 1 := by
      have hsplit := sum_Iic_add_tsum_Ioi κ (summable_exp_mul_poisson r 0)
      have htsum := (hasSum_exp_mul_poisson r 0).tsum_eq
      simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, sub_self] at hsplit htsum
      have hsumm : Summable fun k : {k : ℕ // κ < k} ↦ (poissonMeasure r).real {k.1} :=
        ((summable_exp_mul_poisson r 0).comp_injective Subtype.coe_injective).congr
          (f := fun k : {k : ℕ // κ < k} ↦ (poissonMeasure r).real {k.1} * Real.exp (0 * (k.1 : ℝ)))
          fun k ↦ by simp
      have hpos : 0 < ∑' k : {k : ℕ // κ < k}, (poissonMeasure r).real {k.1} :=
        lt_of_lt_of_le (poissonMeasure_real_singleton_pos (κ + 1) hr)
          (hsumm.le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
            fun _ _ ↦ measureReal_nonneg (μ := poissonMeasure r))
      linarith
    have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    nlinarith

/-- At `s = alohaThroughputIB b p κ`, the 1D success tilt vanishes: `C(s_p) = 0`. -/
@[simp, grind =] theorem alohaSuccessTilt_throughput {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ : ℕ} (hκ : 1 ≤ κ) : alohaSuccessTilt b p κ (alohaThroughputIB b p κ) = 0 := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp hκ
  exact (alohaSuccessTilt_unique hb hp hκ hmem.1 hmem.2
    (alohaTiltedDerivC_zero_zero hb.le hp.le κ)).symm

/-- Non-vanishing of `alohaSuccessTilt b p κ s` when `s ∈ (0, κ) \ {s_p}`. -/
theorem alohaSuccessTilt_ne_zero {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) (hne : s ≠ alohaThroughputIB b p κ) :
    alohaSuccessTilt b p κ s ≠ 0 := by
  intro hzero
  have h := alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ
  rw [hzero, alohaTiltedDerivC_zero_zero hb.le hp.le κ] at h
  exact hne h.symm

/-- Negative sign `C(s) < 0` when `0 < s < s_p`. -/
theorem alohaSuccessTilt_neg_of_lt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs₀ : 0 < s) (hsp : s < alohaThroughputIB b p κ) :
    alohaSuccessTilt b p κ s < 0 := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp hκ
  have hlt : alohaTiltedDerivC b p κ 0 (alohaSuccessTilt b p κ s) <
      alohaTiltedDerivC b p κ 0 0 := by
    rw [alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ (hsp.trans hmem.2),
      alohaTiltedDerivC_zero_zero hb.le hp.le κ]
    exact hsp
  exact (strictMono_alohaTiltedDerivC_zero hb hp hκ).lt_iff_lt.mp hlt

/-- Positive sign `0 < C(s)` when `s_p < s < κ`. -/
theorem alohaSuccessTilt_pos_of_gt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hsp : alohaThroughputIB b p κ < s) (hsκ : s < (κ : ℝ)) :
    0 < alohaSuccessTilt b p κ s := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp hκ
  have hlt : alohaTiltedDerivC b p κ 0 0 <
      alohaTiltedDerivC b p κ 0 (alohaSuccessTilt b p κ s) := by
    rw [alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ (hmem.1.trans hsp) hsκ,
      alohaTiltedDerivC_zero_zero hb.le hp.le κ]
    exact hsp
  exact (strictMono_alohaTiltedDerivC_zero hb hp hκ).lt_iff_lt.mp hlt

/-- Continuity of `s ↦ alohaSuccessTilt b p κ s` on `(0, κ)`. -/
theorem continuousAt_alohaSuccessTilt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    ContinuousAt (alohaSuccessTilt b p κ) s := by
  let f : ℝ → ℝ := fun C ↦ alohaTiltedDerivC b p κ 0 C
  have hf_mono := strictMono_alohaTiltedDerivC_zero hb hp hκ
  have hfs : f (alohaSuccessTilt b p κ s) = s :=
    alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ
  rw [Metric.continuousAt_iff]; intro ε hε
  have h1 : f (alohaSuccessTilt b p κ s - ε) < s :=
    calc f (alohaSuccessTilt b p κ s - ε) < f (alohaSuccessTilt b p κ s) := hf_mono (by linarith)
      _ = s := hfs
  have h2 : s < f (alohaSuccessTilt b p κ s + ε) :=
    calc s = f (alohaSuccessTilt b p κ s) := hfs.symm
      _ < f (alohaSuccessTilt b p κ s + ε) := hf_mono (by linarith)
  let δ : ℝ := min (min (s - f (alohaSuccessTilt b p κ s - ε))
    (f (alohaSuccessTilt b p κ s + ε) - s)) (min s ((κ : ℝ) - s))
  refine ⟨δ, lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
    (lt_min hs₀ (sub_pos.mpr hsκ)), fun {s'} hs' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs' ⊢
  have hs'₀ : 0 < s' := by linarith [min_le_right (min (s - f (alohaSuccessTilt b p κ s - ε))
    (f (alohaSuccessTilt b p κ s + ε) - s)) (min s ((κ : ℝ) - s)), min_le_left s ((κ : ℝ) - s)]
  have hs'κ : s' < (κ : ℝ) := by linarith [min_le_right (min (s - f (alohaSuccessTilt b p κ s - ε))
    (f (alohaSuccessTilt b p κ s + ε) - s)) (min s ((κ : ℝ) - s)), min_le_right s ((κ : ℝ) - s)]
  have hC' : f (alohaSuccessTilt b p κ s') = s' :=
    alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs'₀ hs'κ
  have hf_lo : f (alohaSuccessTilt b p κ s - ε) < f (alohaSuccessTilt b p κ s') := by
    rw [hC']
    linarith [min_le_left (min (s - f (alohaSuccessTilt b p κ s - ε))
      (f (alohaSuccessTilt b p κ s + ε) - s)) (min s ((κ : ℝ) - s)),
      min_le_left (s - f (alohaSuccessTilt b p κ s - ε)) (f (alohaSuccessTilt b p κ s + ε) - s)]
  have hf_hi : f (alohaSuccessTilt b p κ s') < f (alohaSuccessTilt b p κ s + ε) := by
    rw [hC']
    linarith [min_le_left (min (s - f (alohaSuccessTilt b p κ s - ε))
      (f (alohaSuccessTilt b p κ s + ε) - s)) (min s ((κ : ℝ) - s)),
      min_le_right (s - f (alohaSuccessTilt b p κ s - ε)) (f (alohaSuccessTilt b p κ s + ε) - s)]
  have hlt1 := hf_mono.lt_iff_lt.mp hf_lo
  have hlt2 := hf_mono.lt_iff_lt.mp hf_hi
  constructor <;> linarith

/-- Derivative `(∂_C^2 φ(0, C(s)))⁻¹` of `alohaSuccessTilt b p κ` at `s ∈ (0, κ)`. -/
theorem hasDerivAt_alohaSuccessTilt {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    HasDerivAt (alohaSuccessTilt b p κ)
      (alohaTiltedDerivCC b p κ 0 (alohaSuccessTilt b p κ s))⁻¹ s := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_alohaSuccessTilt hb hp hκ hs₀ hsκ)
    (hasDerivAt_alohaTiltedDerivC_right b p κ 0 (alohaSuccessTilt b p κ s))
    (alohaTiltedDerivCC_pos hb hp hκ 0 (alohaSuccessTilt b p κ s)).ne' ?_
  filter_upwards [Ioo_mem_nhds hs₀ hsκ] with s' hs'
  exact alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs'.1 hs'.2

/-! ### 2. Variational attempt-rate minimizer `a_p(s)` on `[0, κ)` -/

/-- Conditional attempt-rate minimizer `a_p(s)` attaining `inf_r I_{L,IB}(a, s, r) = inf_{a,r}
I_{L,IB}(a, s, r)` (when a finite-rate minimizer exists, and `0` otherwise). -/
def alohaMinAttemptRate (b p : ℝ) (κ : ℕ) (s : ℝ) : ℝ :=
  @dite ℝ
    (∃ a : ℝ, alohaJointRateLIB b p κ a s = alohaSuccessRateLIB b p κ s ∧
      alohaJointRateLIB b p κ a s ≠ ⊤)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem alohaMinAttemptRate_def {b p : ℝ} {κ : ℕ} {s : ℝ} :
    alohaMinAttemptRate b p κ s =
      @dite ℝ
        (∃ a : ℝ, alohaJointRateLIB b p κ a s = alohaSuccessRateLIB b p κ s ∧
          alohaJointRateLIB b p κ a s ≠ ⊤)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := (rfl)

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx)
    have h2 : Real.exp x - 1 ≤ x * Real.exp x := by
      have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at this
      linarith
    rwa [abs_of_nonneg h1, abs_of_nonneg hx]
  · have h1 : 0 ≤ 1 - Real.exp x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx)
    have h2 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have h3 : -x ≤ (-x) * Real.exp (-x) :=
      le_mul_of_one_le_right (neg_nonneg.mpr hx) (Real.one_le_exp (neg_nonneg.mpr hx))
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonpos hx]
    exact h2.trans h3

/-- Uniform positive KL lower bound for any probability measure `μ` on `ℕ` whose mean differs from
the mean of an exponentially integrable reference probability measure `ν`. -/
theorem exists_exp_tilt_pos_of_ne_integral {ν : ProbabilityMeasure ℕ}
    (hexp : ∀ t : ℝ, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (ν : Measure ℕ))
    {a' : ℝ} (hne : a' ≠ ∫ k : ℕ, (k : ℝ) ∂(ν : Measure ℕ)) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ μ : ProbabilityMeasure ℕ,
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) →
      ∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ) = a' →
      δ ≤ klDiv (μ : Measure ℕ) (ν : Measure ℕ) := by
  set a₀ : ℝ := ∫ k : ℕ, (k : ℝ) ∂(ν : Measure ℕ)
  have hbound_int : Integrable (fun k : ℕ ↦ Real.exp (2 * (k : ℝ))) (ν : Measure ℕ) := hexp 2
  have hslope_tendsto : ∀ {t : ℕ → ℝ}, (∀ n, t n ≠ 0) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n ↦ ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) / t n)
        atTop (𝓝 a₀) := by
    intro t ht0 ht_lim
    have h1 : ∀ n, ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) / t n =
        ∫ k : ℕ, (Real.exp (t n * (k : ℝ)) - 1) / t n ∂(ν : Measure ℕ) := fun n ↦ by
      have h1_int : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂(ν : Measure ℕ) := by simp
      nth_rw 1 [h1_int]
      rw [← integral_sub (hexp (t n)) (integrable_const 1), ← integral_div]
    simp_rw [h1]
    have h_ev_le : ∀ᶠ n in atTop, |t n| ≤ 1 :=
      (by simpa using ht_lim.abs : Tendsto (fun n ↦ |t n|) atTop (𝓝 0)).eventually
        (eventually_le_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev_le
    let t' : ℕ → ℝ := fun n ↦ t (n + N)
    suffices hshift : Tendsto (fun n ↦ ∫ k : ℕ, (Real.exp (t' n * (k : ℝ)) - 1) / t' n
        ∂(ν : Measure ℕ)) atTop (𝓝 a₀) by
      rwa [← tendsto_add_atTop_iff_nat N]
    refine tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ Real.exp (2 * (k : ℝ)))
      (fun _ ↦ measurable_from_top.aestronglyMeasurable) hbound_int (fun n ↦ ?_) ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have htn0 : t' n ≠ 0 := ht0 (n + N)
      have htn1 : |t' n| ≤ 1 := hN (n + N) (Nat.le_add_left N n)
      rw [Real.norm_eq_abs, abs_div]
      calc |Real.exp (t' n * (k : ℝ)) - 1| / |t' n|
          ≤ (|t' n * (k : ℝ)| * Real.exp |t' n * (k : ℝ)|) / |t' n| :=
            div_le_div_of_nonneg_right (abs_exp_sub_one_le _) (abs_nonneg _)
        _ = (k : ℝ) * Real.exp (|t' n| * (k : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
            field_simp [abs_ne_zero.mpr htn0]
        _ ≤ (k : ℝ) * Real.exp (1 * (k : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htn1 (Nat.cast_nonneg k)))
            (Nat.cast_nonneg k)
        _ ≤ Real.exp (k : ℝ) * Real.exp (k : ℝ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right
              (by linarith [Real.add_one_le_exp (k : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_add, two_mul]
    · refine Eventually.of_forall fun k ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * (k : ℝ))) (k : ℝ) 0 := by
        simpa using (((hasDerivAt_id' 0).mul_const (k : ℝ)).exp)
      have hlim := (hd.tendsto_slope_zero).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ht_lim.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall fun n ↦ ht0 (n + N)))
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hlim
  have hex_t : ∃ t : ℝ,
      0 < t * a' - Real.log (∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂(ν : Measure ℕ)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let t : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
      have ht0 : ∀ n, t n ≠ 0 := fun n ↦ neg_ne_zero.mpr (by positivity)
      have ht_lim : Tendsto t atTop (𝓝 0) := by
        simpa [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have hlim := (tendsto_const_nhds (x := -a')).add (hslope_tendsto ht0 ht_lim)
      have hpos_lim : 0 < -a' + a₀ := by linarith
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).1 0 hpos_lim).exists
      have htn_neg : t n < 0 := neg_neg_of_pos (by positivity)
      have hM_pos : 0 < ∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ) := by
        have hle := integral_mono (integrable_const (0 : ℝ)) (hexp (t n))
          fun k ↦ (Real.exp_pos _).le
        rw [integral_zero] at hle
        exact lt_of_le_of_ne hle (Ne.symm fun h0 ↦ by
          have hae := (integral_eq_zero_iff_of_nonneg (fun k ↦ (Real.exp_pos _).le)
            (hexp (t n))).mp h0
          obtain ⟨k, hk⟩ := (hae.mono fun k hk ↦ (Real.exp_pos _).ne' hk).exists
          exact hk)
      refine ⟨t n, ?_⟩
      have hlog := Real.log_le_sub_one_of_pos hM_pos
      have hnum : 0 < t n * a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) := by
        have hmul : 0 < (-t n) * (-a' + ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) /
            t n) := mul_pos (neg_pos.mpr htn_neg) hn
        have heq : (-t n) * (-a' + ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) /
            t n) = t n * a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) := by
          field_simp [ht0 n]; ring
        linarith
      linarith
    · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have ht0 : ∀ n, t n ≠ 0 := fun n ↦ by positivity
      have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := (tendsto_const_nhds (x := a')).sub (hslope_tendsto ht0 ht_lim)
      have hpos_lim : 0 < a' - a₀ := by linarith
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).1 0 hpos_lim).exists
      have htn_pos : 0 < t n := by positivity
      have hM_pos : 0 < ∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ) := by
        have h1 : (1 : ℝ) ≤ ∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ) := by
          calc (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂(ν : Measure ℕ) := by simp
            _ ≤ ∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ) :=
                integral_mono (integrable_const (1 : ℝ)) (hexp (t n)) fun k ↦
                  Real.one_le_exp (mul_nonneg htn_pos.le (Nat.cast_nonneg k))
        linarith
      refine ⟨t n, ?_⟩
      have hlog := Real.log_le_sub_one_of_pos hM_pos
      have hnum : 0 < t n * a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) := by
        have hmul : 0 < t n * (a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) /
            t n) := mul_pos htn_pos hn
        have heq : t n * (a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) /
            t n) = t n * a' - ((∫ k : ℕ, Real.exp (t n * (k : ℝ)) ∂(ν : Measure ℕ)) - 1) := by
          field_simp [ht0 n]
        linarith
      linarith
  obtain ⟨t, ht_pos⟩ := hex_t
  refine ⟨ENNReal.ofReal (t * a' - Real.log (∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂(ν : Measure ℕ))),
    ENNReal.ofReal_pos.mpr ht_pos, fun μ hμ_int hμ_mean ↦ ?_⟩
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (μ : Measure ℕ)) (ν := (ν : Measure ℕ)) (hμ_int.const_mul t) (hexp t)
  rwa [integral_const_mul, hμ_mean] at hdv

private lemma integral_natCast_poissonMeasure {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) :
    ∫ k : ℕ, (k : ℝ) ∂poissonMeasure (Real.toNNReal (b * p)) = b * p := by
  let r := Real.toNNReal (b * p)
  have hint_exp : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (poissonMeasure r) :=
    integrable_exp_mul_poisson r 1
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) :=
    hint_exp.mono' measurable_from_top.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg k), one_mul]
        linarith [Real.add_one_le_exp (k : ℝ)])
  rw [integral_poissonMeasure' hint]
  have htsum := (hasSum_natCast_mul_exp_mul_poisson r 0).tsum_eq
  simp only [zero_mul, Real.exp_zero, mul_one, Real.exp_zero, sub_self, mul_zero] at htsum
  calc ∑' k : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) • (k : ℝ)
      = ∑' k : ℕ, (k : ℝ) * (poissonMeasure r).real {k} := tsum_congr fun k ↦ by
        rw [poissonMeasure_real_singleton, smul_eq_mul, mul_comm]
    _ = (r : ℝ) := htsum
    _ = b * p := Real.coe_toNNReal _ (mul_nonneg hb hp)

private lemma klDiv_eq_klDiv_tilted_add_alohaSuccessTilt {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ : ℕ} (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ))
    (μ : ProbabilityMeasure ℕ)
    (hs : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s) :
    let C := alohaSuccessTilt b p κ s
    let μstar := alohaTiltedProb b p κ 0 C
    klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) =
      klDiv (μ : Measure ℕ) (μstar : Measure ℕ) +
      klDiv (μstar : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  intro C μstar
  let r := Real.toNNReal (b * p)
  let f : ℕ → ℝ := fun k ↦ C * if k ≤ κ then (k : ℝ) else 0
  have hf_exp : Integrable (fun k : ℕ ↦ Real.exp (f k)) (poissonMeasure r) :=
    (integrable_exp_alohaTilt b p κ 0 C).congr (Eventually.of_forall fun k ↦ by
      simp only [f, zero_mul, zero_add]; split_ifs <;> simp)
  have hstar_eq : (μstar : Measure ℕ) = (poissonMeasure r).tilted f :=
    alohaTiltedProb_zero_eq_tilted b p κ C
  have hf_star : Integrable f ((poissonMeasure r).tilted f) := by
    rw [← hstar_eq]
    exact ((integrable_ite_le (μstar : Measure ℕ) κ).const_mul C).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hf_μ : Integrable f (μ : Measure ℕ) :=
    ((integrable_ite_le (μ : Measure ℕ) κ).const_mul C).congr (Eventually.of_forall fun _ ↦ rfl)
  have heq : ∫ k : ℕ, f k ∂(μ : Measure ℕ) = ∫ k : ℕ, f k ∂((poissonMeasure r).tilted f) := by
    rw [← hstar_eq]
    have h1 : ∫ k : ℕ, f k ∂(μstar : Measure ℕ) = C * s := by
      dsimp only [f]
      rw [integral_const_mul, ← sum_Iic_mul_eq_integral, ← alohaTiltedDerivC_eq_sum,
        alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ]
    have h2 : ∫ k : ℕ, f k ∂(μ : Measure ℕ) = C * s := by
      dsimp only [f]
      rw [integral_const_mul, ← sum_Iic_mul_eq_integral, hs]
    rw [h1, h2]
  have hpyth := klDiv_eq_klDiv_tilted_add_klDiv hf_exp hf_star hf_μ heq
  rwa [← hstar_eq] at hpyth

/-- Exact KL realization of `alohaSuccessRateLIB b p κ s` by the 1D tilted measure
`alohaTiltedProb b p κ 0 (alohaSuccessTilt b p κ s)` for `s ∈ (0, κ)`. -/
theorem alohaSuccessRateLIB_eq_klDiv_alohaTiltedProb {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ : ℕ} (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    alohaSuccessRateLIB b p κ s =
      klDiv (alohaTiltedProb b p κ 0 (alohaSuccessTilt b p κ s) : Measure ℕ)
        (poissonMeasure (Real.toNNReal (b * p))) := by
  let C := alohaSuccessTilt b p κ s
  let μstar := alohaTiltedProb b p κ 0 C
  rw [alohaSuccessRateLIB_eq_iInf]
  refine le_antisymm ?_ (le_iInf₂ fun μ hs ↦ ?_)
  · refine iInf₂_le μstar ?_
    rw [← alohaTiltedDerivC_eq_sum, alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ]
  · rw [klDiv_eq_klDiv_tilted_add_alohaSuccessTilt hb hp hκ hs₀ hsκ μ hs]
    exact le_add_self

/-- Uniqueness of the `a`-minimizer realizing `alohaSuccessRateLIB b p κ s` for `s ∈ (0, κ)`. -/
theorem alohaJointRateLIB_eq_alohaSuccessRateLIB_iff {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ : ℕ} (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) (a : ℝ) :
    alohaJointRateLIB b p κ a s = alohaSuccessRateLIB b p κ s ↔
      a = alohaTiltedDerivB b p κ 0 (alohaSuccessTilt b p κ s) := by
  let C := alohaSuccessTilt b p κ s
  let μstar := alohaTiltedProb b p κ 0 C
  let r := Real.toNNReal (b * p)
  have hrate_eq : alohaSuccessRateLIB b p κ s = klDiv (μstar : Measure ℕ) (poissonMeasure r) :=
    alohaSuccessRateLIB_eq_klDiv_alohaTiltedProb hb hp hκ hs₀ hsκ
  have hrate_fin : alohaSuccessRateLIB b p κ s ≠ ⊤ := by
    rw [hrate_eq, klDiv_alohaTiltedProb]; exact ENNReal.ofReal_ne_top
  constructor
  · intro ha_eq
    by_contra hne
    have hmean_star : ∫ k : ℕ, (k : ℝ) ∂(μstar : Measure ℕ) = alohaTiltedDerivB b p κ 0 C :=
      (alohaTiltedDerivB_eq_integral b p κ 0 C).symm
    have hexp_star : ∀ t : ℝ, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        (μstar : Measure ℕ) := fun t ↦ by
      rw [alohaTiltedProb_def, integrable_tilted_iff (integrable_exp_alohaTilt b p κ 0 C)]
      exact (integrable_exp_alohaTilt b p κ t C).congr (Eventually.of_forall fun k ↦ by
        simp only [smul_eq_mul, zero_mul, zero_add, ← Real.exp_add]; congr 1
        split_ifs <;> ring)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_exp_tilt_pos_of_ne_integral hexp_star (hmean_star ▸ hne)
    have hlow : δ + alohaSuccessRateLIB b p κ s ≤ alohaJointRateLIB b p κ a s := by
      rw [alohaJointRateLIB_eq_iInf]
      refine le_iInf fun μ ↦ le_iInf fun ⟨hμ_int, hμ_a, hμ_s⟩ ↦ ?_
      rw [klDiv_eq_klDiv_tilted_add_alohaSuccessTilt hb hp hκ hs₀ hsκ μ hμ_s, ← hrate_eq]
      exact add_le_add (hδ μ hμ_int hμ_a) le_rfl
    have hlt : alohaSuccessRateLIB b p κ s < δ + alohaSuccessRateLIB b p κ s := by
      conv_lhs => rw [← zero_add (alohaSuccessRateLIB b p κ s)]
      exact ENNReal.add_lt_add_right hrate_fin hδ_pos
    exact (hlt.trans_le hlow).ne' ha_eq
  · rintro rfl
    refine le_antisymm ?_ ?_
    · rw [alohaJointRateLIB_eq_iInf, hrate_eq]
      refine iInf₂_le μstar ⟨integrable_natCast_alohaTiltedProb b p κ 0 C,
        (alohaTiltedDerivB_eq_integral b p κ 0 C).symm, ?_⟩
      rw [← alohaTiltedDerivC_eq_sum, alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ]
    · rw [alohaSuccessRateLIB_def]; exact iInf_le _ _

/-- Characterization of `alohaMinAttemptRate` from existence and uniqueness of a finite-rate
minimizer. -/
theorem alohaMinAttemptRate_eq_of_isMin {b p : ℝ} {κ : ℕ} {s a : ℝ}
    (ha : alohaJointRateLIB b p κ a s = alohaSuccessRateLIB b p κ s)
    (hfin : alohaJointRateLIB b p κ a s ≠ ⊤)
    (huniq : ∀ a' : ℝ, alohaJointRateLIB b p κ a' s = alohaSuccessRateLIB b p κ s → a' = a) :
    alohaMinAttemptRate b p κ s = a := by
  classical
  have hex : ∃ a' : ℝ, alohaJointRateLIB b p κ a' s = alohaSuccessRateLIB b p κ s ∧
      alohaJointRateLIB b p κ a' s ≠ ⊤ := ⟨a, ha, hfin⟩
  rw [alohaMinAttemptRate_def, dite_eq_left hex]
  exact huniq _ (Classical.choose_spec hex).1

/-- Formula `a_p(s) = ∂_B φ(0, C(s))` for `0 < b`, `0 < p`, `1 ≤ κ`, and `s ∈ (0, κ)`. -/
theorem alohaMinAttemptRate_eq_alohaTiltedDerivB {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    alohaMinAttemptRate b p κ s = alohaTiltedDerivB b p κ 0 (alohaSuccessTilt b p κ s) := by
  have heq := (alohaJointRateLIB_eq_alohaSuccessRateLIB_iff hb hp hκ hs₀ hsκ
    (alohaTiltedDerivB b p κ 0 (alohaSuccessTilt b p κ s))).mpr rfl
  have hfin : alohaJointRateLIB b p κ (alohaTiltedDerivB b p κ 0 (alohaSuccessTilt b p κ s)) s ≠
      ⊤ := by
    have hs_eq := alohaTiltedDerivC_zero_alohaSuccessTilt hb hp hκ hs₀ hsκ
    have hval := alohaJointRateLIB_alohaTiltedDeriv b p κ 0 (alohaSuccessTilt b p κ s)
    rw [hs_eq] at hval
    rw [hval]
    exact ENNReal.ofReal_ne_top
  exact alohaMinAttemptRate_eq_of_isMin heq hfin fun a' ha' ↦
    (alohaJointRateLIB_eq_alohaSuccessRateLIB_iff hb hp hκ hs₀ hsκ a').mp ha'

/-- At the typical throughput `s_p = alohaThroughputIB b p κ`, `a_p(s_p) = b * p`. -/
@[simp, grind =] theorem alohaMinAttemptRate_throughput {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaMinAttemptRate b p κ (alohaThroughputIB b p κ) = b * p := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp hκ
  rw [alohaMinAttemptRate_eq_alohaTiltedDerivB hb hp hκ hmem.1 hmem.2,
    alohaSuccessTilt_throughput hb hp hκ, alohaTiltedDerivB_zero_zero hb.le hp.le κ]

/-- Probability `Poi(b p)({0} ∪ (κ, ∞))` of observing zero successful messages in a slot. -/
def alohaZeroSuccessProb (b p : ℝ) (κ : ℕ) : ℝ :=
  (poissonMeasure (Real.toNNReal (b * p))).real ({0} ∪ Set.Ioi κ)

theorem alohaZeroSuccessProb_def {b p : ℝ} {κ : ℕ} :
    alohaZeroSuccessProb b p κ =
      (poissonMeasure (Real.toNNReal (b * p))).real ({0} ∪ Set.Ioi κ) := (rfl)

/-- Strict positivity `0 < alohaZeroSuccessProb b p κ` for `0 ≤ b`, `0 ≤ p`. -/
theorem alohaZeroSuccessProb_pos {b p : ℝ} (_hb : 0 ≤ b) (_hp : 0 ≤ p) (κ : ℕ) :
    0 < alohaZeroSuccessProb b p κ := by
  rw [alohaZeroSuccessProb_def]
  have h0 : 0 < (poissonMeasure (Real.toNNReal (b * p))).real {0} := by
    rw [poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]
    exact Real.exp_pos _
  exact h0.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))

/-- Complementary expression `alohaZeroSuccessProb b p κ = 1 - ∑_{1 ≤ k ≤ κ} Poi(b p)({k})`. -/
theorem alohaZeroSuccessProb_eq_one_sub (b p : ℝ) (κ : ℕ) :
    alohaZeroSuccessProb b p κ =
      1 - ∑ k ∈ Finset.Icc 1 κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} := by
  let S₀ : Set ℕ := {0} ∪ Set.Ioi κ
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_singleton 0).union measurableSet_Ioi
  have hcompl : S₀ᶜ = ↑(Finset.Icc 1 κ) := by
    ext k; simp only [S₀, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi,
      Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [alohaZeroSuccessProb_def]
  change (poissonMeasure (Real.toNNReal (b * p))).real S₀ = _
  rw [← compl_compl S₀, measureReal_compl hS₀_meas.compl, probReal_univ, hcompl,
    sum_measureReal_singleton]

/-- Exact formula `a_p(0) = (b * p - s_p) / Poi(b p)({0} ∪ (κ, ∞))` at `s = 0`. -/
theorem alohaMinAttemptRate_zero {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    alohaMinAttemptRate b p κ 0 =
      (b * p - alohaThroughputIB b p κ) / alohaZeroSuccessProb b p κ := by
  let r := Real.toNNReal (b * p)
  let π := poissonMeasure r
  let S₀ : Set ℕ := {0} ∪ Set.Ioi κ
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_singleton 0).union measurableSet_Ioi
  have hS₀_pos : 0 < π.real S₀ := alohaZeroSuccessProb_pos hb.le hp.le κ
  have hS₀_ne0 : π S₀ ≠ 0 := fun h ↦ by simp [Measure.real, h] at hS₀_pos
  have _ : IsProbabilityMeasure (π[|S₀]) := ⟨by
    rw [ProbabilityTheory.cond_apply hS₀_meas, Set.inter_univ,
      ENNReal.inv_mul_cancel hS₀_ne0 (measure_ne_top π S₀)]⟩
  let ν₀ : ProbabilityMeasure ℕ := (π[|S₀]).toProbabilityMeasure
  have hν₀_coe : (ν₀ : Measure ℕ) = π[|S₀] := Measure.coe_toProbabilityMeasure _
  have hsupp_zero : ∀ μ : ProbabilityMeasure ℕ,
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = 0 →
      (μ : Measure ℕ) S₀ᶜ = 0 := by
    intro μ hsum
    have hzero_k : ∀ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg).mp hsum
    have hcompl_eq : S₀ᶜ = ↑(Finset.Icc 1 κ) := by
      ext k; simp only [S₀, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi,
        Finset.mem_coe, Finset.mem_Icc]; omega
    rw [hcompl_eq, ← Set.biUnion_of_singleton (Finset.Icc 1 κ : Set ℕ)]
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
      have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hreal0 : (μ : Measure ℕ).real {k} = 0 :=
        (mul_eq_zero.mp (hzero_k k (Finset.mem_Iic.mpr hk_mem.2))).resolve_left hk_pos
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top (μ : Measure ℕ) {k})
  have hν₀_supp : (ν₀ : Measure ℕ) S₀ᶜ = 0 := by
    rw [hν₀_coe, ProbabilityTheory.cond_apply hS₀_meas, Set.inter_compl_self, measure_empty,
      mul_zero]
  have hν₀_s : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (ν₀ : Measure ℕ).real {k}) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_not : k ∉ S₀ := by
        have := Finset.mem_Iic.mp hk; simp only [S₀, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_Ioi]; omega
      rw [hν₀_coe, cond_real_singleton_of_notMem hk_not, mul_zero]
  have hπ_int : Integrable (fun k : ℕ ↦ (k : ℝ)) π :=
    (integrable_exp_mul_poisson r 1).mono' measurable_from_top.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg k), one_mul]
        linarith [Real.add_one_le_exp (k : ℝ)])
  have hν₀_mean : ∫ k : ℕ, (k : ℝ) ∂(ν₀ : Measure ℕ) =
      (b * p - alohaThroughputIB b p κ) / alohaZeroSuccessProb b p κ := by
    rw [hν₀_coe, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real_def, ← alohaZeroSuccessProb_def]
    have hind_eq : ∫ k : ℕ, (k : ℝ) ∂(π.restrict S₀) =
        ∫ k : ℕ, (Set.Iic κ)ᶜ.indicator (fun k ↦ (k : ℝ)) k ∂π := by
      rw [← integral_indicator hS₀_meas]
      congr 1; ext k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · simp only [Set.indicator_apply, S₀, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi,
          Set.mem_compl_iff, Set.mem_Iic, not_le, hk0, false_or]
    have hcompl_int : ∫ k : ℕ, (Set.Iic κ)ᶜ.indicator (fun k ↦ (k : ℝ)) k ∂π =
        (∫ k : ℕ, (k : ℝ) ∂π) - ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂π := by
      have h1 := integral_add_compl (measurableSet_Iic (a := κ)) hπ_int
      have h2 : ∫ k in (Set.Iic κ)ᶜ, (k : ℝ) ∂π =
          ∫ k : ℕ, (Set.Iic κ)ᶜ.indicator (fun k ↦ (k : ℝ)) k ∂π :=
        (integral_indicator measurableSet_Iic.compl).symm
      have h3 : ∫ k in Set.Iic κ, (k : ℝ) ∂π =
          ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂π := by
        rw [← integral_indicator measurableSet_Iic]
        congr 1; ext k; simp [Set.indicator_apply]
      linarith
    rw [hind_eq, hcompl_int, integral_natCast_poissonMeasure hb.le hp.le,
      ← alohaThroughputIB_eq_integral_poisson hb.le hp.le κ, inv_mul_eq_div]
  have hrate0 : alohaSuccessRateLIB b p κ 0 = ENNReal.ofReal (-Real.log (π.real S₀)) := by
    rw [alohaSuccessRateLIB_eq_iInf]
    refine le_antisymm ?_ (le_iInf₂ fun μ hs ↦ ?_)
    · refine (iInf₂_le ν₀ hν₀_s).trans_eq ?_
      have hkl := klDiv_poisson_eq_of_support hb hp ν₀ S₀ hS₀_meas hν₀_supp
      dsimp only [r, π] at hkl ⊢
      rw [hkl, hν₀_coe, klDiv_self, zero_add]
    · rw [klDiv_poisson_eq_of_support hb hp μ S₀ hS₀_meas (hsupp_zero μ hs)]
      exact le_add_self
  have hrate_fin : alohaSuccessRateLIB b p κ 0 ≠ ⊤ := by
    rw [hrate0]; exact ENNReal.ofReal_ne_top
  let a₀ : ℝ := (b * p - alohaThroughputIB b p κ) / alohaZeroSuccessProb b p κ
  have ha₀ : alohaJointRateLIB b p κ a₀ 0 = alohaSuccessRateLIB b p κ 0 := by
    refine le_antisymm ?_ (by rw [alohaSuccessRateLIB_def]; exact iInf_le _ _)
    rw [alohaJointRateLIB_eq_iInf, hrate0]
    have hν₀_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (ν₀ : Measure ℕ) := by
      rw [hν₀_coe, ProbabilityTheory.cond]
      exact (hπ_int.restrict).smul_measure (ENNReal.inv_ne_top.mpr hS₀_ne0)
    refine (iInf₂_le ν₀ ⟨hν₀_int, hν₀_mean, hν₀_s⟩).trans_eq ?_
    have hkl := klDiv_poisson_eq_of_support hb hp ν₀ S₀ hS₀_meas hν₀_supp
    dsimp only [r, π] at hkl ⊢
    rw [hkl, hν₀_coe, klDiv_self, zero_add]
  have huniq : ∀ a' : ℝ, alohaJointRateLIB b p κ a' 0 = alohaSuccessRateLIB b p κ 0 → a' = a₀ := by
    intro a' ha'
    by_contra hne
    have hexp_ν₀ : ∀ t : ℝ, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        (ν₀ : Measure ℕ) := fun t ↦ by
      rw [hν₀_coe, ProbabilityTheory.cond]
      exact ((integrable_exp_mul_poisson r t).restrict).smul_measure
        (ENNReal.inv_ne_top.mpr hS₀_ne0)
    have hne' : a' ≠ ∫ k : ℕ, (k : ℝ) ∂(ν₀ : Measure ℕ) := by rw [hν₀_mean]; exact hne
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_exp_tilt_pos_of_ne_integral hexp_ν₀ hne'
    have hlow : δ + alohaSuccessRateLIB b p κ 0 ≤ alohaJointRateLIB b p κ a' 0 := by
      rw [alohaJointRateLIB_eq_iInf]
      refine le_iInf fun μ ↦ le_iInf fun ⟨hμ_int, hμ_a, hμ_s⟩ ↦ ?_
      rw [klDiv_poisson_eq_of_support hb hp μ S₀ hS₀_meas (hsupp_zero μ hμ_s), ← hrate0,
        ← hν₀_coe]
      exact add_le_add (hδ μ hμ_int hμ_a) le_rfl
    have hlt : alohaSuccessRateLIB b p κ 0 < δ + alohaSuccessRateLIB b p κ 0 := by
      conv_lhs => rw [← zero_add (alohaSuccessRateLIB b p κ 0)]
      exact ENNReal.add_lt_add_right hrate_fin hδ_pos
    exact (hlt.trans_le hlow).ne' ha'
  exact alohaMinAttemptRate_eq_of_isMin ha₀ (ha₀.symm ▸ hrate_fin) huniq

/-- Difference `a_p(0) - b * p` expressed via the positive probability sum on `[1, κ]`. -/
theorem alohaMinAttemptRate_zero_sub {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    alohaMinAttemptRate b p κ 0 - b * p =
      (b * p * (∑ k ∈ Finset.Icc 1 κ, (poissonMeasure (Real.toNNReal (b * p))).real {k}) -
        alohaThroughputIB b p κ) / alohaZeroSuccessProb b p κ := by
  have hpos := alohaZeroSuccessProb_pos hb.le hp.le κ
  have hstep : (b * p - alohaThroughputIB b p κ) / alohaZeroSuccessProb b p κ - b * p =
      ((b * p - alohaThroughputIB b p κ) - b * p * alohaZeroSuccessProb b p κ) /
        alohaZeroSuccessProb b p κ := by
    field_simp [hpos.ne']
  rw [alohaMinAttemptRate_zero hb hp κ, hstep]
  nth_rw 1 [alohaZeroSuccessProb_eq_one_sub]
  ring

/-! ### 3. Derivative of `a_p(s)` and the `κ = 1` counterexample to `main.tex:856` -/

/-- Exact derivative `a_p'(s) = ∂_B ∂_C φ(0, C(s)) / ∂_C^2 φ(0, C(s))` (`\eqref{Min5}`)
for `s ∈ (0, κ)`. -/
theorem hasDerivAt_alohaMinAttemptRate {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    HasDerivAt (alohaMinAttemptRate b p κ)
      (alohaTiltedDerivBC b p κ 0 (alohaSuccessTilt b p κ s) /
        alohaTiltedDerivCC b p κ 0 (alohaSuccessTilt b p κ s)) s := by
  have hcomp : HasDerivAt (fun s' ↦ alohaTiltedDerivB b p κ 0 (alohaSuccessTilt b p κ s'))
      (alohaTiltedDerivBC b p κ 0 (alohaSuccessTilt b p κ s) *
        (alohaTiltedDerivCC b p κ 0 (alohaSuccessTilt b p κ s))⁻¹) s :=
    (hasDerivAt_alohaTiltedDerivB_right b p κ 0 (alohaSuccessTilt b p κ s)).comp s
      (hasDerivAt_alohaSuccessTilt hb hp hκ hs₀ hsκ)
  rw [← div_eq_mul_inv] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs₀ hsκ] with s' hs'
  exact alohaMinAttemptRate_eq_alohaTiltedDerivB hb hp hκ hs'.1 hs'.2

/-- Exact mixed-derivative formula `∂_B ∂_C φ(0, 0) = p * (d/dp) s_p` for `1 ≤ κ`. -/
theorem alohaTiltedDerivBC_zero_zero {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaTiltedDerivBC b p κ 0 0 = p * deriv (fun p' ↦ alohaThroughputIB b p' κ) p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hκ)
  let r := Real.toNNReal (b * p)
  have hr_val : (r : ℝ) = b * p := Real.coe_toNNReal _ (mul_pos hb hp).le
  rw [alohaTiltedDerivBC_zero hb.le hp.le, alohaTiltedPartition_zero_zero]
  simp only [one_pow, div_one, zero_mul, Real.exp_zero, mul_one, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hderiv_sp := (hasDerivAt_alohaThroughputIB b p hκ).deriv
  rw [hderiv_sp]
  have hsq : ∑ k ∈ Finset.Iic (m + 1), (k : ℝ) ^ 2 * (poissonMeasure r).real {k} =
      (b * p) * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) * (poissonMeasure r).real {j} := by
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [poissonMeasure_real_singleton, hr_val, Nat.cast_add, Nat.cast_one, pow_succ',
      Nat.factorial_succ, Nat.cast_mul]
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj1, hfac]
  have hlin_shift : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) * (poissonMeasure r).real {j} =
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * (poissonMeasure r).real {j}) +
      ∑ j ∈ Finset.range (m + 1), (poissonMeasure r).real {j} := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hIic_split : ∑ k ∈ Finset.Iic (m + 1), (k : ℝ) * (poissonMeasure r).real {k} =
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * (poissonMeasure r).real {j}) +
      ((m + 1 : ℕ) : ℝ) * (poissonMeasure r).real {m + 1} := by
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
  have hdiff_tail : ∑ j ∈ Finset.range (m + 1), (j : ℝ) * (poissonMeasure r).real {j} -
      ∑ k ∈ Finset.Iic (m + 1), (k : ℝ) * (poissonMeasure r).real {k} =
      -((m + 1 : ℕ) : ℝ) * (poissonMeasure r).real {m + 1} := by
    linarith
  have hlast : ((m + 1 : ℕ) : ℝ) * (poissonMeasure r).real {m + 1} =
      Real.exp (-(b * p)) * ((b * p) ^ (m + 1) / (m.factorial : ℝ)) := by
    rw [poissonMeasure_real_singleton, hr_val, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hfac]
  have hsum_q : ∑ j ∈ Finset.range (m + 1), (poissonMeasure r).real {j} =
      Real.exp (-(b * p)) * ∑ j ∈ Finset.range (m + 1), (b * p) ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [poissonMeasure_real_singleton, hr_val]; ring
  rw [hsq, hlin_shift, mul_add]
  calc (b * p) * (∑ j ∈ Finset.range (m + 1), (j : ℝ) * (poissonMeasure r).real {j}) +
        (b * p) * ∑ j ∈ Finset.range (m + 1), (poissonMeasure r).real {j} -
        (b * p) * ∑ k ∈ Finset.Iic (m + 1), (k : ℝ) * (poissonMeasure r).real {k}
      = (b * p) * ((∑ j ∈ Finset.range (m + 1), (j : ℝ) * (poissonMeasure r).real {j} -
          ∑ k ∈ Finset.Iic (m + 1), (k : ℝ) * (poissonMeasure r).real {k}) +
          ∑ j ∈ Finset.range (m + 1), (poissonMeasure r).real {j}) := by ring
    _ = (b * p) * (-(((m + 1 : ℕ) : ℝ) * (poissonMeasure r).real {m + 1}) +
          ∑ j ∈ Finset.range (m + 1), (poissonMeasure r).real {j}) := by rw [hdiff_tail]; ring
    _ = (b * p) * (Real.exp (-(b * p)) *
          (∑ j ∈ Finset.range (m + 1), (b * p) ^ j / (j.factorial : ℝ) -
            (b * p) ^ (m + 1) / (m.factorial : ℝ))) := by
        rw [hlast, hsum_q]; ring
    _ = p * (b * Real.exp (-(b * p)) *
          (∑ i ∈ Finset.range m.succ, (b * p) ^ i / (i.factorial : ℝ) -
            (b * p) ^ m.succ / ((m.succ - 1).factorial : ℝ))) := by
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

/-- Exact derivative formula `a_p'(s_p) = (p / ∂_C^2 φ(0, 0)) * (d/dp) s_p` for `1 ≤ κ`. -/
theorem deriv_alohaMinAttemptRate_throughput {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) :
    deriv (alohaMinAttemptRate b p κ) (alohaThroughputIB b p κ) =
      (p / alohaTiltedDerivCC b p κ 0 0) * deriv (fun p' ↦ alohaThroughputIB b p' κ) p := by
  have hmem := alohaThroughputIB_mem_Ioo hb hp hκ
  have hd := (hasDerivAt_alohaMinAttemptRate hb hp hκ hmem.1 hmem.2).deriv
  rw [hd, alohaSuccessTilt_throughput hb hp hκ, alohaTiltedDerivBC_zero_zero hb hp hκ]
  ring

/-- At `κ = 1`, `0 < ∂_C^2 φ(0, 0) < 1` for all `0 < b`, `0 < p`. -/
theorem alohaTiltedDerivCC_zero_zero_lt_one_at_one {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    0 < alohaTiltedDerivCC b p 1 0 0 ∧ alohaTiltedDerivCC b p 1 0 0 < 1 := by
  refine ⟨alohaTiltedDerivCC_pos hb hp le_rfl 0 0, ?_⟩
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  let q₁ : ℝ := (poissonMeasure r).real {1}
  have hq₁_pos : 0 < q₁ := poissonMeasure_real_singleton_pos 1 hr
  have hq₁_lt : q₁ < 1 := by
    have hq₀_pos : 0 < (poissonMeasure r).real {0} := poissonMeasure_real_singleton_pos 0 hr
    have hsum : (poissonMeasure r).real {0} + q₁ ≤ 1 := by
      have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
      have hle : (poissonMeasure r).real ({0} ∪ {1}) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      rwa [measureReal_union hdisj (measurableSet_singleton 1)] at hle
    linarith
  have hcc : alohaTiltedDerivCC b p 1 0 0 = q₁ * (1 - q₁) := by
    rw [alohaTiltedDerivCC_def, alohaTiltedPartition_zero_zero]
    have hIic1 : Finset.Iic 1 = {0, 1} := by decide
    simp only [hIic1, zero_add, zero_mul, Real.exp_zero, mul_one, one_pow, div_one,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, Nat.cast_one, one_pow, one_mul]
    dsimp only [q₁]; ring
  rw [hcc]
  nlinarith [sq_nonneg q₁]

/-- Counterexample at `κ = 1` to `main.tex:856`: for every `0 < b`, `0 < p` with `p ≠ p_*`,
`a_p'(s_p) ≠ p * (d/dp) s_p` because the missing denominator `∂_C^2 φ(0, 0)` lies in `(0, 1)`. -/
theorem not_deriv_alohaMinAttemptRate_throughput_eq_mul_deriv {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (hne : p ≠ alohaOptimalProb b 1) :
    deriv (alohaMinAttemptRate b p 1) (alohaThroughputIB b p 1) ≠
      p * deriv (fun p' ↦ alohaThroughputIB b p' 1) p := by
  have hderiv_eq : deriv (fun p' ↦ alohaThroughputIB b p' 1) p =
      b * Real.exp (-(b * p)) * (1 - b * p) := by
    rw [(hasDerivAt_alohaThroughputIB b p le_rfl).deriv]
    simp
  have hne_bp : b * p ≠ 1 := by
    intro h
    apply hne
    rw [alohaOptimalProb_def, alohaOptimalAttemptRate_one]
    exact eq_div_of_mul_eq hb.ne' (by linarith)
  have hsp_ne : deriv (fun p' ↦ alohaThroughputIB b p' 1) p ≠ 0 := by
    rw [hderiv_eq]
    exact mul_ne_zero (mul_ne_zero hb.ne' (Real.exp_pos _).ne') (sub_ne_zero.mpr hne_bp.symm)
  obtain ⟨hcc_pos, hcc_lt⟩ := alohaTiltedDerivCC_zero_zero_lt_one_at_one hb hp
  rw [deriv_alohaMinAttemptRate_throughput hb hp le_rfl]
  intro heq
  have hdiv_eq : p / alohaTiltedDerivCC b p 1 0 0 = p := by
    have hmul : (p / alohaTiltedDerivCC b p 1 0 0) *
        deriv (fun p' ↦ alohaThroughputIB b p' 1) p =
        p * deriv (fun p' ↦ alohaThroughputIB b p' 1) p := by
      simpa [mul_assoc] using heq
    exact mul_right_cancel₀ hsp_ne hmul
  have hinv_eq : alohaTiltedDerivCC b p 1 0 0 = 1 := by
    have hp1 : p * (alohaTiltedDerivCC b p 1 0 0)⁻¹ = p * 1 := by
      simpa [div_eq_mul_inv] using hdiv_eq
    have h2 : (alohaTiltedDerivCC b p 1 0 0)⁻¹ = 1 := mul_left_cancel₀ hp.ne' hp1
    exact inv_eq_one.mp h2
  linarith

end Papers.arxiv_2301_08180
