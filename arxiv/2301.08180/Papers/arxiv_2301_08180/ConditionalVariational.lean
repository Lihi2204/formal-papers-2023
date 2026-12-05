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

public import Papers.arxiv_2301_08180.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Probability.Moments.Tilted
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Conditional Variational Analysis and Exponential Tilting for Scenario `(IB)`

Contracted `(a, s)` and `s`-marginal relative-entropy rate functions, linear independence of the
tilting basis, 2D exponential tilting `μ^{(B, C)}` with log-partition `φ(B, C)` and partial
derivatives, strict convexity `∂_C^2 φ > 0`, KL divergence identity `\eqref{Iminrident}`, global
variational optimality, and 2D moment bijectivity onto `{(a, s) : 0 < s < κ ∧ s < a}` from Wolfgang
König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and
analysis of bad events* (`arXiv:2301.08180v1`, `main.tex`). All
results are proved under standard Lean axioms.

## Main declarations

- **Contracted rate functions (`Remark 1.2`, `Remark 1.5`)**: `alohaJointRateLIB`,
  `alohaJointRateLIB_eq_iInf`, `alohaSuccessRateLIB`, `alohaSuccessRateLIB_eq_iInf`,
  `integrable_natCast_of_klDiv_poisson_ne_top`.
- **Tilting basis & 2D exponential tilting (`\eqref{min2}`–`\eqref{Iminrident}`)**:
  `linearIndependent_alohaTiltingBasis`, `eq_zero_of_linearComb_alohaTiltingBasis`,
  `alohaTiltedPartition`, `alohaTiltedLogPartition`, `alohaTiltedProb`, `alohaTiltedDerivB`,
  `alohaTiltedDerivC`, `alohaTiltedDerivCC`, `alohaTiltedDerivBC`,
  `hasDerivAt_alohaTiltedLogPartition_left`, `hasDerivAt_alohaTiltedLogPartition_right`,
  `hasDerivAt_alohaTiltedDerivC_right`, `hasDerivAt_alohaTiltedDerivB_right`,
  `hasDerivAt_alohaTiltedDerivC_left`, `alohaTiltedDerivCC_pos`, `klDiv_alohaTiltedProb`,
  `alohaJointRateLIB_alohaTiltedDeriv`, `eq_alohaTiltedProb_of_klDiv_le`, `alohaTiltedDeriv_inj`,
  `existsUnique_alohaTiltedDeriv_eq`.

## Source correspondence

- `main.tex`, §1.4.1 (`Remark 1.2`,
  `Remark 1.5`): contracted `(a, s)` and `s` rate functions.
- `main.tex`, §3.2 (`\label{sec-fewsuccesses}`,
  `\eqref{min2}`–`\eqref{Iminrident}`): 2D exponential tilting, log-partition derivatives,
  variational optimality, and 2D moment bijectivity (1D success tilt `C(s)`, `a_p(s)`, and
  `Theorem 1.15` / `Lemma 3.1` are in `ConditionalThroughput.lean`).

## Formalization Notes

None (discrepancies in Theorem 1.15 and Lemma 3.1 are proved in `ConditionalThroughput.lean`). -/

public section
noncomputable section

namespace Papers.arxiv_2301_08180

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Contracted `(a, s)` and `s`-marginal rate functions -/

/-- Contracted `(a, s)` rate function `inf_r I_{L,IB}(a, s, r)` for scenario `(IB)`. -/
def alohaJointRateLIB (b p : ℝ) (κ : ℕ) (a s : ℝ) : ℝ≥0∞ :=
  ⨅ r : ℝ, alohaRateLIB b p κ (a, s, r)

theorem alohaJointRateLIB_def {b p : ℝ} {κ : ℕ} {a s : ℝ} :
    alohaJointRateLIB b p κ a s = ⨅ r : ℝ, alohaRateLIB b p κ (a, s, r) := (rfl)

/-- Variational identity equating `alohaJointRateLIB b p κ a s` to the infimum of relative entropy
over probability measures on `ℕ` with mean `a` and truncated sum `s`. -/
theorem alohaJointRateLIB_eq_iInf (b p : ℝ) (κ : ℕ) (a s : ℝ) :
    alohaJointRateLIB b p κ a s =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = a ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [alohaJointRateLIB_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ ↦ le_iInf fun ⟨hint, ha, hs⟩ ↦ ?_
    refine (iInf_le (fun r' ↦ alohaRateLIB b p κ (a, s, r'))
      (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})).trans ?_
    rw [alohaRateLIB_def]
    exact (iInf_le _ μ).trans (iInf_le _ (hasAlohaIBMoments_iff.mpr ⟨hint, ha, hs, rfl⟩))
  · refine le_iInf fun r ↦ ?_
    rw [alohaRateLIB_def]
    refine le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_
    obtain ⟨hint, ha, hs, _⟩ := hasAlohaIBMoments_iff.mp hμ
    exact (iInf_le _ μ).trans (iInf_le _ ⟨hint, ha, hs⟩)

/-- Contracted `s`-marginal rate function `inf_a alohaJointRateLIB b p κ a s`. -/
def alohaSuccessRateLIB (b p : ℝ) (κ : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ⨅ a : ℝ, alohaJointRateLIB b p κ a s

theorem alohaSuccessRateLIB_def {b p : ℝ} {κ : ℕ} {s : ℝ} :
    alohaSuccessRateLIB b p κ s = ⨅ a : ℝ, alohaJointRateLIB b p κ a s := (rfl)

/-- Summability of `k ↦ Poi(r)({k}) * exp(t * k)` on `ℕ`. -/
theorem summable_exp_mul_poisson (r : ℝ≥0) (t : ℝ) :
    Summable (fun k : ℕ ↦ (poissonMeasure r).real {k} * Real.exp (t * (k : ℝ))) := by
  refine (hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [poissonMeasure_real_singleton, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

/-- Exponential MGF identity `∑ Poi(r)({k}) * exp(t * k) = exp(r * (exp t - 1))`. -/
theorem hasSum_exp_mul_poisson (r : ℝ≥0) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * Real.exp (t * (k : ℝ)))
      (Real.exp ((r : ℝ) * (Real.exp t - 1))) := by
  have h := hasSum_pow_poissonMeasure r (Real.exp t)
  rw [mul_comm (Real.exp t - 1) (r : ℝ)] at h
  refine h.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

/-- Integrability of `k ↦ exp(t * k)` under `Poi(r)`. -/
theorem integrable_exp_mul_poisson (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (summable_exp_mul_poisson r t).congr fun k ↦ ?_
  rw [poissonMeasure_real_singleton, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Finite relative entropy against `Poi(r)` implies integrability of `k ↦ (k : ℝ)`. -/
theorem integrable_natCast_of_klDiv_poisson_ne_top {μ : ProbabilityMeasure ℕ} {r : ℝ≥0}
    (hkl : klDiv (μ : Measure ℕ) (poissonMeasure r) ≠ ∞) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
  let f : ℕ → ℕ → ℝ := fun M k ↦ min (k : ℝ) (M : ℝ)
  have hf_nonneg : ∀ M k, 0 ≤ f M k := fun M k ↦ le_min (Nat.cast_nonneg k) (Nat.cast_nonneg M)
  have hf_int : ∀ M, Integrable (f M) (μ : Measure ℕ) := fun M ↦
    Integrable.of_bound measurable_from_top.aestronglyMeasurable (M : ℝ)
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (hf_nonneg M k)]; exact min_le_right _ _)
  have hexp1 : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (poissonMeasure r) :=
    integrable_exp_mul_poisson r 1
  have hbound : ∀ M : ℕ, ∫⁻ k, ENNReal.ofReal (f M k) ∂(μ : Measure ℕ) ≤
      ENNReal.ofReal ((klDiv (μ : Measure ℕ) (poissonMeasure r)).toReal +
        (r : ℝ) * (Real.exp 1 - 1)) := by
    intro M
    have hfm : Integrable (fun k ↦ Real.exp (f M k)) (poissonMeasure r) :=
      hexp1.mono' measurable_from_top.aestronglyMeasurable (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        exact Real.exp_le_exp.mpr (min_le_left _ _))
    have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (ofReal_integral_sub_log_le_klDiv (μ := poissonMeasure r) (ν := (μ : Measure ℕ))
        hfm (hf_int M))
    have h1 : ∫ k, Real.exp (1 * (k : ℝ)) ∂poissonMeasure r =
        Real.exp ((r : ℝ) * (Real.exp 1 - 1)) := by
      rw [integral_poissonMeasure' hexp1, ← (hasSum_exp_mul_poisson r 1).tsum_eq]
      exact tsum_congr fun n ↦ by simp only [poissonMeasure_real_singleton, smul_eq_mul]
    have hpos : (1 : ℝ) ≤ ∫ k, Real.exp (f M k) ∂poissonMeasure r := by
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂poissonMeasure r := by simp
        _ ≤ ∫ k, Real.exp (f M k) ∂poissonMeasure r :=
            integral_mono (integrable_const _) hfm fun k ↦ Real.one_le_exp (hf_nonneg M k)
    have hle : ∫ k, Real.exp (f M k) ∂poissonMeasure r ≤ Real.exp ((r : ℝ) * (Real.exp 1 - 1)) := by
      rw [← h1]
      refine integral_mono hfm hexp1 fun k ↦ ?_
      rw [one_mul]; exact Real.exp_le_exp.mpr (min_le_left _ _)
    have hlog : Real.log (∫ k, Real.exp (f M k) ∂poissonMeasure r) ≤
        (r : ℝ) * (Real.exp 1 - 1) := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hle
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int M) (Eventually.of_forall (hf_nonneg M))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : ∀ k : ℕ, ENNReal.ofReal (k : ℝ) = ⨆ M : ℕ, ENNReal.ofReal (f M k) := fun k ↦
    le_antisymm (le_iSup_of_le k (by simp [f]))
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hlint : ∫⁻ k, ENNReal.ofReal (k : ℝ) ∂(μ : Measure ℕ) < ∞ := by
    have hlint_eq : ∫⁻ k, ENNReal.ofReal (k : ℝ) ∂(μ : Measure ℕ) =
        ∫⁻ k, ⨆ M : ℕ, ENNReal.ofReal (f M k) ∂(μ : Measure ℕ) := lintegral_congr hsup
    have hlint_swap : ∫⁻ k, ⨆ M : ℕ, ENNReal.ofReal (f M k) ∂(μ : Measure ℕ) =
        ⨆ M : ℕ, ∫⁻ k, ENNReal.ofReal (f M k) ∂(μ : Measure ℕ) :=
      lintegral_iSup (f := fun M k ↦ ENNReal.ofReal (f M k)) (fun _ ↦ measurable_from_top)
        (fun _ _ hMN k ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hMN)))
    rw [hlint_eq, hlint_swap]
    exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact hlint.trans_eq' (lintegral_congr fun k ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg k)])

/-- Variational identity equating `alohaSuccessRateLIB b p κ s` to the infimum of relative entropy
over probability measures on `ℕ` with truncated sum `s`. -/
theorem alohaSuccessRateLIB_eq_iInf (b p : ℝ) (κ : ℕ) (s : ℝ) :
    alohaSuccessRateLIB b p κ s =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
  rw [alohaSuccessRateLIB_def]
  simp_rw [alohaJointRateLIB_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ ↦ le_iInf fun hs ↦ ?_
    by_cases hkl : klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) = ∞
    · simp [hkl]
    · have hint := integrable_natCast_of_klDiv_poisson_ne_top hkl
      exact (iInf_le _ (∫ k, (k : ℝ) ∂(μ : Measure ℕ))).trans
        ((iInf_le _ μ).trans (iInf_le _ ⟨hint, rfl, hs⟩))
  · refine le_iInf fun a ↦ le_iInf fun μ ↦ le_iInf fun ⟨_, _, hs⟩ ↦ ?_
    exact (iInf_le _ μ).trans (iInf_le _ hs)

/-! ### 2. Linear independence, 2D exponential tilting, and variational bijectivity -/

/-- The three moment functions `1`, `k ↦ k`, and `k ↦ k 1_{k ≤ κ}` on `ℕ` are linearly independent
over `ℝ` whenever `1 ≤ κ`. -/
theorem linearIndependent_alohaTiltingBasis {κ : ℕ} (hκ : 1 ≤ κ) :
    LinearIndependent ℝ
      ![(fun _ : ℕ ↦ (1 : ℝ)), (fun k : ℕ ↦ (k : ℝ)),
        (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_three] using congrFun hg 0
  have hg1 : g 0 + g 1 + g 2 = 0 := by
    simpa [Fin.sum_univ_three, hκ] using congrFun hg 1
  have hgκ : g 0 + g 1 * ((κ + 1 : ℕ) : ℝ) = 0 := by
    simpa [Fin.sum_univ_three, show ¬ (κ + 1 ≤ κ) by omega] using congrFun hg (κ + 1)
  have h1 : g 1 = 0 := by
    rw [hg0, zero_add] at hgκ
    exact (mul_eq_zero.mp hgκ).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero κ))
  have h2 : g 2 = 0 := by linarith
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact hg0
  · exact h1
  · exact h2
  · omega

/-- Any vanishing real linear combination of `1`, `k ↦ k`, and `k ↦ k 1_{k ≤ κ}` (`1 ≤ κ`) has all
coefficients equal to zero. -/
theorem eq_zero_of_linearComb_alohaTiltingBasis {κ : ℕ} (hκ : 1 ≤ κ) {A B C : ℝ}
    (h : ∀ k : ℕ, A + B * (k : ℝ) + C * (if k ≤ κ then (k : ℝ) else 0) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := h 0; have h1 := h 1; have hκ1 := h (κ + 1)
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.zero_le, ↓reduceIte] at h0
  simp only [Nat.cast_one, mul_one, hκ, ↓reduceIte] at h1
  simp only [show ¬ (κ + 1 ≤ κ) by omega, ↓reduceIte, mul_zero, add_zero] at hκ1
  have hB : B = 0 := by
    rw [h0, zero_add] at hκ1
    exact (mul_eq_zero.mp hκ1).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero κ))
  exact ⟨h0, hB, by linarith⟩

/-- Split a summable series on `ℕ` at `κ` into `Finset.Iic κ` plus `tsum` over `κ < k`. -/
theorem sum_Iic_add_tsum_Ioi (κ : ℕ) {f : ℕ → ℝ} (hf : Summable f) :
    (∑ k ∈ Finset.Iic κ, f k) + ∑' k : {k : ℕ // κ < k}, f k.1 = ∑' k : ℕ, f k := by
  let e : {k : ℕ // κ < k} ≃ ↑(Finset.Iic κ : Set ℕ)ᶜ :=
    Equiv.subtypeEquivRight fun k ↦ by simp
  rw [show (∑' k : {k : ℕ // κ < k}, f k.1) = ∑' k : ↑(Finset.Iic κ : Set ℕ)ᶜ, f k.1 from
    e.tsum_eq (fun k : ↑(Finset.Iic κ : Set ℕ)ᶜ ↦ f k.1), hf.sum_add_tsum_compl]

/-- First exponential moment identity `∑ k · Poi(r)(k) e^{Bk} = r e^B exp(r(e^B - 1))`. -/
theorem hasSum_natCast_mul_exp_mul_poisson (r : ℝ≥0) (B : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (poissonMeasure r).real {k} * Real.exp (B * (k : ℝ)))
      ((r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1))) := by
  have h := (hasSum_exp_mul_poisson r B).mul_left ((r : ℝ) * Real.exp B)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine h.congr_fun fun k ↦ ?_
  simp only [poissonMeasure_real_singleton, Nat.cast_add, Nat.cast_one, Nat.factorial_succ,
    Nat.cast_mul, pow_succ', mul_add, mul_one, Real.exp_add]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hfac]

private lemma tsum_Ioi_poisson_exp (r : ℝ≥0) (κ : ℕ) (B : ℝ) :
    (∑' k : {k : ℕ // κ < k}, (poissonMeasure r).real {k.1} * Real.exp (B * (k.1 : ℝ))) =
      Real.exp ((r : ℝ) * (Real.exp B - 1)) -
        ∑ k ∈ Finset.Iic κ, (poissonMeasure r).real {k} * Real.exp (B * (k : ℝ)) := by
  linarith [sum_Iic_add_tsum_Ioi κ (summable_exp_mul_poisson r B),
    (hasSum_exp_mul_poisson r B).tsum_eq]

private lemma tsum_Ioi_poisson_natCast_exp (r : ℝ≥0) (κ : ℕ) (B : ℝ) :
    (∑' k : {k : ℕ // κ < k},
        (k.1 : ℝ) * (poissonMeasure r).real {k.1} * Real.exp (B * (k.1 : ℝ))) =
      (r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1)) -
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure r).real {k} * Real.exp (B * (k : ℝ)) := by
  linarith [sum_Iic_add_tsum_Ioi κ (hasSum_natCast_mul_exp_mul_poisson r B).summable,
    (hasSum_natCast_mul_exp_mul_poisson r B).tsum_eq]

private lemma sum_Iic_mul_sub_exp (κ : ℕ) (c : ℕ → ℝ) (D B : ℝ) :
    (∑ k ∈ Finset.Iic κ, c k * (Real.exp (D * (k : ℝ)) - Real.exp (B * (k : ℝ)))) =
      (∑ k ∈ Finset.Iic κ, c k * Real.exp (D * (k : ℝ))) -
        ∑ k ∈ Finset.Iic κ, c k * Real.exp (B * (k : ℝ)) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _

/-- Integrability of `k ↦ if k ≤ κ then k else 0` under any finite measure on `ℕ`. -/
theorem integrable_ite_le (μ : Measure ℕ) [IsFiniteMeasure μ] (κ : ℕ) :
    Integrable (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) μ :=
  Integrable.of_bound measurable_from_top.aestronglyMeasurable (κ : ℝ)
    (Eventually.of_forall fun k ↦ by
      split_ifs with hk <;> [exact (Real.norm_of_nonneg (Nat.cast_nonneg k)).trans_le
        (Nat.cast_le.mpr hk); simp])

/-- Truncated sum `∑_{k ≤ κ} k μ({k})` expressed as a Lebesgue integral. -/
theorem sum_Iic_mul_eq_integral (κ : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] :
    (∑ k ∈ Finset.Iic κ, (k : ℝ) * μ.real {k}) =
      ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂μ := by
  have hfn : (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) =
      fun k : ℕ ↦ ∑ j ∈ Finset.Iic κ, ({j} : Set ℕ).indicator (fun _ ↦ (j : ℝ)) k := by
    ext k; by_cases hk : k ≤ κ
    · rw [ite_eq_left hk, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk' ↦ absurd (Finset.mem_Iic.mpr hk) hk')]; simp
    · rw [ite_eq_right hk, Finset.sum_eq_zero]
      intro j hj; simp [show k ≠ j from fun h ↦ hk (h ▸ Finset.mem_Iic.mp hj)]
  rw [hfn, integral_finsetSum (Finset.Iic κ)
    (fun j _ ↦ (integrable_const (j : ℝ)).indicator (measurableSet_singleton j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul, mul_comm]

/-- Exponential integrability of the 2D tilt function under `Poi(b p)`. -/
theorem integrable_exp_alohaTilt (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0))
      (poissonMeasure (Real.toNNReal (b * p))) := by
  refine ((integrable_exp_mul_poisson (Real.toNNReal (b * p)) B).const_mul
    (Real.exp (|C| * (κ : ℝ)))).mono' measurable_from_top.aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, mul_comm (Real.exp (|C| * _))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  split_ifs with hk
  · calc C * (k : ℝ) ≤ |C| * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg k)
        _ ≤ |C| * (κ : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (abs_nonneg C)
  · positivity

/-- Partition function `Z(B, C)` for the 2D exponential tilt of `Poi(b p)` along
`k ↦ (k, k 1_{k ≤ κ})`. -/
def alohaTiltedPartition (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  (∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
    Real.exp ((B + C) * (k : ℝ))) +
  ∑' k : {k : ℕ // κ < k}, (poissonMeasure (Real.toNNReal (b * p))).real {k.1} *
    Real.exp (B * (k.1 : ℝ))

theorem alohaTiltedPartition_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedPartition b p κ B C =
      (∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) +
      ∑' k : {k : ℕ // κ < k}, (poissonMeasure (Real.toNNReal (b * p))).real {k.1} *
        Real.exp (B * (k.1 : ℝ)) := (rfl)

/-- Closed-form expression for `alohaTiltedPartition` as an exponential MGF plus a finite sum. -/
theorem alohaTiltedPartition_eq_exp_add_sum (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaTiltedPartition b p κ B C =
      Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ))) := by
  rw [alohaTiltedPartition_def, tsum_Ioi_poisson_exp, sum_Iic_mul_sub_exp]; ring

/-- Strict positivity `0 < alohaTiltedPartition b p κ B C` for all parameters. -/
theorem alohaTiltedPartition_pos (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    0 < alohaTiltedPartition b p κ B C := by
  rw [alohaTiltedPartition_def]
  have h0_pos : 0 < (poissonMeasure (Real.toNNReal (b * p))).real {0} *
      Real.exp ((B + C) * ((0 : ℕ) : ℝ)) := by
    rw [poissonMeasure_real_singleton, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; positivity
  have hsum_pos : 0 < ∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
      Real.exp ((B + C) * (k : ℝ)) :=
    Finset.sum_pos' (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le κ), h0_pos⟩
  have htail : 0 ≤ ∑' k : {k : ℕ // κ < k},
      (poissonMeasure (Real.toNNReal (b * p))).real {k.1} * Real.exp (B * (k.1 : ℝ)) :=
    tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  linarith

/-- Normalization `alohaTiltedPartition b p κ 0 0 = 1`. -/
@[simp, grind =] theorem alohaTiltedPartition_zero_zero (b p : ℝ) (κ : ℕ) :
    alohaTiltedPartition b p κ 0 0 = 1 := by
  simp [alohaTiltedPartition_eq_exp_add_sum]

/-- Integral representation of `alohaTiltedPartition` as the MGF of the 2D tilting function. -/
theorem alohaTiltedPartition_eq_integral (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaTiltedPartition b p κ B C =
      ∫ k : ℕ, Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0)
        ∂poissonMeasure (Real.toNNReal (b * p)) := by
  let r := Real.toNNReal (b * p)
  have hint := integrable_exp_alohaTilt b p κ B C
  rw [integral_poissonMeasure' hint]
  have hsumm : Summable fun k : ℕ ↦ (poissonMeasure r).real {k} *
      Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) :=
    (integrable_poissonMeasure_iff.mp hint).congr fun k ↦ by
      rw [poissonMeasure_real_singleton, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htsum_eq : ∑' k : ℕ, (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) •
      Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) =
      ∑' k : ℕ, (poissonMeasure r).real {k} *
        Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) :=
    tsum_congr fun k ↦ by rw [poissonMeasure_real_singleton, smul_eq_mul]
  rw [htsum_eq, ← sum_Iic_add_tsum_Ioi κ hsumm, alohaTiltedPartition_def]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_Iic.mp hk), add_mul]
  · exact tsum_congr fun k ↦ by rw [ite_eq_right (not_le.mpr k.2), add_zero]

/-- Log-partition function `φ(B, C) = log Z(B, C)` for the 2D exponential tilt of `Poi(b p)`. -/
def alohaTiltedLogPartition (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  Real.log (alohaTiltedPartition b p κ B C)

theorem alohaTiltedLogPartition_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedLogPartition b p κ B C = Real.log (alohaTiltedPartition b p κ B C) := (rfl)

/-- Normalization `alohaTiltedLogPartition b p κ 0 0 = 0`. -/
@[simp, grind =] theorem alohaTiltedLogPartition_zero_zero (b p : ℝ) (κ : ℕ) :
    alohaTiltedLogPartition b p κ 0 0 = 0 := by
  simp [alohaTiltedLogPartition_def]

/-- 2D exponentially tilted probability measure `μ^{(B, C)}` on `ℕ` with reference `Poi(b p)`. -/
def alohaTiltedProb (b p : ℝ) (κ : ℕ) (B C : ℝ) : ProbabilityMeasure ℕ :=
  ⟨(poissonMeasure (Real.toNNReal (b * p))).tilted
      (fun k : ℕ ↦ B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0),
    isProbabilityMeasure_tilted (integrable_exp_alohaTilt b p κ B C)⟩

theorem alohaTiltedProb_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    (alohaTiltedProb b p κ B C : Measure ℕ) =
      (poissonMeasure (Real.toNNReal (b * p))).tilted
        (fun k : ℕ ↦ B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) := (rfl)

/-- At `B = 0`, `alohaTiltedProb b p κ 0 C` equals the 1D exponential tilt along
`k ↦ C k 1_{k ≤ κ}`. -/
theorem alohaTiltedProb_zero_eq_tilted (b p : ℝ) (κ : ℕ) (C : ℝ) :
    (alohaTiltedProb b p κ 0 C : Measure ℕ) =
      (poissonMeasure (Real.toNNReal (b * p))).tilted
        (fun k : ℕ ↦ C * if k ≤ κ then (k : ℝ) else 0) := by
  rw [alohaTiltedProb_def]; congr 1; ext k; split_ifs <;> ring

/-- Singleton mass of `alohaTiltedProb b p κ B C` at `k ≤ κ`. -/
theorem alohaTiltedProb_real_singleton_of_le (b p : ℝ) {κ k : ℕ} (hk : k ≤ κ) (B C : ℝ) :
    (alohaTiltedProb b p κ B C : Measure ℕ).real {k} =
      (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ)) / alohaTiltedPartition b p κ B C := by
  rw [alohaTiltedProb_def, Measure.real_def, TauCeti.tilted_singleton,
    ← alohaTiltedPartition_eq_integral, ite_eq_left hk]
  have hZ := alohaTiltedPartition_pos b p κ B C
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def, add_mul]
  ring

/-- Singleton mass of `alohaTiltedProb b p κ B C` at `κ < k`. -/
theorem alohaTiltedProb_real_singleton_of_gt (b p : ℝ) {κ k : ℕ} (hk : κ < k) (B C : ℝ) :
    (alohaTiltedProb b p κ B C : Measure ℕ).real {k} =
      (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp (B * (k : ℝ)) / alohaTiltedPartition b p κ B C := by
  rw [alohaTiltedProb_def, Measure.real_def, TauCeti.tilted_singleton,
    ← alohaTiltedPartition_eq_integral, ite_eq_right (not_le.mpr hk), add_zero]
  have hZ := alohaTiltedPartition_pos b p κ B C
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def]
  ring

/-- Integrability of `k ↦ (k : ℝ)` under `alohaTiltedProb b p κ B C`. -/
theorem integrable_natCast_alohaTiltedProb (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (alohaTiltedProb b p κ B C : Measure ℕ) := by
  rw [alohaTiltedProb_def, integrable_tilted_iff (integrable_exp_alohaTilt b p κ B C)]
  refine ((integrable_exp_mul_poisson (Real.toNNReal (b * p)) (B + 1)).const_mul
    (Real.exp (|C| * (κ : ℝ)))).mono' measurable_from_top.aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg k)),
    Real.exp_add, mul_assoc, mul_comm (Real.exp (|C| * _))]
  have hk_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hC : Real.exp (if k ≤ κ then C * (k : ℝ) else 0) ≤ Real.exp (|C| * (κ : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    split_ifs with hk
    · calc C * (k : ℝ) ≤ |C| * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg k)
        _ ≤ |C| * (κ : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (abs_nonneg C)
    · positivity
  calc Real.exp (B * (k : ℝ)) * (Real.exp (if k ≤ κ then C * (k : ℝ) else 0) * (k : ℝ))
      ≤ Real.exp (B * (k : ℝ)) * (Real.exp (|C| * (κ : ℝ)) * Real.exp (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hC hk_exp (Nat.cast_nonneg k)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((B + 1) * (k : ℝ)) * Real.exp (|C| * (κ : ℝ)) := by
        rw [add_mul, one_mul, Real.exp_add]; ring

/-- Partial derivative `∂_B φ(B, C)` of `alohaTiltedLogPartition`. -/
def alohaTiltedDerivB (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
    Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
    ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
      (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) /
    alohaTiltedPartition b p κ B C

theorem alohaTiltedDerivB_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedDerivB b p κ B C =
      ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
        Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) /
        alohaTiltedPartition b p κ B C := (rfl)

/-- Partial derivative `∂_C φ(B, C)` of `alohaTiltedLogPartition`. -/
def alohaTiltedDerivC (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
    Real.exp ((B + C) * (k : ℝ))) / alohaTiltedPartition b p κ B C

theorem alohaTiltedDerivC_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedDerivC b p κ B C =
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) / alohaTiltedPartition b p κ B C := (rfl)

/-- Second partial derivative `∂_C^2 φ(B, C)` of `alohaTiltedLogPartition`. -/
def alohaTiltedDerivCC (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
    Real.exp ((B + C) * (k : ℝ))) * alohaTiltedPartition b p κ B C -
    (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
      Real.exp ((B + C) * (k : ℝ))) ^ 2) / (alohaTiltedPartition b p κ B C) ^ 2

theorem alohaTiltedDerivCC_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedDerivCC b p κ B C =
      ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) * alohaTiltedPartition b p κ B C -
        (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          Real.exp ((B + C) * (k : ℝ))) ^ 2) / (alohaTiltedPartition b p κ B C) ^ 2 := (rfl)

/-- Mixed second partial derivative `∂_B ∂_C φ(B, C)` of `alohaTiltedLogPartition`. -/
def alohaTiltedDerivBC (b p : ℝ) (κ : ℕ) (B C : ℝ) : ℝ :=
  ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
    Real.exp ((B + C) * (k : ℝ))) * alohaTiltedPartition b p κ B C -
    ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
      Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) *
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ)))) / (alohaTiltedPartition b p κ B C) ^ 2

theorem alohaTiltedDerivBC_def {b p : ℝ} {κ : ℕ} {B C : ℝ} :
    alohaTiltedDerivBC b p κ B C =
      ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) * alohaTiltedPartition b p κ B C -
        ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
          Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
          ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
            (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) *
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
            Real.exp ((B + C) * (k : ℝ)))) / (alohaTiltedPartition b p κ B C) ^ 2 := (rfl)

/-- Sum-plus-tail expression for `alohaTiltedDerivB`. -/
theorem alohaTiltedDerivB_eq_sum_add_tsum (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaTiltedDerivB b p κ B C =
      ((∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          Real.exp ((B + C) * (k : ℝ))) +
        ∑' k : {k : ℕ // κ < k}, (k.1 : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k.1} *
          Real.exp (B * (k.1 : ℝ))) / alohaTiltedPartition b p κ B C := by
  rw [alohaTiltedDerivB_def, tsum_Ioi_poisson_natCast_exp, sum_Iic_mul_sub_exp]
  congr 1; ring

/-- Mean attempt rate identity `∫ k, k ∂μ^{(B, C)} = ∂_B φ(B, C)`. -/
theorem alohaTiltedDerivB_eq_integral (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaTiltedDerivB b p κ B C = ∫ k : ℕ, (k : ℝ) ∂(alohaTiltedProb b p κ B C : Measure ℕ) := by
  let r := Real.toNNReal (b * p)
  rw [alohaTiltedProb_def, integral_tilted, ← alohaTiltedPartition_eq_integral]
  have hint : Integrable (fun k : ℕ ↦ (Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) /
      alohaTiltedPartition b p κ B C) • (k : ℝ)) (poissonMeasure r) := by
    have h := (integrable_tilted_iff (integrable_exp_alohaTilt b p κ B C) (fun k : ℕ ↦ (k : ℝ))).mp
      (integrable_natCast_alohaTiltedProb b p κ B C)
    exact (h.const_mul (alohaTiltedPartition b p κ B C)⁻¹).congr (Eventually.of_forall fun k ↦ by
      simp only [smul_eq_mul]; ring)
  rw [integral_poissonMeasure' hint]
  have hsumm : Summable fun k : ℕ ↦ (k : ℝ) * (poissonMeasure r).real {k} *
      Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) := by
    refine ((integrable_poissonMeasure_iff.mp hint).mul_left
      (alohaTiltedPartition b p κ B C)).congr fun k ↦ ?_
    have hZ := alohaTiltedPartition_pos b p κ B C
    rw [poissonMeasure_real_singleton, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hZ.le) (Nat.cast_nonneg k))]
    field_simp [hZ.ne']
  have htsum_eq : ∑' k : ℕ, (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) •
      ((Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) /
        alohaTiltedPartition b p κ B C) • (k : ℝ)) =
      (∑' k : ℕ, (k : ℝ) * (poissonMeasure r).real {k} *
        Real.exp (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0)) /
        alohaTiltedPartition b p κ B C := by
    rw [← tsum_div_const]
    exact tsum_congr fun k ↦ by rw [poissonMeasure_real_singleton, smul_eq_mul, smul_eq_mul]; ring
  rw [htsum_eq, ← sum_Iic_add_tsum_Ioi κ hsumm, alohaTiltedDerivB_eq_sum_add_tsum]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_Iic.mp hk), add_mul]
  · exact tsum_congr fun k ↦ by rw [ite_eq_right (not_le.mpr k.2), add_zero]

/-- Truncated first-moment identity `∑_{k ≤ κ} k μ^{(B, C)}(k) = ∂_C φ(B, C)`. -/
theorem alohaTiltedDerivC_eq_sum (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaTiltedDerivC b p κ B C =
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * (alohaTiltedProb b p κ B C : Measure ℕ).real {k} := by
  rw [alohaTiltedDerivC_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [alohaTiltedProb_real_singleton_of_le b p (Finset.mem_Iic.mp hk) B C]; ring

@[simp, grind =] theorem alohaTiltedDerivB_zero_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    alohaTiltedDerivB b p κ 0 0 = b * p := by
  simp [alohaTiltedDerivB_def, Real.coe_toNNReal _ (mul_nonneg hb hp)]

@[simp, grind =] theorem alohaTiltedDerivC_zero_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    alohaTiltedDerivC b p κ 0 0 = alohaThroughputIB b p κ := by
  rw [alohaTiltedDerivC_def, alohaTiltedPartition_zero_zero, div_one, alohaThroughputIB_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hb hp), zero_add, zero_mul,
      Real.exp_zero, mul_one]; ring

private lemma hasDerivAt_alohaTiltedPartition_left (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun B' ↦ alohaTiltedPartition b p κ B' C)
      ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
        Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) B := by
  rw [show (fun B' ↦ alohaTiltedPartition b p κ B' C) = fun B' ↦
      Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B' - 1)) +
        ∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B' + C) * (k : ℝ)) - Real.exp (B' * (k : ℝ)))
    from funext fun B' ↦ alohaTiltedPartition_eq_exp_add_sum b p κ B' C]
  have h1 : HasDerivAt (fun B' : ℝ ↦ Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B' - 1)))
      ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
        Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1))) B := by
    convert (((Real.hasDerivAt_exp B).sub_const 1).const_mul _).exp using 1; ring
  have h2 : HasDerivAt (fun B' : ℝ ↦ ∑ k ∈ Finset.Iic κ,
        (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B' + C) * (k : ℝ)) - Real.exp (B' * (k : ℝ))))
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        (Real.exp ((B + C) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) B := by
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      (((((hasDerivAt_id' B).add_const C).mul_const (k : ℝ)).exp).sub
        (((hasDerivAt_id' B).mul_const (k : ℝ)).exp)).const_mul
          ((poissonMeasure (Real.toNNReal (b * p))).real {k}) using 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact h1.add h2

private lemma hasDerivAt_alohaTiltedPartition_right (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun C' ↦ alohaTiltedPartition b p κ B C')
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) C := by
  rw [show (fun C' ↦ alohaTiltedPartition b p κ B C') = fun C' ↦
      Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C') * (k : ℝ)) - Real.exp (B * (k : ℝ)))
    from funext fun C' ↦ alohaTiltedPartition_eq_exp_add_sum b p κ B C']
  convert (hasDerivAt_const C _).add (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
    (((((hasDerivAt_id' C).const_add B).mul_const (k : ℝ)).exp).sub_const
      (Real.exp (B * (k : ℝ)))).const_mul ((poissonMeasure (Real.toNNReal (b * p))).real {k}))
    using 1
  rw [zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial derivative of `B' ↦ alohaTiltedLogPartition b p κ B' C` equals `alohaTiltedDerivB`. -/
theorem hasDerivAt_alohaTiltedLogPartition_left (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun B' ↦ alohaTiltedLogPartition b p κ B' C) (alohaTiltedDerivB b p κ B C) B := by
  rw [show (fun B' ↦ alohaTiltedLogPartition b p κ B' C) =
      fun B' ↦ Real.log (alohaTiltedPartition b p κ B' C)
    from funext fun _ ↦ alohaTiltedLogPartition_def, alohaTiltedDerivB_def]
  exact (hasDerivAt_alohaTiltedPartition_left b p κ B C).log
    (alohaTiltedPartition_pos b p κ B C).ne'

/-- Partial derivative of `C' ↦ alohaTiltedLogPartition b p κ B C'` equals `alohaTiltedDerivC`. -/
theorem hasDerivAt_alohaTiltedLogPartition_right (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun C' ↦ alohaTiltedLogPartition b p κ B C') (alohaTiltedDerivC b p κ B C) C := by
  rw [show (fun C' ↦ alohaTiltedLogPartition b p κ B C') =
      fun C' ↦ Real.log (alohaTiltedPartition b p κ B C')
    from funext fun _ ↦ alohaTiltedLogPartition_def, alohaTiltedDerivC_def]
  exact (hasDerivAt_alohaTiltedPartition_right b p κ B C).log
    (alohaTiltedPartition_pos b p κ B C).ne'

/-- Second `C`-derivative of `C' ↦ alohaTiltedDerivC b p κ B C'` equals `alohaTiltedDerivCC`. -/
theorem hasDerivAt_alohaTiltedDerivC_right (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun C' ↦ alohaTiltedDerivC b p κ B C') (alohaTiltedDerivCC b p κ B C) C := by
  rw [show (fun C' ↦ alohaTiltedDerivC b p κ B C') = fun C' ↦
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C') * (k : ℝ))) / alohaTiltedPartition b p κ B C'
    from funext fun _ ↦ alohaTiltedDerivC_def, alohaTiltedDerivCC_def]
  have hnum : HasDerivAt (fun C' ↦ ∑ k ∈ Finset.Iic κ,
        (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          Real.exp ((B + C') * (k : ℝ)))
      (∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) C := by
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      ((((hasDerivAt_id' C).const_add B).mul_const (k : ℝ)).exp).const_mul
        ((k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k}) using 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  convert hnum.div (hasDerivAt_alohaTiltedPartition_right b p κ B C)
    (alohaTiltedPartition_pos b p κ B C).ne' using 1
  ring

/-- Mixed derivative of `C' ↦ alohaTiltedDerivB b p κ B C'` equals `alohaTiltedDerivBC`. -/
theorem hasDerivAt_alohaTiltedDerivB_right (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun C' ↦ alohaTiltedDerivB b p κ B C') (alohaTiltedDerivBC b p κ B C) C := by
  rw [show (fun C' ↦ alohaTiltedDerivB b p κ B C') = fun C' ↦
      ((Real.toNNReal (b * p) : ℝ) * Real.exp B *
        Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C') * (k : ℝ)) - Real.exp (B * (k : ℝ)))) /
        alohaTiltedPartition b p κ B C'
    from funext fun _ ↦ alohaTiltedDerivB_def, alohaTiltedDerivBC_def]
  have hnum : HasDerivAt (fun C' ↦
        (Real.toNNReal (b * p) : ℝ) * Real.exp B *
          Real.exp ((Real.toNNReal (b * p) : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp ((B + C') * (k : ℝ)) - Real.exp (B * (k : ℝ))))
      (∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) C := by
    convert (hasDerivAt_const C _).add (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      (((((hasDerivAt_id' C).const_add B).mul_const (k : ℝ)).exp).sub_const
        (Real.exp (B * (k : ℝ)))).const_mul
          ((k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k})) using 1
    rw [zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  convert hnum.div (hasDerivAt_alohaTiltedPartition_right b p κ B C)
    (alohaTiltedPartition_pos b p κ B C).ne' using 1

/-- Mixed derivative of `B' ↦ alohaTiltedDerivC b p κ B' C` equals `alohaTiltedDerivBC`. -/
theorem hasDerivAt_alohaTiltedDerivC_left (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    HasDerivAt (fun B' ↦ alohaTiltedDerivC b p κ B' C) (alohaTiltedDerivBC b p κ B C) B := by
  rw [show (fun B' ↦ alohaTiltedDerivC b p κ B' C) = fun B' ↦
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B' + C) * (k : ℝ))) / alohaTiltedPartition b p κ B' C
    from funext fun _ ↦ alohaTiltedDerivC_def, alohaTiltedDerivBC_def]
  have hnum : HasDerivAt (fun B' ↦ ∑ k ∈ Finset.Iic κ,
        (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          Real.exp ((B' + C) * (k : ℝ)))
      (∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp ((B + C) * (k : ℝ))) B := by
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      ((((hasDerivAt_id' B).add_const C).mul_const (k : ℝ)).exp).const_mul
        ((k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k}) using 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  convert hnum.div (hasDerivAt_alohaTiltedPartition_left b p κ B C)
    (alohaTiltedPartition_pos b p κ B C).ne' using 1
  ring

/-- Simplified form of `alohaTiltedDerivBC` at `B = 0` for `0 ≤ b`, `0 ≤ p`. -/
theorem alohaTiltedDerivBC_zero {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) (C : ℝ) :
    alohaTiltedDerivBC b p κ 0 C =
      ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
        Real.exp (C * (k : ℝ))) * alohaTiltedPartition b p κ 0 C -
        (b * p + ∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
          (Real.exp (C * (k : ℝ)) - 1)) *
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (poissonMeasure (Real.toNNReal (b * p))).real {k} *
            Real.exp (C * (k : ℝ)))) / (alohaTiltedPartition b p κ 0 C) ^ 2 := by
  simp [alohaTiltedDerivBC_def, Real.coe_toNNReal _ (mul_nonneg hb hp)]

/-- Strict positivity `0 < ∂_C^2 φ(B, C)` for `0 < b`, `0 < p`, `1 ≤ κ`, and all `(B, C)`. -/
theorem alohaTiltedDerivCC_pos {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    (B C : ℝ) : 0 < alohaTiltedDerivCC b p κ B C := by
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  let w : ℕ → ℝ := fun k ↦ (poissonMeasure r).real {k} * Real.exp ((B + C) * (k : ℝ))
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    mul_pos (poissonMeasure_real_singleton_pos k hr) (Real.exp_pos _)
  have hZ_ge : ∑ k ∈ Finset.Iic κ, w k ≤ alohaTiltedPartition b p κ B C := by
    rw [alohaTiltedPartition_def]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦
      mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
  have hsym : 2 * ((∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * w k) * (∑ k ∈ Finset.Iic κ, w k) -
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * w k) ^ 2) =
      ∑ k ∈ Finset.Iic κ, ∑ j ∈ Finset.Iic κ, ((k : ℝ) - (j : ℝ)) ^ 2 * w k * w j := by
    have hinner : ∀ k ∈ Finset.Iic κ,
        (∑ j ∈ Finset.Iic κ, ((k : ℝ) - (j : ℝ)) ^ 2 * w k * w j) =
          ((k : ℝ) ^ 2 * w k) * (∑ j ∈ Finset.Iic κ, w j) -
            2 * ((k : ℝ) * w k) * (∑ j ∈ Finset.Iic κ, (j : ℝ) * w j) +
            w k * (∑ j ∈ Finset.Iic κ, (j : ℝ) ^ 2 * w j) := fun k _ ↦ by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_mid : ∑ k ∈ Finset.Iic κ,
        (2 * ((k : ℝ) * w k) * ∑ j ∈ Finset.Iic κ, (j : ℝ) * w j) =
        2 * (∑ k ∈ Finset.Iic κ, (k : ℝ) * w k) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_mid,
      ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hpair_pos : 0 < ∑ k ∈ Finset.Iic κ, ∑ j ∈ Finset.Iic κ,
      ((k : ℝ) - (j : ℝ)) ^ 2 * w k * w j :=
    Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hw_pos k).le) (hw_pos j).le)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le κ), Finset.sum_pos' (fun j _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hw_pos 0).le) (hw_pos j).le)
        ⟨1, Finset.mem_Iic.mpr hκ, by
          have h01 : (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
          rw [h01, one_mul]; exact mul_pos (hw_pos 0) (hw_pos 1)⟩⟩
  have hcs_pos : 0 < (∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * w k) * (∑ k ∈ Finset.Iic κ, w k) -
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * w k) ^ 2 := by linarith
  have hsum2_nonneg : 0 ≤ ∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * w k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hw_pos k).le
  rw [alohaTiltedDerivCC_def]
  have hnum_pos : 0 < (∑ k ∈ Finset.Iic κ, (k : ℝ) ^ 2 * w k) * alohaTiltedPartition b p κ B C -
      (∑ k ∈ Finset.Iic κ, (k : ℝ) * w k) ^ 2 := by nlinarith
  exact div_pos (by simpa only [w, mul_assoc] using hnum_pos)
    (sq_pos_of_pos (alohaTiltedPartition_pos b p κ B C))

/-- Integrability of the 2D tilt function `k ↦ B * k + C * k * 1_{k ≤ κ}` under `μ`. -/
theorem integrable_tilt_of_natCast {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (κ : ℕ) (B C : ℝ) :
    Integrable (fun k : ℕ ↦ B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) μ :=
  (hnat.const_mul B).add ((integrable_ite_le μ κ).const_mul C) |>.congr
    (Eventually.of_forall fun k ↦ by simp only [Pi.add_apply]; split_ifs <;> ring)

/-- Expectation of the 2D tilt function `B * k + C * k * 1_{k ≤ κ}` under `μ`. -/
theorem integral_tilt_eq {μ : ProbabilityMeasure ℕ}
    (hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ)) (κ : ℕ) (B C : ℝ) :
    ∫ k : ℕ, (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) ∂(μ : Measure ℕ) =
      B * (∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ)) +
        C * ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k} := by
  have hfn : (fun k : ℕ ↦ B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) =
      fun k : ℕ ↦ B * (k : ℝ) + C * (if k ≤ κ then (k : ℝ) else 0) := by
    ext k; split_ifs <;> ring
  rw [hfn, integral_add (hnat.const_mul B) ((integrable_ite_le (μ : Measure ℕ) κ).const_mul C),
    integral_const_mul, integral_const_mul, sum_Iic_mul_eq_integral]

/-- Exact Kullback–Leibler divergence of `alohaTiltedProb b p κ B C` against `Poi(b p)`. -/
theorem klDiv_alohaTiltedProb (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    klDiv (alohaTiltedProb b p κ B C : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) =
      ENNReal.ofReal (B * alohaTiltedDerivB b p κ B C + C * alohaTiltedDerivC b p κ B C -
        alohaTiltedLogPartition b p κ B C) := by
  have hnat := integrable_natCast_alohaTiltedProb b p κ B C
  have hkl := klDiv_tilted_eq_ofReal (μ := poissonMeasure (Real.toNNReal (b * p)))
    (integrable_exp_alohaTilt b p κ B C)
    (by simpa only [alohaTiltedProb_def] using integrable_tilt_of_natCast hnat κ B C)
  rwa [← alohaTiltedProb_def, integral_tilt_eq hnat, ← alohaTiltedDerivB_eq_integral,
    ← alohaTiltedDerivC_eq_sum, ← alohaTiltedPartition_eq_integral,
    ← alohaTiltedLogPartition_def] at hkl

/-- Variational rate identity `I_{L,IB}(∂_B φ(B, C), ∂_C φ(B, C)) = B ∂_B φ + C ∂_C φ - φ`. -/
theorem alohaJointRateLIB_alohaTiltedDeriv (b p : ℝ) (κ : ℕ) (B C : ℝ) :
    alohaJointRateLIB b p κ (alohaTiltedDerivB b p κ B C) (alohaTiltedDerivC b p κ B C) =
      ENNReal.ofReal (B * alohaTiltedDerivB b p κ B C + C * alohaTiltedDerivC b p κ B C -
        alohaTiltedLogPartition b p κ B C) := by
  let r := Real.toNNReal (b * p)
  let μstar := alohaTiltedProb b p κ B C
  have hstar_nat := integrable_natCast_alohaTiltedProb b p κ B C
  have hstar_a : ∫ k : ℕ, (k : ℝ) ∂(μstar : Measure ℕ) = alohaTiltedDerivB b p κ B C :=
    (alohaTiltedDerivB_eq_integral b p κ B C).symm
  have hstar_s : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μstar : Measure ℕ).real {k}) =
      alohaTiltedDerivC b p κ B C := (alohaTiltedDerivC_eq_sum b p κ B C).symm
  rw [← klDiv_alohaTiltedProb b p κ B C, alohaJointRateLIB_eq_iInf]
  refine le_antisymm ((iInf_le _ μstar).trans (iInf_le _ ⟨hstar_nat, hstar_a, hstar_s⟩)) ?_
  refine le_iInf fun μ ↦ le_iInf fun ⟨hμ_nat, hμ_a, hμ_s⟩ ↦ ?_
  have heq : ∫ k : ℕ, (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) ∂(μ : Measure ℕ) =
      ∫ k : ℕ, (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) ∂(μstar : Measure ℕ) := by
    rw [integral_tilt_eq hμ_nat, integral_tilt_eq hstar_nat, hμ_a, hμ_s, hstar_a, hstar_s]
  have hpyth := klDiv_eq_klDiv_tilted_add_klDiv (μ := poissonMeasure r) (ν := (μ : Measure ℕ))
    (integrable_exp_alohaTilt b p κ B C)
    (by simpa only [alohaTiltedProb_def] using integrable_tilt_of_natCast hstar_nat κ B C)
    (integrable_tilt_of_natCast hμ_nat κ B C)
    (by simpa only [μstar, alohaTiltedProb_def] using heq)
  rw [← alohaTiltedProb_def] at hpyth
  exact le_add_self.trans_eq hpyth.symm

/-- Uniqueness of `alohaTiltedProb b p κ B C` as the KL minimizer for moments
`(∂_B φ(B, C), ∂_C φ(B, C))`. -/
theorem eq_alohaTiltedProb_of_klDiv_le (b p : ℝ) (κ : ℕ) (B C : ℝ) {μ : ProbabilityMeasure ℕ}
    (hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ))
    (ha : ∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ) = alohaTiltedDerivB b p κ B C)
    (hs : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) =
      alohaTiltedDerivC b p κ B C)
    (hkl : klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) ≤
      alohaJointRateLIB b p κ (alohaTiltedDerivB b p κ B C) (alohaTiltedDerivC b p κ B C)) :
    μ = alohaTiltedProb b p κ B C := by
  let r := Real.toNNReal (b * p)
  have hstar_nat := integrable_natCast_alohaTiltedProb b p κ B C
  have hle : ∫ k : ℕ, (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0)
      ∂((poissonMeasure r).tilted (fun k : ℕ ↦ B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0)) ≤
      ∫ k : ℕ, (B * (k : ℝ) + if k ≤ κ then C * (k : ℝ) else 0) ∂(μ : Measure ℕ) := by
    rw [← alohaTiltedProb_def, integral_tilt_eq hstar_nat, integral_tilt_eq hnat, ha, hs,
      ← alohaTiltedDerivB_eq_integral, ← alohaTiltedDerivC_eq_sum]
  rw [alohaJointRateLIB_alohaTiltedDeriv, ← klDiv_alohaTiltedProb] at hkl
  exact ProbabilityMeasure.toMeasure_injective <|
    eq_tilted_of_klDiv_le (μ := poissonMeasure r) (ν := (μ : Measure ℕ))
      (integrable_exp_alohaTilt b p κ B C)
      (by simpa only [alohaTiltedProb_def] using integrable_tilt_of_natCast hstar_nat κ B C)
      (integrable_tilt_of_natCast hnat κ B C) hle hkl

/-- Injectivity of `(B, C) ↦ (∂_B φ(B, C), ∂_C φ(B, C))` on `ℝ × ℝ` for `0 < b, 0 < p, 1 ≤ κ`. -/
theorem alohaTiltedDeriv_inj {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ} (hκ : 1 ≤ κ)
    {B₁ C₁ B₂ C₂ : ℝ}
    (hB : alohaTiltedDerivB b p κ B₁ C₁ = alohaTiltedDerivB b p κ B₂ C₂)
    (hC : alohaTiltedDerivC b p κ B₁ C₁ = alohaTiltedDerivC b p κ B₂ C₂) :
    B₁ = B₂ ∧ C₁ = C₂ := by
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  have hμ_eq : alohaTiltedProb b p κ B₂ C₂ = alohaTiltedProb b p κ B₁ C₁ := by
    refine eq_alohaTiltedProb_of_klDiv_le b p κ B₁ C₁
      (integrable_natCast_alohaTiltedProb b p κ B₂ C₂)
      (by rw [← alohaTiltedDerivB_eq_integral, hB]) (by rw [← alohaTiltedDerivC_eq_sum, hC]) ?_
    rw [klDiv_alohaTiltedProb, ← alohaJointRateLIB_alohaTiltedDeriv, ← hB, ← hC]
  have hlog : ∀ k : ℕ, (B₂ - B₁) * (k : ℝ) + (C₂ - C₁) * (if k ≤ κ then (k : ℝ) else 0) -
      (alohaTiltedLogPartition b p κ B₂ C₂ - alohaTiltedLogPartition b p κ B₁ C₁) = 0 := by
    intro k
    have hmass := congrArg (fun ν : ProbabilityMeasure ℕ ↦ (ν : Measure ℕ).real {k}) hμ_eq
    have hqk : 0 < (poissonMeasure r).real {k} := poissonMeasure_real_singleton_pos k hr
    by_cases hk : k ≤ κ
    · rw [alohaTiltedProb_real_singleton_of_le b p hk B₂ C₂,
        alohaTiltedProb_real_singleton_of_le b p hk B₁ C₁] at hmass
      rw [mul_div_assoc, mul_div_assoc] at hmass
      have hexp := mul_left_cancel₀ hqk.ne' hmass
      have hdiv := congrArg Real.log hexp
      rw [Real.log_div (Real.exp_pos _).ne' (alohaTiltedPartition_pos _ _ _ _ _).ne',
        Real.log_div (Real.exp_pos _).ne' (alohaTiltedPartition_pos _ _ _ _ _).ne',
        Real.log_exp, Real.log_exp] at hdiv
      rw [ite_eq_left hk]; simp only [alohaTiltedLogPartition_def]; linarith
    · have hk' : κ < k := not_le.mp hk
      rw [alohaTiltedProb_real_singleton_of_gt b p hk' B₂ C₂,
        alohaTiltedProb_real_singleton_of_gt b p hk' B₁ C₁] at hmass
      rw [mul_div_assoc, mul_div_assoc] at hmass
      have hexp := mul_left_cancel₀ hqk.ne' hmass
      have hdiv := congrArg Real.log hexp
      rw [Real.log_div (Real.exp_pos _).ne' (alohaTiltedPartition_pos _ _ _ _ _).ne',
        Real.log_div (Real.exp_pos _).ne' (alohaTiltedPartition_pos _ _ _ _ _).ne',
        Real.log_exp, Real.log_exp] at hdiv
      rw [ite_eq_right hk]; simp only [alohaTiltedLogPartition_def]; linarith
  have hcomb := eq_zero_of_linearComb_alohaTiltingBasis hκ
    (A := -(alohaTiltedLogPartition b p κ B₂ C₂ - alohaTiltedLogPartition b p κ B₁ C₁))
    (B := B₂ - B₁) (C := C₂ - C₁) fun k ↦ by linarith [hlog k]
  exact ⟨sub_eq_zero.mp hcomb.2.1 |>.symm, sub_eq_zero.mp hcomb.2.2 |>.symm⟩

/-- Limit of a finite sum of real-valued functions along a filter. -/
theorem tendsto_finset_sum' {α : Type*} {l : Filter α} {ι : Type*} (S : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_unique_D_of_hs {r : ℝ≥0} (hr : 0 < r) {κ : ℕ} (hκ : 1 ≤ κ)
    {s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) :
    let h : ℝ → ℝ := fun D ↦ ∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) * (poissonMeasure r).real {k} *
      Real.exp (D * (k : ℝ))
    ∃ D₀ : ℝ, h D₀ = 0 ∧ StrictMonoOn h (Set.Ici D₀) ∧
      (∀ y : ℝ, 0 < y → ∃! D : ℝ, D₀ < D ∧ h D = y) := by
  let q := fun k ↦ (poissonMeasure r).real {k}
  let h : ℝ → ℝ := fun D ↦ ∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ))
  let H : ℝ → ℝ := fun D ↦ Real.exp (-s * D) * h D
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_finset_sum' _ fun _ _ ↦ Continuous.continuousAt (by fun_prop)
  have hH_eq : ∀ D, H D = ∑ k ∈ Finset.Iic κ,
      ((k : ℝ) - s) * q k * Real.exp (((k : ℝ) - s) * D) := fun D ↦ by
    simp only [H, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hH_deriv : ∀ D, HasDerivAt H
      (∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) ^ 2 * q k * Real.exp (((k : ℝ) - s) * D)) D := by
    intro D; rw [funext hH_eq]
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Iic κ) ↦
      ((((hasDerivAt_id' D).const_mul ((k : ℝ) - s)).exp).const_mul (((k : ℝ) - s) * q k)) using 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_one]; ring
  have hH_pos : ∀ D, 0 < ∑ k ∈ Finset.Iic κ,
      ((k : ℝ) - s) ^ 2 * q k * Real.exp (((k : ℝ) - s) * D) := fun D ↦
    Finset.sum_pos' (fun _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg)
      (Real.exp_pos _).le)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le κ), mul_pos (mul_pos (by simpa using sq_pos_of_pos hs₀)
        (poissonMeasure_real_singleton_pos 0 hr)) (Real.exp_pos _)⟩
  have hH_mono : StrictMono H := strictMono_of_deriv_pos fun D ↦ by
    rw [(hH_deriv D).deriv]; exact hH_pos D
  have hIic : Finset.Iic κ = insert κ (Finset.range κ) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
  let C : ℝ := ∑ k ∈ Finset.range κ, |((k : ℝ) - s) * q k|
  have hcoeff : 0 < ((κ : ℝ) - s) * q κ :=
    mul_pos (sub_pos.mpr hsκ) (poissonMeasure_real_singleton_pos κ hr)
  have h_low : ∀ D : ℝ, 0 ≤ D →
      ((κ : ℝ) - s) * q κ * Real.exp (D * (κ : ℝ)) -
        C * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) ≤ h D := by
    intro D hD; dsimp only [h]; rw [hIic, Finset.sum_insert (by simp)]
    have htail : -C * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range κ, ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ)) := by
      dsimp only [C]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) hD)
      calc -(|((k : ℝ) - s) * q k| * Real.exp (D * ((κ - 1 : ℕ) : ℝ)))
          ≤ -(|((k : ℝ) - s) * q k| * Real.exp (D * (k : ℝ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
        _ ≤ ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ)) := by
            rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Real.exp_pos _).le
    linarith
  have h_bot : Tendsto h atBot (𝓝 (-s * q 0)) := by
    have hIic0 : Finset.Iic κ = insert 0 (Finset.Icc 1 κ) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [show h = fun D ↦ (-s * q 0) + ∑ k ∈ Finset.Icc 1 κ,
        ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ)) from funext fun D ↦ by
      dsimp only [h]; rw [hIic0, Finset.sum_insert (by simp)]; simp]
    have h0 : Tendsto (fun D : ℝ ↦ ∑ k ∈ Finset.Icc 1 κ,
        ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ))) atBot (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 κ, (0 : ℝ) by simp]
      refine tendsto_finset_sum' _ fun k hk ↦ ?_
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const
        (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1) tendsto_id)).const_mul (((k : ℝ) - s) * q k)
    simpa using tendsto_const_nhds.add h0
  have h_top : Tendsto h atTop atTop := by
    have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hκ, Nat.cast_one]; ring
    have hlin_top : Tendsto (fun D : ℝ ↦ ((κ : ℝ) - s) * q κ * Real.exp D - C) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (Real.tendsto_exp_atTop.const_mul_atTop hcoeff).atTop_add (tendsto_const_nhds (x := -C))
    refine tendsto_atTop_mono' atTop ?_ hlin_top
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      tendsto_atTop.mp hlin_top 0] with D hD hposD
    have hexp1 : 1 ≤ Real.exp (D * ((κ - 1 : ℕ) : ℝ)) :=
      Real.one_le_exp (mul_nonneg hD (Nat.cast_nonneg (κ - 1)))
    have hmul_le : ((κ : ℝ) - s) * q κ * Real.exp D - C ≤
        Real.exp (D * ((κ - 1 : ℕ) : ℝ)) * (((κ : ℝ) - s) * q κ * Real.exp D - C) := by
      nlinarith
    have heq : Real.exp (D * ((κ - 1 : ℕ) : ℝ)) * (((κ : ℝ) - s) * q κ * Real.exp D - C) =
        ((κ : ℝ) - s) * q κ * Real.exp (D * (κ : ℝ)) - C * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) := by
      rw [mul_sub, mul_left_comm, ← Real.exp_add, ← mul_add_one, ← hκ_eq]; ring
    exact hmul_le.trans (heq ▸ h_low D hD)
  obtain ⟨D_lo, hD_lo⟩ := ((tendsto_order.mp h_bot).2 0
    (by nlinarith [poissonMeasure_real_singleton_pos 0 hr])).exists
  obtain ⟨D_hi, hD_hi⟩ := ((tendsto_atTop.mp h_top) 1).exists
  have hle_D : D_lo ≤ D_hi := by
    by_contra hgt
    have := hH_mono (not_le.mp hgt)
    have h1 : H D_lo < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hD_lo
    have h2 : 0 < H D_hi := mul_pos (Real.exp_pos _) (by linarith)
    linarith
  obtain ⟨D₀, _, hD₀⟩ := intermediate_value_Icc hle_D hcont.continuousOn ⟨hD_lo.le, by linarith⟩
  have hh_eq : ∀ D, h D = Real.exp (s * D) * H D := fun D ↦ by
    simp only [H]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hh_mono : StrictMonoOn h (Set.Ici D₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici D₀) hcont.continuousOn fun D hD ↦ ?_
    rw [interior_Ici] at hD
    have hd0 : HasDerivAt ((fun x ↦ Real.exp (s * x)) * H)
        (Real.exp (s * D) * s * H D +
          Real.exp (s * D) * ∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) ^ 2 * q k *
            Real.exp (((k : ℝ) - s) * D)) D := by
      convert (((hasDerivAt_id' D).const_mul s).exp).mul (hH_deriv D) using 1
      ring
    have hd : HasDerivAt h (Real.exp (s * D) * ((∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) ^ 2 * q k *
        Real.exp (((k : ℝ) - s) * D)) + s * H D)) D := by
      convert hd0 using 1
      · funext x; exact hh_eq x
      · ring
    rw [hd.deriv]
    exact mul_pos (Real.exp_pos _)
      (add_pos (hH_pos D) (mul_pos hs₀ ((by simp [H, hD₀] : H D₀ = 0) ▸ hH_mono hD)))
  have h0 : h D₀ = 0 := hD₀
  refine ⟨D₀, hD₀, hh_mono, fun y hy ↦ ?_⟩
  obtain ⟨D_up, hD_up⟩ := (tendsto_atTop.mp h_top (y + 1)).exists
  have hD₀_lt : D₀ < D_up := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · linarith
    · have hH_neg : H D_up < 0 := (by simp [H, hD₀] : H D₀ = 0) ▸ hH_mono hlt
      have : h D_up < 0 := hh_eq D_up ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) hH_neg
      linarith
  have hy_mem : y ∈ h '' Set.Icc D₀ D_up :=
    intermediate_value_Icc hD₀_lt.le hcont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨D, hD_mem, hD_eq⟩ := hy_mem
  have hD₀_lt_D : D₀ < D := lt_of_le_of_ne hD_mem.1 (by rintro rfl; linarith)
  exact ⟨D, ⟨hD₀_lt_D, hD_eq⟩, fun D' ⟨hD₀', hD'⟩ ↦
    hh_mono.injOn hD₀'.le hD₀_lt_D.le (hD'.trans hD_eq.symm)⟩

/-- Bijectivity of `(B, C) ↦ (∂_B φ(B, C), ∂_C φ(B, C))` onto `{(a, s) : 0 < s < κ ∧ s < a}`
for `0 < b`, `0 < p`, and `1 ≤ κ`. -/
theorem existsUnique_alohaTiltedDeriv_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ : ℕ}
    (hκ : 1 ≤ κ) {a s : ℝ} (hs₀ : 0 < s) (hsκ : s < (κ : ℝ)) (hsa : s < a) :
    ∃! BC : ℝ × ℝ, alohaTiltedDerivB b p κ BC.1 BC.2 = a ∧
      alohaTiltedDerivC b p κ BC.1 BC.2 = s := by
  let r := Real.toNNReal (b * p)
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hb hp)
  let q := fun k ↦ (poissonMeasure r).real {k}
  obtain ⟨D₀, _, hh_mono, huniq⟩ := exists_unique_D_of_hs hr hκ hs₀ hsκ
  let h : ℝ → ℝ := fun D ↦ ∑ k ∈ Finset.Iic κ, ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ))
  let T₀ : ℝ → ℝ := fun B ↦ Real.exp ((r : ℝ) * (Real.exp B - 1)) -
    ∑ k ∈ Finset.Iic κ, q k * Real.exp (B * (k : ℝ))
  let T₁ : ℝ → ℝ := fun B ↦ (r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1)) -
    ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (B * (k : ℝ))
  have hT₀_tail : ∀ B, T₀ B = ∑' k : {k : ℕ // κ < k}, q k.1 * Real.exp (B * (k.1 : ℝ)) :=
    fun B ↦ (tsum_Ioi_poisson_exp r κ B).symm
  have hT₁_tail : ∀ B, T₁ B =
      ∑' k : {k : ℕ // κ < k}, (k.1 : ℝ) * q k.1 * Real.exp (B * (k.1 : ℝ)) :=
    fun B ↦ (tsum_Ioi_poisson_natCast_exp r κ B).symm
  have hT₀_pos : ∀ B, 0 < T₀ B := fun B ↦ (hT₀_tail B).symm ▸
    lt_of_lt_of_le (mul_pos (poissonMeasure_real_singleton_pos (κ + 1) hr) (Real.exp_pos _))
      (Summable.le_tsum ((summable_exp_mul_poisson r B).comp_injective Subtype.coe_injective)
        ⟨κ + 1, Nat.lt_succ_self κ⟩ fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
  let D_of : ℝ → ℝ := fun B ↦ Classical.choose (huniq (s * T₀ B) (mul_pos hs₀ (hT₀_pos B)))
  have hD_spec : ∀ B, D₀ < D_of B ∧ h (D_of B) = s * T₀ B := fun B ↦
    (Classical.choose_spec (huniq (s * T₀ B) (mul_pos hs₀ (hT₀_pos B)))).1
  have hT₀_cont : Continuous T₀ := Continuous.sub (by fun_prop)
    (continuous_iff_continuousAt.mpr fun _ ↦
      tendsto_finset_sum' _ fun _ _ ↦ Continuous.continuousAt (by fun_prop))
  have hh_mono' : StrictMonoOn h (Set.Ici D₀) := hh_mono
  have hD_cont : Continuous D_of := by
    rw [continuous_iff_continuousAt]; intro B₀; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨hD₀_lt, hD_eq⟩ := hD_spec B₀
    set δ' : ℝ := min (ε / 2) ((D_of B₀ - D₀) / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hD₀_lt))
    have hD_lo_mem : D_of B₀ - δ' ∈ Set.Ici D₀ :=
      show D₀ ≤ D_of B₀ - δ' by linarith [min_le_right (ε / 2) ((D_of B₀ - D₀) / 2)]
    have hD_hi_mem : D_of B₀ + δ' ∈ Set.Ici D₀ := show D₀ ≤ D_of B₀ + δ' by linarith
    have h1_lt : h (D_of B₀ - δ') < s * T₀ B₀ :=
      hD_eq ▸ hh_mono' hD_lo_mem hD₀_lt.le (by linarith)
    have h2_lt : s * T₀ B₀ < h (D_of B₀ + δ') :=
      hD_eq ▸ hh_mono' hD₀_lt.le hD_hi_mem (by linarith)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_const.mul hT₀_cont).continuousAt.eventually (Ioi_mem_nhds h1_lt)).and
        ((continuous_const.mul hT₀_cont).continuousAt.eventually (Iio_mem_nhds h2_lt)))
    refine ⟨δ, hδ_pos, fun {B} hB ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hball hB
    change h (D_of B₀ - δ') < s * T₀ B at h1
    change s * T₀ B < h (D_of B₀ + δ') at h2
    rw [← (hD_spec B).2] at h1 h2
    have hmem : D_of B ∈ Set.Ici D₀ := (hD_spec B).1.le
    have h_gt : D_of B₀ - δ' < D_of B := by
      by_contra hle; exact (not_le.mpr h1) (hh_mono'.monotoneOn hmem hD_lo_mem (not_lt.mp hle))
    have h_lt : D_of B < D_of B₀ + δ' := by
      by_contra hle; exact (not_le.mpr h2) (hh_mono'.monotoneOn hD_hi_mem hmem (not_lt.mp hle))
    rw [Real.dist_eq, abs_lt]
    have hδ'ε : δ' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    constructor <;> linarith
  let a_of : ℝ → ℝ := fun B ↦ alohaTiltedDerivB b p κ B (D_of B - B)
  have ha_cont : Continuous a_of := by
    rw [show a_of = fun B ↦ ((r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k *
          (Real.exp (D_of B * (k : ℝ)) - Real.exp (B * (k : ℝ)))) /
        (Real.exp ((r : ℝ) * (Real.exp B - 1)) +
          ∑ k ∈ Finset.Iic κ, q k * (Real.exp (D_of B * (k : ℝ)) - Real.exp (B * (k : ℝ))))
      from funext fun B ↦ by
        dsimp only [a_of, r, q]; rw [alohaTiltedDerivB_def, alohaTiltedPartition_eq_exp_add_sum,
          add_sub_cancel], continuous_iff_continuousAt]
    intro B
    refine ContinuousAt.div (ContinuousAt.add (by fun_prop) (tendsto_finset_sum' _ fun _ _ ↦
      Continuous.continuousAt (Continuous.mul continuous_const
        ((Real.continuous_exp.comp (hD_cont.mul continuous_const)).sub (by fun_prop)))))
      (ContinuousAt.add (by fun_prop) (tendsto_finset_sum' _ fun _ _ ↦
        Continuous.continuousAt (Continuous.mul continuous_const
          ((Real.continuous_exp.comp (hD_cont.mul continuous_const)).sub (by fun_prop))))) ?_
    have hZ_eq : Real.exp ((r : ℝ) * (Real.exp B - 1)) + ∑ k ∈ Finset.Iic κ, q k *
        (Real.exp (D_of B * (k : ℝ)) - Real.exp (B * (k : ℝ))) =
        alohaTiltedPartition b p κ B (D_of B - B) := by
      dsimp only [r, q]; rw [alohaTiltedPartition_eq_exp_add_sum, add_sub_cancel]
    exact hZ_eq ▸ (alohaTiltedPartition_pos b p κ B (D_of B - B)).ne'
  have hZ_split : ∀ B, alohaTiltedPartition b p κ B (D_of B - B) =
      (∑ k ∈ Finset.Iic κ, q k * Real.exp (D_of B * (k : ℝ))) + T₀ B := fun B ↦ by
    rw [alohaTiltedPartition_eq_exp_add_sum, add_sub_cancel]; dsimp only [T₀, r, q]
    rw [sum_Iic_mul_sub_exp]; ring
  have hc_eq : ∀ B, alohaTiltedDerivC b p κ B (D_of B - B) = s := fun B ↦ by
    rw [alohaTiltedDerivC_def, add_sub_cancel]
    have hh_eq : ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp (D_of B * (k : ℝ)) =
        s * ((∑ k ∈ Finset.Iic κ, q k * Real.exp (D_of B * (k : ℝ))) + T₀ B) := by
      have hD := (hD_spec B).2; dsimp only [h] at hD
      have hsub : ∀ k ∈ Finset.Iic κ, ((k : ℝ) - s) * q k * Real.exp (D_of B * (k : ℝ)) =
          (k : ℝ) * q k * Real.exp (D_of B * (k : ℝ)) - s * (q k * Real.exp (D_of B * (k : ℝ))) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hD; linarith
    dsimp only [q] at hh_eq ⊢
    rw [hh_eq, ← hZ_split B, mul_div_cancel_right₀ _ (alohaTiltedPartition_pos _ _ _ _ _).ne']
  have ha_of_eq : ∀ B, a_of B = s + T₁ B / alohaTiltedPartition b p κ B (D_of B - B) := fun B ↦ by
    dsimp only [a_of]; rw [alohaTiltedDerivB_def]
    have hnum : (r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k *
          (Real.exp ((B + (D_of B - B)) * (k : ℝ)) - Real.exp (B * (k : ℝ))) =
        (∑ k ∈ Finset.Iic κ, (k : ℝ) * q k * Real.exp ((B + (D_of B - B)) * (k : ℝ))) + T₁ B := by
      dsimp only [T₁]; rw [sum_Iic_mul_sub_exp]; ring
    change ((r : ℝ) * Real.exp B * Real.exp ((r : ℝ) * (Real.exp B - 1)) +
        ∑ k ∈ Finset.Iic κ, (k : ℝ) * q k *
          (Real.exp ((B + (D_of B - B)) * (k : ℝ)) - Real.exp (B * (k : ℝ)))) /
      alohaTiltedPartition b p κ B (D_of B - B) = _
    rw [hnum, add_div]
    have hc := hc_eq B; rw [alohaTiltedDerivC_def] at hc
    change _ / alohaTiltedPartition b p κ B (D_of B - B) = _ at hc
    rw [hc]
  have hT₁_pos : ∀ B, 0 < T₁ B := fun B ↦ (hT₁_tail B).symm ▸
    lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (poissonMeasure_real_singleton_pos (κ + 1) hr))
      (Real.exp_pos _))
      (Summable.le_tsum ((hasSum_natCast_mul_exp_mul_poisson r B).summable.comp_injective
        Subtype.coe_injective) ⟨κ + 1, Nat.lt_succ_self κ⟩ fun _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (Real.exp_pos _).le)
  have ha_bot : Tendsto a_of atBot (𝓝 s) := by
    have hT₁_bot : Tendsto T₁ atBot (𝓝 0) := by
      have h1 : Tendsto (fun B : ℝ ↦ (r : ℝ) * Real.exp B *
          Real.exp ((r : ℝ) * (Real.exp B - 1))) atBot (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.const_mul (r : ℝ)).mul
          ((Real.continuous_exp.tendsto _).comp
            ((Real.tendsto_exp_atBot.sub_const 1).const_mul (r : ℝ)))
      have h2 : Tendsto (fun B : ℝ ↦ ∑ k ∈ Finset.Iic κ,
          (k : ℝ) * q k * Real.exp (B * (k : ℝ))) atBot (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ ∈ Finset.Iic κ, (0 : ℝ) by simp]
        refine tendsto_finset_sum' _ fun k _ ↦ ?_
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) tendsto_id)).const_mul ((k : ℝ) * q k)
      simpa [T₁] using h1.sub h2
    have hZ_low : ∀ B, q 0 ≤ alohaTiltedPartition b p κ B (D_of B - B) := fun B ↦ by
      rw [alohaTiltedPartition_def]
      have h0 := Finset.single_le_sum (f := fun k ↦ q k * Real.exp ((B + (D_of B - B)) * (k : ℝ)))
        (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
      exact h0.trans (le_add_of_nonneg_right (tsum_nonneg fun _ ↦
        mul_nonneg measureReal_nonneg (Real.exp_pos _).le))
    have hfrac := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hT₁_bot.div_const (q 0))
      (fun B ↦ div_nonneg (hT₁_pos B).le (alohaTiltedPartition_pos _ _ _ _ _).le)
      (fun B ↦ div_le_div_of_nonneg_left (hT₁_pos B).le
        (poissonMeasure_real_singleton_pos 0 hr) (hZ_low B))
    simpa [a_of, ha_of_eq] using tendsto_const_nhds.add hfrac
  obtain ⟨B_lo, hB_lo⟩ := ((tendsto_order.mp ha_bot).2 a hsa).exists
  have hB_hi_ex : ∃ B_hi : ℝ, a < a_of B_hi := by
    let c₀ : ℝ := ((κ : ℝ) - s) * q κ
    have hc₀ : 0 < c₀ := mul_pos (sub_pos.mpr hsκ) (poissonMeasure_real_singleton_pos κ hr)
    let C_neg : ℝ := ∑ k ∈ Finset.range κ, |((k : ℝ) - s) * q k|
    obtain ⟨D₁, hD₁⟩ := (tendsto_atTop.mp ((Real.tendsto_exp_atTop.const_mul_atTop hc₀).atTop_add
      (tendsto_const_nhds (x := -2 * C_neg))) 0).exists
    let D₁' : ℝ := max D₁ 0
    have hD₁_le : ∀ D ≥ D₁',
        ∑ k ∈ Finset.Iic κ, q k * Real.exp (D * (k : ℝ)) ≤ (2 / c₀) * h D := by
      intro D hD
      have hD0 : 0 ≤ D := (le_max_right D₁ 0).trans hD
      have hexp_ge : 2 * C_neg ≤ c₀ * Real.exp D := by
        have := le_trans (by linarith : 0 ≤ c₀ * Real.exp D₁ - 2 * C_neg)
          (sub_le_sub_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ((le_max_left D₁ 0).trans hD)) hc₀.le) _)
        linarith
      have hP₀ : ∑ k ∈ Finset.Iic κ, q k * Real.exp (D * (k : ℝ)) ≤ Real.exp (D * (κ : ℝ)) := by
        calc ∑ k ∈ Finset.Iic κ, q k * Real.exp (D * (k : ℝ))
            ≤ ∑ k ∈ Finset.Iic κ, q k * Real.exp (D * (κ : ℝ)) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)) hD0))
                measureReal_nonneg
          _ = (∑ k ∈ Finset.Iic κ, q k) * Real.exp (D * (κ : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * Real.exp (D * (κ : ℝ)) := mul_le_mul_of_nonneg_right
              ((sum_measureReal_singleton (Finset.Iic κ) (μ := poissonMeasure r)).symm ▸
                (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (Real.exp_pos _).le
          _ = Real.exp (D * (κ : ℝ)) := one_mul _
      have hh_ge : (c₀ / 2) * Real.exp (D * (κ : ℝ)) ≤ h D := by
        have hIic : Finset.Iic κ = insert κ (Finset.range κ) := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
        dsimp only [h]; rw [hIic, Finset.sum_insert (by simp)]
        have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hκ, Nat.cast_one]; ring
        have hC_le : C_neg * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) ≤
            (c₀ / 2) * Real.exp (D * (κ : ℝ)) := by
          calc C_neg * Real.exp (D * ((κ - 1 : ℕ) : ℝ))
              ≤ ((c₀ / 2) * Real.exp D) * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = (c₀ / 2) * Real.exp (D * (κ : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add, hκ_eq, mul_add, mul_one, add_comm]
        have htail : -C_neg * Real.exp (D * ((κ - 1 : ℕ) : ℝ)) ≤
            ∑ k ∈ Finset.range κ, ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ)) := by
          dsimp only [C_neg]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) hD0)
          calc -(|((k : ℝ) - s) * q k| * Real.exp (D * ((κ - 1 : ℕ) : ℝ)))
              ≤ -(|((k : ℝ) - s) * q k| * Real.exp (D * (k : ℝ))) :=
                neg_le_neg (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
            _ ≤ ((k : ℝ) - s) * q k * Real.exp (D * (k : ℝ)) := by
                rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Real.exp_pos _).le
        linarith
      calc ∑ k ∈ Finset.Iic κ, q k * Real.exp (D * (k : ℝ))
          ≤ Real.exp (D * (κ : ℝ)) := hP₀
        _ = (2 / c₀) * ((c₀ / 2) * Real.exp (D * (κ : ℝ))) := by field_simp [hc₀.ne']
        _ ≤ (2 / c₀) * h D := mul_le_mul_of_nonneg_left hh_ge (by positivity)
    let C₁ : ℝ := (2 / c₀) * s + 1
    have hC₁ : 0 < C₁ := by positivity
    let M : ℕ := max (κ + 1) (Nat.ceil (C₁ * (max a 0 + 1) + 1))
    let U : ℝ := (∑ k ∈ Finset.Iic κ, |((k : ℝ) - s) * q k|) * Real.exp (D₁' * (κ : ℝ))
    have hT₀_mono : Monotone T₀ := by
      intro B' B'' hBB
      rw [hT₀_tail B', hT₀_tail B'']
      exact ((summable_exp_mul_poisson r B').comp_injective Subtype.coe_injective).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hBB (Nat.cast_nonneg _))) measureReal_nonneg)
        ((summable_exp_mul_poisson r B'').comp_injective Subtype.coe_injective)
    have hT₀_top : Tendsto (fun B ↦ s * T₀ B) atTop atTop := by
      have hlow : ∀ B : ℝ, (s * q (κ + 1)) * Real.exp (B * ((κ + 1 : ℕ) : ℝ)) ≤ s * T₀ B :=
        fun B ↦ (hT₀_tail B).symm ▸ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (Summable.le_tsum
            ((summable_exp_mul_poisson r B).comp_injective Subtype.coe_injective)
            ⟨κ + 1, Nat.lt_succ_self κ⟩ fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
            hs₀.le
      have hsq : 0 < s * q (κ + 1) := mul_pos hs₀ (poissonMeasure_real_singleton_pos (κ + 1) hr)
      exact tendsto_atTop_mono hlow ((Real.tendsto_exp_atTop.comp
        (tendsto_id.atTop_mul_const (Nat.cast_pos.mpr (Nat.succ_pos κ)))).const_mul_atTop hsq)
    obtain ⟨B₁, hB₁⟩ := (tendsto_atTop.mp hT₀_top (U + 1)).exists
    let C_M : ℝ := ∑ k ∈ Finset.Ico (κ + 1) M, (M : ℝ) * q k
    have hqM : 0 < q M := poissonMeasure_real_singleton_pos M hr
    obtain ⟨B₂, hB₂⟩ := (tendsto_atTop.mp (Real.tendsto_exp_atTop.const_mul_atTop hqM)
      (2 * C_M)).exists
    let B := max (max B₁ B₂) 0
    have hD_ge : D₁' ≤ D_of B := by
      by_contra hlt
      have h_le_U : h (D_of B) ≤ U := by
        dsimp only [h, U]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hexp : Real.exp (D_of B * (k : ℝ)) ≤ Real.exp (D₁' * (κ : ℝ)) := Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (not_le.mp hlt).le (Nat.cast_nonneg k)).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)) (le_max_right _ _)))
        exact (le_abs_self _).trans (by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
      have hsT₀ : U + 1 ≤ s * T₀ B := hB₁.trans
        (mul_le_mul_of_nonneg_left (hT₀_mono ((le_max_left _ _).trans (le_max_left _ _))) hs₀.le)
      linarith [(hD_spec B).2]
    have hZ_B : alohaTiltedPartition b p κ B (D_of B - B) ≤ C₁ * T₀ B := by
      have h1 := hD₁_le (D_of B) hD_ge; rw [(hD_spec B).2] at h1
      rw [hZ_split B]; dsimp only [C₁]; linarith
    have hT₀_M : q M * Real.exp (B * (M : ℝ)) ≤ T₀ B := (hT₀_tail B).symm ▸
      Summable.le_tsum ((summable_exp_mul_poisson r B).comp_injective Subtype.coe_injective)
        ⟨M, lt_of_lt_of_le (Nat.lt_succ_self κ) (le_max_left _ _)⟩
        fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    have hcorr_le : ∑ k ∈ Finset.Ico (κ + 1) M, (M : ℝ) * q k * Real.exp (B * (k : ℝ)) ≤
        (1 / 2 : ℝ) * T₀ B := by
      have hqMB : 2 * C_M ≤ q M * Real.exp B := hB₂.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((le_max_right _ _).trans (le_max_left _ _))) hqM.le)
      have hexp_M : Real.exp B * Real.exp (B * ((M - 1 : ℕ) : ℝ)) = Real.exp (B * (M : ℝ)) := by
        rw [← Real.exp_add, show (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring, mul_add, mul_one, add_comm]
      calc ∑ k ∈ Finset.Ico (κ + 1) M, (M : ℝ) * q k * Real.exp (B * (k : ℝ))
          ≤ ∑ k ∈ Finset.Ico (κ + 1) M, (M : ℝ) * q k * Real.exp (B * ((M - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
                (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hk).2)) (le_max_right _ _)))
              (mul_nonneg (Nat.cast_nonneg M) measureReal_nonneg)
        _ = C_M * Real.exp (B * ((M - 1 : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((1 / 2 : ℝ) * (q M * Real.exp B)) * Real.exp (B * ((M - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * (q M * Real.exp (B * (M : ℝ))) := by
            rw [← hexp_M]; ring
        _ ≤ (1 / 2 : ℝ) * T₀ B := mul_le_mul_of_nonneg_left hT₀_M (by norm_num)
    have hT₁_ge : ((M : ℝ) - 1 / 2) * T₀ B ≤ T₁ B := by
      have hsum_Ico : (∑' k : ℕ, if κ < k ∧ k < M then
          (M : ℝ) * q k * Real.exp (B * (k : ℝ)) else 0) =
          ∑ k ∈ Finset.Ico (κ + 1) M, (M : ℝ) * q k * Real.exp (B * (k : ℝ)) := by
        rw [tsum_eq_sum (s := Finset.Ico (κ + 1) M) fun k hk ↦ by
          simp only [Finset.mem_Ico, not_and_or, not_le, Nat.lt_succ_iff] at hk
          split_ifs with hcond <;> [omega; rfl]]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_Ico.mp hk
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨Nat.succ_le_iff.mp this.1, this.2⟩ hnot]
      have hsumm1 : Summable fun k : ℕ ↦
          if κ < k then (k : ℝ) * q k * Real.exp (B * (k : ℝ)) else 0 :=
        ((hasSum_natCast_mul_exp_mul_poisson r B).summable.indicator {k | κ < k}).congr
          fun k ↦ by dsimp only [q]; simp [Set.indicator_apply]
      have hsumm2 : Summable fun k : ℕ ↦
          if κ < k ∧ k < M then (M : ℝ) * q k * Real.exp (B * (k : ℝ)) else 0 :=
        summable_of_ne_finset_zero (s := Finset.Ico (κ + 1) M) fun k hk ↦ by
          simp only [Finset.mem_Ico, not_and_or, not_le, Nat.lt_succ_iff] at hk
          split_ifs with hcond <;> [omega; rfl]
      have hsumm_lhs : Summable fun k : ℕ ↦
          if κ < k then (M : ℝ) * (q k * Real.exp (B * (k : ℝ))) else 0 :=
        (((summable_exp_mul_poisson r B).mul_left (M : ℝ)).indicator {k | κ < k}).congr
          fun k ↦ by dsimp only [q]; simp [Set.indicator_apply]
      have htsum_le := hsumm_lhs.tsum_le_tsum (fun k ↦ by
        split_ifs with hk1 hk2 hk3
        · have : 0 ≤ (k : ℝ) * q k * Real.exp (B * (k : ℝ)) := by positivity
          linarith
        · have : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
          have : 0 ≤ q k * Real.exp (B * (k : ℝ)) := by positivity
          nlinarith
        · omega
        · simp) (hsumm1.add hsumm2)
      have hsub_T₀ : (∑' k : ℕ, if κ < k then (M : ℝ) * (q k * Real.exp (B * (k : ℝ))) else 0) =
          (M : ℝ) * T₀ B := by
        have hind : (fun k : ℕ ↦ if κ < k then (M : ℝ) * (q k * Real.exp (B * (k : ℝ))) else 0) =
            ({k : ℕ | κ < k}).indicator (fun k ↦ (M : ℝ) * (q k * Real.exp (B * (k : ℝ)))) :=
          funext fun k ↦ by simp [Set.indicator_apply]
        rw [hind, ← tsum_subtype, tsum_mul_left, hT₀_tail B]; rfl
      have hsub_T₁ : (∑' k : ℕ, if κ < k then (k : ℝ) * q k * Real.exp (B * (k : ℝ)) else 0) =
          T₁ B := by
        have hind : (fun k : ℕ ↦ if κ < k then (k : ℝ) * q k * Real.exp (B * (k : ℝ)) else 0) =
            ({k : ℕ | κ < k}).indicator (fun k ↦ (k : ℝ) * q k * Real.exp (B * (k : ℝ))) :=
          funext fun k ↦ by simp [Set.indicator_apply]
        rw [hind, ← tsum_subtype, hT₁_tail B]; rfl
      rw [hsub_T₀, hsumm1.tsum_add hsumm2, hsub_T₁, hsum_Ico] at htsum_le
      linarith
    have hM_real : C₁ * (max a 0 + 1) + 1 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have ha_lt_M : a < ((M : ℝ) - 1 / 2) / C₁ := by
      rw [lt_div_iff₀ hC₁]; nlinarith [le_max_left a 0]
    have ha_B_ge : ((M : ℝ) - 1 / 2) / C₁ ≤ T₁ B / alohaTiltedPartition b p κ B (D_of B - B) := by
      rw [div_le_div_iff₀ hC₁ (alohaTiltedPartition_pos _ _ _ _ _)]
      nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (show 1 ≤ M by omega)]
    exact ⟨B, by linarith [ha_of_eq B]⟩
  obtain ⟨B_hi, hB_hi⟩ := hB_hi_ex
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, a_of B = a := by
    rcases le_total B_lo B_hi with hB_le | hB_le
    · exact (intermediate_value_Icc hB_le ha_cont.continuousOn ⟨hB_lo.le, hB_hi.le⟩).imp
        fun _ h ↦ h.2
    · exact (intermediate_value_Icc' hB_le ha_cont.continuousOn ⟨hB_lo.le, hB_hi.le⟩).imp
        fun _ h ↦ h.2
  refine ⟨(B, D_of B - B), ⟨hB_eq, hc_eq B⟩, fun ⟨B', C'⟩ ⟨hB', hC'⟩ ↦ ?_⟩
  exact Prod.ext (alohaTiltedDeriv_inj hb hp hκ (hB'.trans hB_eq.symm)
    (hC'.trans (hc_eq B).symm)).1 (alohaTiltedDeriv_inj hb hp hκ (hB'.trans hB_eq.symm)
    (hC'.trans (hc_eq B).symm)).2

end Papers.arxiv_2301_08180
