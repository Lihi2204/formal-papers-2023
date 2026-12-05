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

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2301_08180.LocalLDP
import Papers.arxiv_2301_08180.PoissonCoupling
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Local-Rule `(L, MC)` Large Deviation Principle, Single-Channel Reduction, and Slot Conditioning

Multi-channel large deviation principle under the local transmission rule `(L)` (`Theorem 1.7`
for `D = L`, `\eqref{ILMC}`), contraction-principle corollaries
for `S_N / N` and `A_N / N` (`Remark 1.9`), variational single-channel
reduction relating `I_{L,MC}` and `I_{G,MC}` (`Remark 1.10`, `\eqref{IGMC}`), and the finite-`N`
conditional Poisson slot distribution identity (`§2.4`, `\eqref{identidistSN}`), from Wolfgang
König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and
analysis of bad events* (`arXiv:2301.08180v1`, `main.tex`).
All results are proved under standard Lean axioms.

## Main declarations

- **Protocol `(L, MC)` LDP (`Theorem 1.7 (L)` & `§2.4`)**: `isGoodRateFunction_alohaRateLMC`,
  `hasLDP_alohaLocalMC_add_one`, `hasLDP_alohaLocalMC`.
- **Contraction corollaries (`Remark 1.9 (L)`)**: `contractedRate_alohaRateLMC_delivered`,
  `hasLDP_alohaLocalMC_delivered`, `contractedRate_alohaRateLMC_attempts`,
  `hasLDP_alohaLocalMC_attempts`.
- **Single-channel variational reduction (`Remark 1.10`)**: `alohaRateLMC_eq_mul_singleChannel`,
  `alohaRateGMC_eq_alohaRateLMC_add_excess`.
- **Finite-`N` conditional Poisson identity (`§2.4`, `\eqref{identidistSN}`)**:
  `alohaLocalMCSlotKernel_cond_poisson_eq`, `alohaLocalMC_cond_slotDelivered_eq_poisson`.

## Source correspondence

- `main.tex`, `§1.4.1` (`Theorem 1.7`, `\eqref{ILMC}`, `\eqref{Rdef}`, `\eqref{IGMC}`,
  lines 403–419) & `§2.4` (`\label{sec-ProofLDPmicroslot-LMC}`, lines 679–698): LDP for
  `(A_N, S_N) / N` under `ℙ^{(N)}_{L,MC}` and conditional Poisson slot identity
  `\eqref{identidistSN}` (lines 684–695).
- `main.tex`, `Remark 1.9` (`\label{rem-ContrPrinc}`, lines
  432–435): contraction principle for `S_N / N` and `A_N / N` under `(L, MC)`.
- `main.tex`, `Remark 1.10` (`\label{rem-diffratefctMC}`, lines
  438–441): equality of `I_{G,MC} - I_{L,MC}` and the global-vs-local attempt excess rate.

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Exponential moments of `alohaMCRefMeasure` and integrability under finite KL -/

section RefMeasureMoments

private lemma integrable_exp_mul_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

private lemma map_fst_alohaMCRefMeasure (b p : ℝ) (κ : ℕ) :
    (alohaMCRefMeasure b p κ).map (fun ij : AlohaMCSupport κ ↦ ij.1.1) =
      poissonMeasure (∑ _ : Fin κ, Real.toNNReal (b * p / (κ : ℝ))) := by
  have hfn : ((fun ij : AlohaMCSupport κ ↦ ij.1.1) ∘ alohaMCChannelSummary) =
      fun z : Fin κ → ℕ ↦ ∑ c, z c :=
    funext fun z ↦ alohaMCChannelSummary_coe_fst z
  rw [alohaMCRefMeasure_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hfn]
  exact TauCeti.Probability.map_sum_pi_poissonMeasure
    (fun _ : Fin κ ↦ Real.toNNReal (b * p / (κ : ℝ)))

private lemma integrable_exp_mul_alohaMCRefMeasure (b p : ℝ) (κ : ℕ) (t : ℝ) :
    Integrable (fun ij : AlohaMCSupport κ ↦ Real.exp (t * (ij.1.1 : ℝ)))
      (alohaMCRefMeasure b p κ) := by
  have hint := integrable_exp_mul_poissonMeasure
    (∑ _ : Fin κ, Real.toNNReal (b * p / (κ : ℝ))) t
  rw [← map_fst_alohaMCRefMeasure b p κ] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp hint

private lemma integrable_of_min_nat_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    {C : ℝ} (hC : ∀ m : ℕ, ∫ e, min (u e) (m : ℝ) ∂μ ≤ C) :
    Integrable u μ := by
  have hC0 : 0 ≤ C := (integral_nonneg fun e ↦ le_min (hu0 e) (by positivity)).trans (hC 0)
  have hsup_pt : ∀ e : E, ENNReal.ofReal (u e) = ⨆ m : ℕ, ENNReal.ofReal (min (u e) (m : ℝ)) := by
    intro e
    refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    refine le_iSup_of_le ⌈u e⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil (u e))]
  have hmono : Monotone fun (m : ℕ) (e : E) ↦ ENNReal.ofReal (min (u e) (m : ℝ)) :=
    fun _ _ hmn e ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hlint : ∫⁻ e, ENNReal.ofReal (u e) ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [hsup_pt]
    rw [lintegral_iSup (f := fun m e ↦ ENNReal.ofReal (min (u e) (m : ℝ)))
      (fun m ↦ ENNReal.measurable_ofReal.comp (hu_meas.min measurable_const)) hmono]
    refine iSup_le fun m ↦ ?_
    have hint_m : Integrable (fun e ↦ min (u e) (m : ℝ)) μ :=
      Integrable.of_bound (hu_meas.min measurable_const).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun e ↦ by
          rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
      (Eventually.of_forall fun e ↦ le_min (hu0 e) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hC m)
  refine ⟨hu_meas.aestronglyMeasurable, ?_⟩
  have hnorm : (fun e ↦ (‖u e‖ₑ : ℝ≥0∞)) = fun e ↦ ENNReal.ofReal (u e) := by
    funext e; rw [Real.eNorm_eq_ofReal (hu0 e)]
  rw [HasFiniteIntegral, hnorm]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

private lemma integrable_of_klDiv_le {E : Type*} [MeasurableSpace E]
    (μ π : ProbabilityMeasure E) {u : E → ℝ} (hu_meas : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
    (hexp : Integrable (fun e ↦ Real.exp (u e)) (π : Measure E))
    {A : ℝ} (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure E) (π : Measure E) ≤ ENNReal.ofReal A) :
    Integrable u (μ : Measure E) := by
  let Z : ℝ := ∫ e, Real.exp (u e) ∂(π : Measure E)
  refine integrable_of_min_nat_le (μ : Measure E) hu_meas hu0 (C := A + Real.log Z) fun m ↦ ?_
  let f : E → ℝ := fun e ↦ min (u e) (m : ℝ)
  have hf_meas : Measurable f := hu_meas.min measurable_const
  have hf_int : Integrable f (μ : Measure E) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (m : ℝ)
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (le_min (hu0 e) (by positivity))]
        exact min_le_right _ _)
  have hef_int : Integrable (fun e ↦ Real.exp (f e)) (π : Measure E) :=
    Integrable.of_bound (Real.measurable_exp.comp hf_meas).aestronglyMeasurable (Real.exp (m : ℝ))
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (min_le_right _ _))
  have hZ_dom : ∫ e, Real.exp (f e) ∂(π : Measure E) ≤ Z :=
    integral_mono hef_int hexp fun e ↦ Real.exp_le_exp.mpr (min_le_left _ _)
  have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int).trans hkl
  have hreal : ∫ e, f e ∂(μ : Measure E) - Real.log (∫ e, Real.exp (f e) ∂(π : Measure E)) ≤ A :=
    (ENNReal.ofReal_le_ofReal_iff hA0).mp hdv
  linarith [Real.log_le_log (integral_exp_pos hef_int) hZ_dom]

end RefMeasureMoments

/-! ### 2. Large deviation principle for `(L, MC)` (`Theorem 1.7 (L)` and `Remark 1.9 (L)`) -/

section LocalMCLDP

private lemma continuous_alohaMC_snd (κ : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (AlohaMCSupport κ) ↦
      ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _)) :=
  continuous_integral_discrete_bounded (fun ij : AlohaMCSupport κ ↦ (ij.1.2 : ℝ))
    (Nat.cast_nonneg κ) fun ij ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp ij.2).2

private lemma alohaRateLMC_eq_exact (b p : ℝ) (κ : ℕ) :
    alohaRateLMC b p κ = fun x : ℝ × ℝ ↦
      ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
          ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = x.1 ∧
          ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = x.2),
        klDiv (ν : Measure _)
          ((alohaMCRefMeasure b p κ).toProbabilityMeasure : Measure (AlohaMCSupport κ)) := by
  funext x
  simp_rw [alohaRateLMC_def, hasAlohaMCMoments_iff, Measure.coe_toProbabilityMeasure]

/-- `alohaRateLMC b p κ` is a good rate function on `ℝ × ℝ`. -/
theorem isGoodRateFunction_alohaRateLMC (b p : ℝ) (κ : ℕ) :
    IsGoodRateFunction (alohaRateLMC b p κ) := by
  have _ : PolishSpace (AlohaMCSupport κ) := (isClosed_discrete _).polishSpace
  let π : ProbabilityMeasure (AlohaMCSupport κ) := (alohaMCRefMeasure b p κ).toProbabilityMeasure
  let u : AlohaMCSupport κ → ℝ := fun ij ↦ (ij.1.1 : ℝ)
  let w : AlohaMCSupport κ → ℝ := fun ij ↦ (ij.1.2 : ℝ)
  let P : ∀ n, Measure (Fin (n + 1) → AlohaMCSupport κ) :=
    fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure _)
  let Y : ∀ n, (Fin (n + 1) → AlohaMCSupport κ) → ℝ × ℝ := fun n z ↦
    ((∑ j : Fin (n + 1), u (z j)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (z j))
  have hY_meas : ∀ n, Measurable (Y n) := fun _ ↦ measurable_of_countable _
  have heq : AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) P Y Y :=
    AreExponentiallyEquivalent.refl (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)) P Y
  have hres := (hasLDP_of_coupledTrunc π (measurable_of_countable u) (fun _ ↦ Nat.cast_nonneg _)
    w (measurable_of_countable w) (continuous_alohaMC_snd κ)
    (fun t _ ↦ by
      rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_alohaMCRefMeasure b p κ t)
    P Y Y hY_meas hY_meas heq (fun _ ↦ id) (fun n ↦ MeasurePreserving.id _)
    (fun _ _ ↦ rfl)).2
  dsimp only [u, w, π] at hres
  rwa [← alohaRateLMC_eq_exact] at hres

/-- Large deviation principle (`Theorem 1.7` for rule `(L)`): `(A_N, S_N) / N` satisfies `HasLDP`
along `atTop` at speed `(n + 1)⁻¹` with good rate function `alohaRateLMC b p κ`. -/
theorem hasLDP_alohaLocalMC_add_one {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ alohaLocalMCLaw b p κ (n + 1)) (alohaRateLMC b p κ) := by
  have _ : PolishSpace (AlohaMCSupport κ) := (isClosed_discrete _).polishSpace
  let π : ProbabilityMeasure (AlohaMCSupport κ) := (alohaMCRefMeasure b p κ).toProbabilityMeasure
  let u : AlohaMCSupport κ → ℝ := fun ij ↦ (ij.1.1 : ℝ)
  let w : AlohaMCSupport κ → ℝ := fun ij ↦ (ij.1.2 : ℝ)
  let P : ∀ n, Measure (Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) :=
    alohaLocalMCCoupling b p κ
  let ξ : ∀ n, (Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) →
      Fin (n + 1) → AlohaMCSupport κ := fun _ z j ↦ (z j).2
  have hξ : ∀ n, MeasurePreserving (ξ n) (P n)
      (Measure.pi fun _ : Fin (n + 1) ↦ (π : Measure _)) := by
    intro n
    have hmp_snd : ∀ μ : ProbabilityMeasure (AlohaMCSupport κ),
        ((dobrushinProbabilityCoupling μ (alohaMCRefMeasure b p κ).toProbabilityMeasure).1 :
          Measure (AlohaMCSupport κ × AlohaMCSupport κ)).map Prod.snd =
          ((alohaMCRefMeasure b p κ).toProbabilityMeasure : Measure _) :=
      fun μ ↦ by
        simpa [Measure.coe_toProbabilityMeasure] using
          (dobrushinProbabilityCoupling μ
            (alohaMCRefMeasure b p κ).toProbabilityMeasure).2.measurePreserving_snd.map_eq
    refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j), ?_⟩
    change (alohaLocalMCCoupling b p κ n).map
      (fun (z : Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) (j : Fin (n + 1)) ↦
        (z j).2) = _
    rw [alohaLocalMCCoupling_def, Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable]
    simp only [hmp_snd, π]
  have hY_eq : ∀ n z, alohaLocalMCCoupledRight κ n z =
      ((∑ j : Fin (n + 1), u (ξ n z j)) / (n + 1 : ℝ),
        ((n + 1 : ℝ))⁻¹ • ∑ j : Fin (n + 1), w (ξ n z j)) := by
    intro n z
    ext <;> simp [alohaLocalMCCoupledRight_def, u, w, ξ, smul_eq_mul, div_eq_inv_mul]
  have hres := (hasLDP_of_coupledTrunc π (measurable_of_countable u) (fun _ ↦ Nat.cast_nonneg _)
    w (measurable_of_countable w) (continuous_alohaMC_snd κ)
    (fun t _ ↦ by
      rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_alohaMCRefMeasure b p κ t)
    P (alohaLocalMCCoupledLeft κ) (alohaLocalMCCoupledRight κ)
    (measurable_alohaLocalMCCoupledLeft κ) (measurable_alohaLocalMCCoupledRight κ)
    (areExponentiallyEquivalent_alohaLocalMC_refMeasure hb hp hκ) ξ hξ hY_eq).1
  have hleft_law : (fun n ↦ (P n).map (alohaLocalMCCoupledLeft κ n)) =
      fun n ↦ alohaLocalMCLaw b p κ (n + 1) :=
    funext fun n ↦ map_alohaLocalMCCoupledLeft_eq b p hκ n
  rw [hleft_law, ← alohaRateLMC_eq_exact] at hres
  exact hres

/-- Large deviation principle (`Theorem 1.7` for rule `(L)`): `(A_N, S_N) / N` satisfies `HasLDP`
along `atTop` at speed `N⁻¹` with good rate function `alohaRateLMC b p κ`. -/
theorem hasLDP_alohaLocalMC {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaLocalMCLaw b p κ) (alohaRateLMC b p κ) :=
  hasLDP_nat_of_add_one (hasLDP_alohaLocalMC_add_one hb hp hκ)

/-- Contraction identity (`Remark 1.9` for rule `(L)`) for `S_N / N` under `(L, MC)`. -/
theorem contractedRate_alohaRateLMC_delivered (b p : ℝ) (κ : ℕ) (s : ℝ) :
    contractedRate (fun x : ℝ × ℝ ↦ x.2) (alohaRateLMC b p κ) s =
      ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = s),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν hνs ↦ ?_
    rcases eq_top_or_lt_top (klDiv (ν : Measure _) (alohaMCRefMeasure b p κ)) with htop | hfin
    · simp [htop]
    lift klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) to ℝ≥0 using hfin.ne with A hA
    have hkl : klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) ≤ ENNReal.ofReal (A : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal, ← hA]
    have hu_int : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) :=
      integrable_of_klDiv_le ν (alohaMCRefMeasure b p κ).toProbabilityMeasure
        (measurable_of_countable _) (fun _ ↦ Nat.cast_nonneg _)
        (by simpa [Measure.coe_toProbabilityMeasure] using
          integrable_exp_mul_alohaMCRefMeasure b p κ 1)
        A.coe_nonneg (by simpa [Measure.coe_toProbabilityMeasure] using hkl)
    let x : ℝ × ℝ := (∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _), s)
    have hx_mom : HasAlohaMCMoments ν x := hasAlohaMCMoments_iff.mpr ⟨hu_int, rfl, hνs⟩
    refine (biInf_le (alohaRateLMC b p κ)
      (show x ∈ (fun y : ℝ × ℝ ↦ y.2) ⁻¹' {s} from rfl)).trans ?_
    rw [alohaRateLMC_def]
    exact (iInf₂_le ν hx_mom).trans hA.symm.le
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateLMC_def]
    refine le_iInf₂ fun ν hν ↦ ?_
    rw [hasAlohaMCMoments_iff] at hν
    exact iInf₂_le ν (hν.2.2.trans hx)

/-- Contraction-principle LDP (`Remark 1.9` for rule `(L)`) for `S_N / N` under `(L, MC)`. -/
theorem hasLDP_alohaLocalMC_delivered {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalMCMeasure b p κ N).map fun ω ↦
        (alohaLocalMCDelivered ω : ℝ) / (N : ℝ))
      (fun s ↦ ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = s),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ)) := by
  have hmap : (fun N ↦ (alohaLocalMCMeasure b p κ N).map fun ω ↦
      (alohaLocalMCDelivered ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaLocalMCLaw b p κ N).map (fun x : ℝ × ℝ ↦ x.2) := by
    funext N
    rw [alohaLocalMCLaw_def, Measure.map_map measurable_snd (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalMCScaled_snd]
  have hrate : contractedRate (fun x : ℝ × ℝ ↦ x.2) (alohaRateLMC b p κ) =
      fun s ↦ ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = s),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) :=
    funext (contractedRate_alohaRateLMC_delivered b p κ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaLocalMC hb hp hκ).map (isGoodRateFunction_alohaRateLMC b p κ) continuous_snd

/-- Contraction identity (`Remark 1.9` for rule `(L)`) for `A_N / N` under `(L, MC)`. -/
theorem contractedRate_alohaRateLMC_attempts (b p : ℝ) (κ : ℕ) (a : ℝ) :
    contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateLMC b p κ) a =
      ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
          ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = a),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν ⟨hu_int, hνa⟩ ↦ ?_
    let x : ℝ × ℝ := (a, ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _))
    have hx_mom : HasAlohaMCMoments ν x := hasAlohaMCMoments_iff.mpr ⟨hu_int, hνa, rfl⟩
    refine (biInf_le (alohaRateLMC b p κ)
      (show x ∈ (fun y : ℝ × ℝ ↦ y.1) ⁻¹' {a} from rfl)).trans ?_
    rw [alohaRateLMC_def]
    exact (iInf₂_le ν hx_mom).trans le_rfl
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateLMC_def]
    refine le_iInf₂ fun ν hν ↦ ?_
    rw [hasAlohaMCMoments_iff] at hν
    exact iInf₂_le ν ⟨hν.1, hν.2.1.trans hx⟩

/-- Contraction-principle LDP (`Remark 1.9` for rule `(L)`) for `A_N / N` under `(L, MC)`. -/
theorem hasLDP_alohaLocalMC_attempts {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalMCMeasure b p κ N).map fun ω ↦
        (alohaLocalMCAttempts ω : ℝ) / (N : ℝ))
      (fun a ↦ ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
          ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = a),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ)) := by
  have hmap : (fun N ↦ (alohaLocalMCMeasure b p κ N).map fun ω ↦
      (alohaLocalMCAttempts ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaLocalMCLaw b p κ N).map (fun x : ℝ × ℝ ↦ x.1) := by
    funext N
    rw [alohaLocalMCLaw_def, Measure.map_map measurable_fst (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalMCScaled_fst]
  have hrate : contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateLMC b p κ) =
      fun a ↦ ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ))
        (_ : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
          ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = a),
        klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) :=
    funext (contractedRate_alohaRateLMC_attempts b p κ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaLocalMC hb hp hκ).map (isGoodRateFunction_alohaRateLMC b p κ) continuous_fst

end LocalMCLDP

/-! ### 3. Single-channel variational reduction (`Remark 1.10`) -/

section SingleChannelReduction

private lemma integral_one_eq_measureReal_singleton_one (μ : Measure ℕ) :
    (∫ g : ℕ, (if g = 1 then (1 : ℝ) else 0) ∂μ) = μ.real {1} := by
  have hfn : (fun g : ℕ ↦ if g = 1 then (1 : ℝ) else 0) = ({1} : Set ℕ).indicator 1 := by
    ext g; simp [Set.indicator_apply]
  rw [hfn, integral_indicator_one (measurableSet_singleton 1)]

/-- Variational single-channel reduction (`Remark 1.10`): the `(L, MC)` rate function
`alohaRateLMC b p κ x` equals `κ` times the single-channel variational infimum appearing in
`alohaRateGMC`. -/
theorem alohaRateLMC_eq_mul_singleChannel (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (x : ℝ × ℝ) :
    alohaRateLMC b p κ x =
      (κ : ℝ≥0∞) * ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := by
  let ρ : Measure ℕ := poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))
  let ρπ : Measure (Fin κ → ℕ) := Measure.pi fun _ : Fin κ ↦ ρ
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hκ_ne_zero : (κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ_ne_top : (κ : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top κ
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.inv_mul_le_iff hκ_ne_zero hκ_ne_top]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [ENNReal.inv_mul_le_iff hκ_ne_zero hκ_ne_top]
    let μπ : Measure (Fin κ → ℕ) := Measure.pi fun _ : Fin κ ↦ (μ : Measure ℕ)
    let νm : Measure (AlohaMCSupport κ) := μπ.map alohaMCChannelSummary
    let ν : ProbabilityMeasure (AlohaMCSupport κ) := νm.toProbabilityMeasure
    rw [hasAlohaSingleChannelMoments_iff] at hμ
    have hμ_int : Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) := hμ.1
    have hcoord_int : ∀ c : Fin κ, Integrable (fun z : Fin κ → ℕ ↦ (z c : ℝ)) μπ := fun c ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin κ ↦ (μ : Measure ℕ)) c
      rw [← hmp.map_eq] at hμ_int
      exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        hmp.measurable.aemeasurable).mp hμ_int
    have hsum_int : Integrable (fun z : Fin κ → ℕ ↦ ∑ c : Fin κ, (z c : ℝ)) μπ :=
      integrable_finsetSum Finset.univ fun c _ ↦ hcoord_int c
    have hν_int : Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) := by
      rw [Measure.coe_toProbabilityMeasure]
      refine (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mpr ?_
      simpa only [Function.comp_def, alohaMCChannelSummary_coe_fst, Nat.cast_sum] using hsum_int
    have hν_fst : ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = x.1 := by
      rw [Measure.coe_toProbabilityMeasure,
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      simp only [alohaMCChannelSummary_coe_fst, Nat.cast_sum]
      rw [integral_finsetSum Finset.univ fun c _ ↦ hcoord_int c]
      have hterm : ∀ c : Fin κ, ∫ z : Fin κ → ℕ, (z c : ℝ) ∂μπ = x.1 / (κ : ℝ) := fun c ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin κ ↦ (μ : Measure ℕ)) c
        rw [← integral_map (f := fun g : ℕ ↦ (g : ℝ)) hmp.measurable.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable, hmp.map_eq, hμ.2.1]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hκ_pos.ne'
    have hcoord_ind_int : ∀ c : Fin κ,
        Integrable (fun z : Fin κ → ℕ ↦ if z c = 1 then (1 : ℝ) else 0) μπ := fun c ↦
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hν_snd : ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = x.2 := by
      rw [Measure.coe_toProbabilityMeasure,
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      have hfn : ∀ z : Fin κ → ℕ, ((alohaMCChannelSummary z).1.2 : ℝ) =
          ∑ c : Fin κ, if z c = 1 then (1 : ℝ) else 0 := fun z ↦ by
        simp only [alohaMCChannelSummary_coe_snd, Finset.card_filter,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hfn]
      rw [integral_finsetSum Finset.univ fun c _ ↦ hcoord_ind_int c]
      have hterm : ∀ c : Fin κ,
          (∫ z : Fin κ → ℕ, (if z c = 1 then (1 : ℝ) else 0) ∂μπ) = x.2 / (κ : ℝ) := fun c ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin κ ↦ (μ : Measure ℕ)) c
        rw [← integral_map (f := fun g : ℕ ↦ if g = 1 then (1 : ℝ) else 0)
            hmp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
          hmp.map_eq, integral_one_eq_measureReal_singleton_one, hμ.2.2]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hκ_pos.ne'
    have hν_mom : HasAlohaMCMoments ν x := hasAlohaMCMoments_iff.mpr ⟨hν_int, hν_fst, hν_snd⟩
    have hkl : klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) ≤
        (κ : ℝ≥0∞) * klDiv (μ : Measure ℕ) ρ := by
      rw [Measure.coe_toProbabilityMeasure, alohaMCRefMeasure_def]
      refine (klDiv_map_le μπ ρπ (measurable_of_countable _)).trans_eq ?_
      rw [InformationTheory.klDiv_pi_const, Fintype.card_fin]
    rw [alohaRateLMC_def]
    exact (iInf₂_le ν hν_mom).trans hkl
  · rw [alohaRateLMC_def]
    refine le_iInf₂ fun ν hν ↦ ?_
    rw [hasAlohaMCMoments_iff] at hν
    rcases eq_top_or_lt_top (klDiv (ν : Measure _) (alohaMCRefMeasure b p κ)) with htop | hfin
    · simp [htop]
    have hν_ac : (ν : Measure _) ≪ ρπ.map alohaMCChannelSummary :=
      (klDiv_ne_top_iff.mp (by simpa [alohaMCRefMeasure_def] using hfin.ne)).1
    let Q : Measure (Fin κ → ℕ) := ρπ.fitLaw alohaMCChannelSummary (ν : Measure _)
    have hQ_map : Q.map alohaMCChannelSummary = (ν : Measure _) :=
      Measure.map_fitLaw_of_absolutelyContinuous (measurable_of_countable _) hν_ac
    have hQ_prob : IsProbabilityMeasure Q := ⟨by
      rw [← Set.preimage_univ (f := alohaMCChannelSummary),
        ← Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, hQ_map, measure_univ]⟩
    have hQ_kl : klDiv Q ρπ = klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) := by
      rw [alohaMCRefMeasure_def]
      exact TauCeti.klDiv_fitLaw (measurable_of_countable _) hν_ac
    let w : ℝ≥0 := (κ : ℝ≥0)⁻¹
    have hw_sum : (∑ _ : Fin κ, w) = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, w]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    let μbar : Measure ℕ := ∑ c : Fin κ, w • Q.map (Function.eval c)
    have hμbar_prob : IsProbabilityMeasure μbar := ⟨by
      dsimp only [μbar]
      rw [sum_apply]
      have heval_prob : ∀ c : Fin κ, (w • Q.map (Function.eval c)) Set.univ = (w : ℝ≥0∞) :=
        fun c ↦ by
          rw [← Measure.coe_nnreal_smul, smul_apply,
            Measure.map_apply (measurable_pi_apply c) MeasurableSet.univ,
            Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
      simp_rw [heval_prob]
      exact_mod_cast hw_sum⟩
    let μbarP : ProbabilityMeasure ℕ := μbar.toProbabilityMeasure
    have hsum_int : Integrable (fun z : Fin κ → ℕ ↦ ∑ c : Fin κ, (z c : ℝ)) Q := by
      have h0 := hν.1
      rw [← hQ_map] at h0
      have h1 := (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mp h0
      simpa only [Function.comp_def, alohaMCChannelSummary_coe_fst, Nat.cast_sum] using h1
    have hcoord_int : ∀ c : Fin κ, Integrable (fun z : Fin κ → ℕ ↦ (z c : ℝ)) Q := fun c ↦
      hsum_int.mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Finset.single_le_sum (fun c' _ ↦ Nat.cast_nonneg (z c')) (Finset.mem_univ c))
    have heval_int : ∀ c : Fin κ, Integrable (fun g : ℕ ↦ (g : ℝ)) (Q.map (Function.eval c)) :=
      fun c ↦ (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_pi_apply c).aemeasurable).mpr (hcoord_int c)
    have hμbar_int : Integrable (fun g : ℕ ↦ (g : ℝ)) (μbarP : Measure ℕ) := by
      rw [Measure.coe_toProbabilityMeasure]
      exact integrable_finsetSum_measure.mpr fun c _ ↦ (heval_int c).smul_measure_nnreal
    have hμbar_fst : (∫ g : ℕ, (g : ℝ) ∂(μbarP : Measure ℕ)) = x.1 / (κ : ℝ) := by
      rw [Measure.coe_toProbabilityMeasure]
      dsimp only [μbar]
      rw [integral_finsetSum_measure fun c _ ↦ (heval_int c).smul_measure_nnreal]
      have hterm : ∀ c : Fin κ,
          (∫ g : ℕ, (g : ℝ) ∂(w • Q.map (Function.eval c))) =
            (κ : ℝ)⁻¹ * ∫ z : Fin κ → ℕ, (z c : ℝ) ∂Q := fun c ↦ by
        rw [integral_smul_nnreal_measure,
          integral_map (measurable_pi_apply c).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
        simp [w, NNReal.smul_def]
      simp_rw [hterm, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun c _ ↦ hcoord_int c]
      have hsum_eq : (∫ z : Fin κ → ℕ, (∑ c : Fin κ, (z c : ℝ)) ∂Q) = x.1 := by
        have h2 := hν.2.1
        rw [← hQ_map, integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable] at h2
        simpa only [Function.comp_def, alohaMCChannelSummary_coe_fst, Nat.cast_sum] using h2
      rw [hsum_eq, div_eq_inv_mul]
    have hcoord_ind_int : ∀ c : Fin κ,
        Integrable (fun z : Fin κ → ℕ ↦ if z c = 1 then (1 : ℝ) else 0) Q := fun c ↦
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hμbar_snd : (μbarP : Measure ℕ).real {1} = x.2 / (κ : ℝ) := by
      rw [Measure.coe_toProbabilityMeasure, ← integral_one_eq_measureReal_singleton_one]
      dsimp only [μbar]
      rw [integral_finsetSum_measure fun c _ ↦
          ((Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
            (Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num))
            : Integrable (fun g : ℕ ↦ if g = 1 then (1 : ℝ) else 0)
              (Q.map (Function.eval c))).smul_measure_nnreal]
      have hterm : ∀ c : Fin κ,
          (∫ g : ℕ, (if g = 1 then (1 : ℝ) else 0) ∂(w • Q.map (Function.eval c))) =
            (κ : ℝ)⁻¹ * ∫ z : Fin κ → ℕ, (if z c = 1 then (1 : ℝ) else 0) ∂Q := fun c ↦ by
        rw [integral_smul_nnreal_measure,
          integral_map (measurable_pi_apply c).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
        simp [w, NNReal.smul_def]
      simp_rw [hterm, ← Finset.mul_sum,
        ← integral_finsetSum Finset.univ fun c _ ↦ hcoord_ind_int c]
      have hsum_eq : (∫ z : Fin κ → ℕ, (∑ c : Fin κ, if z c = 1 then (1 : ℝ) else 0) ∂Q) =
          x.2 := by
        have h2 := hν.2.2
        rw [← hQ_map, integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable] at h2
        simpa only [Function.comp_def, alohaMCChannelSummary_coe_snd, Finset.card_filter,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h2
      rw [hsum_eq, div_eq_inv_mul]
    have hμbar_mom : HasAlohaSingleChannelMoments κ μbarP x :=
      hasAlohaSingleChannelMoments_iff.mpr ⟨hμbar_int, hμbar_fst, hμbar_snd⟩
    have hρ_sum : (∑ _ : Fin κ, w • ρ) = ρ := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    have hconv : klDiv (μbarP : Measure ℕ) ρ ≤
        ∑ c : Fin κ, (w : ℝ≥0∞) * klDiv (Q.map (Function.eval c)) ρ := by
      rw [Measure.coe_toProbabilityMeasure]
      dsimp only [μbar]
      conv_lhs => rw [← hρ_sum]
      exact InformationTheory.klDiv_finset_sum_le hw_sum
    have hκ_conv : (κ : ℝ≥0∞) * klDiv (μbarP : Measure ℕ) ρ ≤
        ∑ c : Fin κ, klDiv (Q.map (Function.eval c)) ρ := by
      refine (mul_le_mul_right hconv _).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hmul : (κ : ℝ≥0∞) * (w : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_one]
      rw [← mul_assoc, hmul, one_mul]
    exact (mul_le_mul_right (iInf₂_le μbarP hμbar_mom) _).trans
      (hκ_conv.trans ((InformationTheory.sum_klDiv_eval_le_klDiv_pi Q fun _ ↦ ρ).trans_eq hQ_kl))

/-- Difference identity (`Remark 1.10`):
`I_{G,MC}(a, s) = I_{L,MC}(a, s) + alohaGlobalExcess b p a` for `1 ≤ κ`. -/
theorem alohaRateGMC_eq_alohaRateLMC_add_excess (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (x : ℝ × ℝ) :
    alohaRateGMC b p κ x = alohaRateLMC b p κ x + alohaGlobalExcess b p x.1 := by
  rw [alohaRateGMC_def, alohaRateLMC_eq_mul_singleChannel b p hκ]

end SingleChannelReduction

/-! ### 4. Finite-`N` conditional Poisson identity (`§2.4`, `\eqref{identidistSN}`) -/

section SlotKernelIdentity

/-- Joint slot-count Poisson factorization identity (`§2.4`, `\eqref{identidistSN}`): for any
`0 < α` and `1 ≤ κ`,
`ℙ^{(N)}_{L,MC}(A^{(j)}_N = a, S^{(j)}_N = s) = (Bin_{⌊b N⌋₊, min(max(p/N, 0), 1)}(a) /
Poi_{α κ}(a)) · Poi_α^{⊗ κ}(∑_c Z_c = a, #{c : Z_c = 1} = s)`. -/
theorem alohaLocalMCSlotKernel_cond_poisson_eq (b p : ℝ) {α : ℝ} (hα : 0 < α) {κ : ℕ}
    (hκ : 1 ≤ κ) (N : ℕ) (j : Fin N) (a s : ℕ) :
    (alohaLocalMCMeasure b p κ N).real
        {ω | alohaLocalMCSlotAttempts ω j = a ∧ alohaLocalMCSlotDelivered ω j = s} =
      ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {a} /
        (poissonMeasure (Real.toNNReal (α * (κ : ℝ)))).real {a}) *
        (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)).real
          {z : Fin κ → ℕ | ∑ c : Fin κ, z c = a ∧
            (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card = s} := by
  let S_big : Set (Fin (max κ 1) → ℕ) :=
    {z | ∑ c : Fin (max κ 1), z c = a ∧ (Finset.univ.filter fun c ↦ z c = 1).card = s}
  let S_sum : Set (Fin (max κ 1) → ℕ) := {z | ∑ c : Fin (max κ 1), z c = a}
  have hev : {ω : AlohaLocalMCConfig b κ N |
      alohaLocalMCSlotAttempts ω j = a ∧ alohaLocalMCSlotDelivered ω j = s} =
      (fun ω c ↦ alohaLocalMCChannelLoad ω j c) ⁻¹' S_big := by
    ext ω
    simp [S_big, alohaLocalMCSlotAttempts_eq_sum_channelLoad,
      alohaLocalMCSlotDelivered_eq_card_unique_channel]
  have hlaw := hasLaw_alohaLocalMCChannelLoad b p κ N j
  have hmap_real : (alohaLocalMCMeasure b p κ N).real
      ((fun ω c ↦ alohaLocalMCChannelLoad ω j c) ⁻¹' S_big) =
      ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).bind fun k ↦
        multinomialMeasure k (alohaUniformSimplex κ)).real S_big := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_of_countable _) (.of_discrete), hlaw.map_eq]
  rw [hev, hmap_real]
  have hbind : ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).bind fun k ↦
      multinomialMeasure k (alohaUniformSimplex κ)) S_big =
      multinomialMeasure a (alohaUniformSimplex κ) S_big *
        (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)) {a} := by
    rw [Measure.bind_apply (.of_discrete) (measurable_of_countable _).aemeasurable,
      lintegral_countable']
    refine (tsum_eq_single a fun k hk ↦ ?_).trans rfl
    have hmult0 : multinomialMeasure k (alohaUniformSimplex κ) S_big = 0 := by
      have hdisj : Disjoint S_big {z : Fin (max κ 1) → ℕ | ∑ c, z c = k} :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ hk (hz2.symm.trans hz1.1)
      have hle1 : multinomialMeasure k (alohaUniformSimplex κ) S_big +
          multinomialMeasure k (alohaUniformSimplex κ) {z | ∑ c, z c = k} ≤ 1 := by
        have _ := isProbabilityMeasure_multinomialMeasure k (alohaUniformSimplex κ)
        rw [← measure_union hdisj .of_discrete]
        exact prob_le_one
      rw [multinomialMeasure_sum_eq] at hle1
      exact nonpos_iff_eq_zero.mp
        ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by simpa using hle1))
    rw [hmult0, zero_mul]
  have hbind_real :
      ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).bind fun k ↦
        multinomialMeasure k (alohaUniformSimplex κ)).real S_big =
      (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {a} *
        (multinomialMeasure a (alohaUniformSimplex κ)).real S_big := by
    rw [measureReal_def, hbind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      mul_comm]
  rw [hbind_real]
  let r : ℝ≥0 := Real.toNNReal (α * (κ : ℝ))
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hα (Nat.cast_pos.mpr hκ))
  let P_poi : Measure (Fin (max κ 1) → ℕ) :=
    Measure.pi fun c' : Fin (max κ 1) ↦ poissonMeasure (r * (alohaUniformSimplex κ).weights c')
  have hweights : ∀ c' : Fin (max κ 1),
      r * (alohaUniformSimplex κ).weights c' = Real.toNNReal α := fun c' ↦ by
    ext
    rw [NNReal.coe_mul, alohaUniformSimplex_weights_apply, NNReal.coe_inv, NNReal.coe_natCast,
      Nat.max_eq_left hκ, Real.coe_toNNReal _ (mul_pos hα (Nat.cast_pos.mpr hκ)).le,
      Real.coe_toNNReal _ hα.le, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hcond := TauCeti.Probability.cond_pi_poissonMeasure_mul_weights_of_pos hr
    (alohaUniformSimplex κ) a
  have hcond_real : (multinomialMeasure a (alohaUniformSimplex κ)).real S_big =
      (P_poi.real S_sum)⁻¹ * P_poi.real S_big := by
    rw [← hcond, measureReal_def, ProbabilityTheory.cond_apply (.of_discrete),
      show S_sum ∩ S_big = S_big from Set.inter_eq_right.mpr fun _ hz ↦ hz.1,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  have hP_sum : P_poi S_sum = poissonMeasure r {a} := by
    have hsum_law := TauCeti.Probability.map_sum_pi_poissonMeasure
      (fun c' : Fin (max κ 1) ↦ r * (alohaUniformSimplex κ).weights c')
    have hrate : (∑ c' : Fin (max κ 1), r * (alohaUniformSimplex κ).weights c') = r := by
      simp_rw [hweights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.max_eq_left hκ]
      ext; rw [NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ (mul_pos hα (Nat.cast_pos.mpr hκ)).le,
        mul_comm]
    rw [hrate] at hsum_law
    rw [← hsum_law, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
    rfl
  have hP_sum_real : P_poi.real S_sum = (poissonMeasure r).real {a} := by
    rw [measureReal_def, hP_sum, ← measureReal_def]
  let e : Fin κ ≃ Fin (max κ 1) := (Fin.castOrderIso (Nat.max_eq_left hκ)).symm.toEquiv
  have hP_eq : P_poi = (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)).map
      (fun z c' ↦ z (e.symm c')) := by
    have hP0 : P_poi = Measure.pi fun _ : Fin (max κ 1) ↦ poissonMeasure (Real.toNNReal α) := by
      dsimp only [P_poi]; simp_rw [hweights]
    rw [hP0]
    have hind : iIndepFun (fun c' (z : Fin κ → ℕ) ↦ z (e.symm c'))
        (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)) :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp e.symm.injective
    have hmp : ∀ c' : Fin (max κ 1),
        MeasurePreserving (fun z : Fin κ → ℕ ↦ z (e.symm c'))
          (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α))
          (poissonMeasure (Real.toNNReal α)) := fun c' ↦
      measurePreserving_eval (fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)) (e.symm c')
    exact (hind.hasLaw_pi fun c' ↦ (hmp c').hasLaw).map_eq.symm
  have hP_big_real : P_poi.real S_big =
      (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)).real
        {z : Fin κ → ℕ | ∑ c : Fin κ, z c = a ∧
          (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card = s} := by
    rw [hP_eq, measureReal_def,
      Measure.map_apply (measurable_of_countable _) (.of_discrete), ← measureReal_def]
    congr 1; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_big]
    have hs1 : (∑ c' : Fin (max κ 1), z (e.symm c')) = ∑ c : Fin κ, z c := by
      rw [← Equiv.sum_comp e.symm]
    have hs2 : (Finset.univ.filter fun c' : Fin (max κ 1) ↦ z (e.symm c') = 1).card =
        (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp e.symm]
    rw [hs1, hs2]
  rw [hcond_real, hP_sum_real, hP_big_real, div_eq_mul_inv, mul_assoc]

/-- Conditional probability form of `\eqref{identidistSN}` (`§2.4`): whenever slot `j` has
positive probability of `a` total attempts, `ℙ^{(N)}_{L,MC}(S^{(j)}_N = s ∣ A^{(j)}_N = a)`
equals `Poi_α^{⊗ κ}(∑_c Z_c = a, #{c : Z_c = 1} = s) / Poi_{α κ}(a)`. -/
theorem alohaLocalMC_cond_slotDelivered_eq_poisson (b p : ℝ) {α : ℝ} (hα : 0 < α) {κ : ℕ}
    (hκ : 1 ≤ κ) (N : ℕ) (j : Fin N) (a s : ℕ)
    (ha : (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)) {a} ≠ 0) :
    (ProbabilityTheory.cond (alohaLocalMCMeasure b p κ N)
        {ω | alohaLocalMCSlotAttempts ω j = a}).real
        {ω | alohaLocalMCSlotDelivered ω j = s} =
      (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal α)).real
          {z : Fin κ → ℕ | ∑ c : Fin κ, z c = a ∧
            (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card = s} /
        (poissonMeasure (Real.toNNReal (α * (κ : ℝ)))).real {a} := by
  have hlawA : HasLaw (fun ω : AlohaLocalMCConfig b κ N ↦ alohaLocalMCSlotAttempts ω j)
      (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
      (alohaLocalMCMeasure b p κ N) := by
    have hmap : (fun ω : AlohaLocalMCConfig b κ N ↦ alohaLocalMCSlotAttempts ω j) =
        (fun z : Fin (max κ 1) → ℕ ↦ ∑ c, z c) ∘
          fun ω c ↦ alohaLocalMCChannelLoad ω j c := by
      funext ω; simp [alohaLocalMCSlotAttempts_eq_sum_channelLoad]
    have hL := (HasLaw.mk (measurable_of_countable
        (fun z : Fin (max κ 1) → ℕ ↦ ∑ c, z c)).aemeasurable rfl).comp
      (hasLaw_alohaLocalMCChannelLoad b p κ N j)
    rw [Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable] at hL
    have hbind_dirac : ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).bind fun k ↦
        (multinomialMeasure k (alohaUniformSimplex κ)).map fun z ↦ ∑ c, z c) =
        binomial (alohaParticipants b N) (alohaLocalSlotProb p N) := by
      have hdirac : ∀ k, (multinomialMeasure k (alohaUniformSimplex κ)).map
          (fun z : Fin (max κ 1) → ℕ ↦ ∑ c, z c) = Measure.dirac k := by
        intro k; refine Measure.ext_of_singleton fun m ↦ ?_
        have _ := isProbabilityMeasure_multinomialMeasure k (alohaUniformSimplex κ)
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m),
          Measure.dirac_apply' _ (measurableSet_singleton m)]
        by_cases hmk : m = k
        · subst hmk; simp only [Set.indicator_of_mem (Set.mem_singleton m)]
          exact multinomialMeasure_sum_eq m (alohaUniformSimplex κ)
        · rw [Set.indicator_of_notMem (by simp [Ne.symm hmk])]
          have hdisj : Disjoint ((fun z : Fin (max κ 1) → ℕ ↦ ∑ c, z c) ⁻¹' {m})
              {z : Fin (max κ 1) → ℕ | ∑ c, z c = k} :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ hmk (h1.symm.trans h2)
          have hle1 : multinomialMeasure k (alohaUniformSimplex κ)
              ((fun z ↦ ∑ c, z c) ⁻¹' {m}) +
              multinomialMeasure k (alohaUniformSimplex κ) {z | ∑ c, z c = k} ≤ 1 := by
            rw [← measure_union hdisj .of_discrete]; exact prob_le_one
          rw [multinomialMeasure_sum_eq] at hle1
          exact nonpos_iff_eq_zero.mp
            ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by simpa using hle1))
      simp_rw [hdirac]
      exact (Measure.bind_dirac_eq_map _ (measurable_of_countable _)).trans Measure.map_id
    rwa [← hmap, hbind_dirac] at hL
  have hA_real : (alohaLocalMCMeasure b p κ N).real {ω | alohaLocalMCSlotAttempts ω j = a} =
      (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {a} := by
    change (alohaLocalMCMeasure b p κ N).real
      ((fun ω ↦ alohaLocalMCSlotAttempts ω j) ⁻¹' {a}) = _
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a), hlawA.map_eq]
  have hA_pos : (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {a} ≠ 0 := by
    rw [measureReal_def, ne_eq, ENNReal.toReal_eq_zero_iff]
    exact not_or.mpr ⟨ha, measure_ne_top _ _⟩
  rw [measureReal_def, ProbabilityTheory.cond_apply (.of_discrete), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    show {ω : AlohaLocalMCConfig b κ N | alohaLocalMCSlotAttempts ω j = a} ∩
      {ω | alohaLocalMCSlotDelivered ω j = s} =
      {ω | alohaLocalMCSlotAttempts ω j = a ∧ alohaLocalMCSlotDelivered ω j = s} from rfl,
    alohaLocalMCSlotKernel_cond_poisson_eq b p hα hκ N j a s, hA_real]
  field_simp [hA_pos]

end SlotKernelIdentity

end Papers.arxiv_2301_08180
