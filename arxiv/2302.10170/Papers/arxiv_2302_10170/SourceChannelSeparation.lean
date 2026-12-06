module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, S. Ashwin Hebbar,
Yihan Jiang, Hyeji Kim, Pramod Viswanath, "Compressed Error HARQ: Feedback Communication on
Noise-Asymmetric Channels", arXiv:2302.10170 (v1), https://arxiv.org/abs/2302.10170v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.SideInformationCovering
public import Papers.arxiv_2302_10170.SystemModel

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Source-Channel Separation for Transmission of Residual Error (Appendix C)

This module formalizes Appendix C (`Appendix.tex`, Figure 7, Theorem 1, Proof Equations
(10)–(12)) of Ankireddy et al., *Compressed Error HARQ: Feedback Communication on
Noise-Asymmetric Channels* (`arXiv:2302.10170v1`):

1. **Multi-letter converse chain (Equations (10)–(12))**:
   - Equation (10) (`appendixC_proof_eq1`): $K R_{\mathrm{SI}}(D) \le I(U^K; V^K \mid S^K)$ for any
     $(K, N)$ code with normalized expected distortion at most $D$.
   - Equation (11) (`appendixC_proof_eq2`): data processing inequality
     $\frac{1}{K} I(U^K; V^K \mid S^K) \le \frac{1}{K} I(U^K; Y^N \mid S^K)$ along the Markov chain
     $U^K - (Y^N, S^K) - V^K$.
   - Equation (12) (`appendixC_proof_eq3`): conditional chain rule and memoryless channel capacity
     bound $I(U^K; Y^N \mid S^K) \le N C$.
2. **Theorem 1 converse and separation achievability**:
   - Non-asymptotic converse (`appendixC_theorem1_converse_nonasymptotic`,
     `appendixC_theorem1_converse_nonasymptotic_ratio`) and operational asymptotic separation
     converse, achievability, interior equivalence (`appendixC_theorem1_iff`,
     `appendixC_theorem1_ratio_iff`), and sharp positive-rate / positive-capacity boundary
     equivalences (`appendixC_theorem1_iff_of_pos`, `appendixC_theorem1_ratio_iff_of_pos_cap`).
3. **CE-HARQ round-$i$ binary specialization (`fig:source_channel`)**:
   - Joint source and previous-estimate side-information distribution
     `ceHarqRoundSourceSideInfoPMF` with $S = \hat{U}^{(i-1)} = U \oplus E$, XOR inversion,
     marginals, bridges from `BlockFeedbackRound` (`toDiscreteSideInfoJSCCCode`,
     `toBpskDiscreteSideInfoJSCCCode`), and instantiation of Theorem 1 under Hamming distortion
     (`ceHarqRound_sourceChannelSeparation_iff`,
     `ceHarqRound_sourceChannelSeparation_iff_of_pos`).
4. **Counterexamples documenting the asymptotic, feasibility, and boundary hypotheses
   (`Appendix.tex:214`)**:
   - `appendixC_zero_rateDistortion_counterexample` ($S = U$, where $R_{\mathrm{SI}}(0) = 0$),
   - `appendixC_finite_blocklength_counterexample` ($K = N = 1$ on $\mathrm{Fin}\,3$ over a
     noiseless binary channel at $D = 1/4$),
   - `appendixC_infeasible_distortion_counterexample` (`siRdFeasibleChannels = ∅` where
     `sInf ∅ = 0`),
   - `appendixC_zero_capacity_boundary_counterexample` ($\rho = 0, C = 0$ with
     $R_{\mathrm{SI}}(0) > 0$).

## Main declarations

* `Papers.arxiv_2302_10170.appendixC_proof_eq1`,
  `Papers.arxiv_2302_10170.appendixC_proof_eq2`,
  `Papers.arxiv_2302_10170.appendixC_proof_eq3`: converse chain Equations (10)–(12).
* `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_converse_nonasymptotic_ratio`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_converse`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_achievable`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_iff`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_iff_of_pos`,
  `Papers.arxiv_2302_10170.appendixC_theorem1_ratio_iff_of_pos_cap`: Theorem 1 converse and direct
  separation results.
* `Papers.arxiv_2302_10170.ceHarqRoundSourceSideInfoPMF`,
  `Papers.arxiv_2302_10170.hammingSymbolDist`,
  `Papers.arxiv_2302_10170.BlockFeedbackRound.toDiscreteSideInfoJSCCCode`,
  `Papers.arxiv_2302_10170.BlockFeedbackRound.toBpskDiscreteSideInfoJSCCCode`,
  `Papers.arxiv_2302_10170.ceHarqRound_sourceChannelSeparation_iff`,
  `Papers.arxiv_2302_10170.ceHarqRound_sourceChannelSeparation_iff_of_pos`: round-$i$ CE-HARQ
  specialization.
* `Papers.arxiv_2302_10170.appendixC_zero_rateDistortion_counterexample`,
  `Papers.arxiv_2302_10170.appendixC_finite_blocklength_counterexample`,
  `Papers.arxiv_2302_10170.appendixC_infeasible_distortion_counterexample`,
  `Papers.arxiv_2302_10170.appendixC_zero_capacity_boundary_counterexample`: counterexamples to
  unqualified finite-blocklength, infeasible-distortion, zero-rate, and $\rho = C = 0$ boundary
  forms of Theorem 1.

## Source correspondence

* Appendix C (`Appendix.tex`, lines 195–251):
  - Setup & Figure 7 (lines 199–209):
    `ceHarqRoundSourceSideInfoPMF`, `hammingSymbolDist`,
    `BlockFeedbackRound.toDiscreteSideInfoJSCCCode`,
    `BlockFeedbackRound.toBpskDiscreteSideInfoJSCCCode`.
  - Equation (10) (lines 224–231): `appendixC_proof_eq1`.
  - Equation (11) (lines 234–237): `appendixC_proof_eq2`.
  - Equation (12) (lines 240–249): `appendixC_proof_eq3`.
  - Theorem 1 (lines 212–218, 220–251): `appendixC_theorem1_converse_nonasymptotic`,
    `appendixC_theorem1_converse_nonasymptotic_ratio`, `appendixC_theorem1_converse`,
    `appendixC_theorem1_achievable`, `appendixC_theorem1_iff`, `appendixC_theorem1_ratio_iff`,
    `appendixC_theorem1_iff_of_pos`, `appendixC_theorem1_ratio_iff_of_pos_cap`,
    `ceHarqRound_sourceChannelSeparation_iff`,
    `ceHarqRound_sourceChannelSeparation_iff_of_pos`.

## Formalization Notes

* Appendix C, Theorem 1 (`Appendix.tex:214`): states for fixed integers $K, N$ that a rate-$K/N$
  code achieves distortion $D$ if and only if $K / N \le C / R_{\mathrm{SI}}(D)$. Operationally,
  this holds in the asymptotic blocklength regime (`IsAchievableSideInfoJSCCRatio`) under
  distortion feasibility `hfeas` (necessary because `sInf ∅ = 0`, see
  `appendixC_infeasible_distortion_counterexample`) and nonempty channel input `[Nonempty X]`,
  whenever either $\rho > 0$ (`appendixC_theorem1_iff_of_pos`, which includes the capacity boundary
  $\rho R_{\mathrm{SI}}(D) = C$) or away from the degenerate $\rho = 0, C = 0$ boundary
  (`appendixC_theorem1_iff`, `appendixC_zero_capacity_boundary_counterexample`). Fixed finite
  $(K, N)$ fails (`appendixC_finite_blocklength_counterexample`), and $R_{\mathrm{SI}}(D) = 0$
  makes $C / R_{\mathrm{SI}}(D)$ degenerate (`appendixC_zero_rateDistortion_counterexample`). See
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2302_10170

private lemma log_two_pos_appC : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Section 1: Converse Equations (10)–(12) -/

section ConverseChain

variable {U S X Y V : Type*} [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]

omit [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V] in
private lemma siJsccJointLaw_map_coord
    [Finite U] [Finite S] [Finite X] [Finite Y] [Finite V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) (i : Fin K) :
    (siJsccJointLaw pUS Wch code).toMeasure.map (fun z ↦ (z.1 i, z.2.1 i)) = pUS.toMeasure := by
  have hlaw_pi : (siJsccJointLaw pUS Wch code).toMeasure.map
      (fun z ↦ fun j : Fin K ↦ (z.1 j, z.2.1 j)) = (PMF.pi fun _ : Fin K ↦ pUS).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, siJsccJointLaw_map_source]
  have hcomp : (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
      (Fin K → V) ↦ (z.1 i, z.2.1 i)) =
      (fun us : Fin K → U × S ↦ us i) ∘ fun z ↦ fun j : Fin K ↦ (z.1 j, z.2.1 j) := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hlaw_pi,
    PMF.toMeasure_map (fun us : Fin K → U × S ↦ us i) _ Measurable.of_discrete,
    map_eval_pi_const]

omit [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V] in
private lemma siJsccJointLaw_iIndepFun
    [Finite U] [Finite S] [Finite X] [Finite Y] [Finite V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    iIndepFun (fun (i : Fin K) (z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
      (Fin N → Y) × (Fin K → V)) ↦ (z.1 i, z.2.1 i))
      (siJsccJointLaw pUS Wch code).toMeasure := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype S := Fintype.ofFinite S
  let P := (siJsccJointLaw pUS Wch code).toMeasure
  have hlaw_pi : P.map (fun z ↦ fun j : Fin K ↦ (z.1 j, z.2.1 j)) =
      (PMF.pi fun _ : Fin K ↦ pUS).toMeasure := by
    dsimp [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, siJsccJointLaw_map_source]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S_idx sets _
  have hpre : (⋂ i ∈ S_idx, (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
      (Fin N → Y) × (Fin K → V) ↦ (z.1 i, z.2.1 i)) ⁻¹' sets i) =
      (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V) ↦
        fun j : Fin K ↦ (z.1 j, z.2.1 j)) ⁻¹'
          {us : Fin K → U × S | ∀ i ∈ S_idx, us i ∈ sets i} := by
    ext z; simp
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hlaw_pi,
    PMF.toMeasure_apply_fintype]
  simp_rw [Set.indicator_apply, ← Finset.sum_filter]
  have hprod_sets :
      (∑ us ∈ Finset.univ.filter (fun us : Fin K → U × S ↦ ∀ i ∈ S_idx, us i ∈ sets i),
        (PMF.pi fun _ : Fin K ↦ pUS) us) =
      ∏ i ∈ S_idx, pUS.toMeasure (sets i) := by
    rw [Finset.sum_filter]
    have hfactor : ∀ us : Fin K → U × S,
        (if ∀ i ∈ S_idx, us i ∈ sets i then ∏ i : Fin K, pUS (us i) else 0) =
          ∏ i : Fin K, (if i ∈ S_idx then (if us i ∈ sets i then pUS (us i) else 0)
            else pUS (us i)) := by
      intro us
      by_cases hall : ∀ i ∈ S_idx, us i ∈ sets i
      · rw [ite_eq_left hall]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S_idx
        · simp [hi, hall i hi]
        · simp [hi]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i₀, hi₀, hnot⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hnot])).symm
    simp_rw [PMF.pi_apply, hfactor]
    have hswap_prod :
        (∑ us : Fin K → U × S,
          ∏ i : Fin K,
            (if i ∈ S_idx then (if us i ∈ sets i then pUS (us i) else 0) else pUS (us i))) =
        ∏ i : Fin K, ∑ a : U × S,
          (if i ∈ S_idx then (if a ∈ sets i then pUS a else 0) else pUS a) :=
      (Fintype.prod_sum fun i a ↦
        if i ∈ S_idx then (if a ∈ sets i then pUS a else 0) else pUS a).symm
    rw [hswap_prod, ← Finset.prod_subset (Finset.subset_univ S_idx)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi, PMF.toMeasure_apply_fintype, Set.indicator_apply]
    · intro i _ hi
      simp only [hi, ↓reduceIte]
      have ht := pUS.tsum_coe
      rw [tsum_fintype] at ht
      exact ht
  have hfilter_eq :
      (∑ a ∈ Finset.univ.filter (fun a : Fin K → U × S ↦ a ∈ {us | ∀ i ∈ S_idx, us i ∈ sets i}),
        (PMF.pi fun _ : Fin K ↦ pUS) a) =
      ∑ us ∈ Finset.univ.filter (fun us : Fin K → U × S ↦ ∀ i ∈ S_idx, us i ∈ sets i),
        (PMF.pi fun _ : Fin K ↦ pUS) us :=
    Finset.sum_congr (by ext us; simp) fun _ _ ↦ rfl
  rw [hfilter_eq, hprod_sets]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← siJsccJointLaw_map_coord pUS Wch code i,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

private lemma siJsccAvgDistortion_eq_sum
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    siJsccAvgDistortion pUS Wch d code =
      ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
        ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ)) :=
  rfl

/-- **Converse Equation (10)** (`Appendix.tex`, lines 224–231): for any
$(K, N)$ two-sided side-information JSCC code with $K \ge 1$ achieving normalized expected block
distortion $\frac{1}{K}\mathbb{E}\left[\sum_{i=1}^K d(U_i, V_i)\right] \le D$,
$$K R_{\mathrm{SI}}(D) \le I(U^K; V^K \mid S^K).$$ -/
theorem appendixC_proof_eq1
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ)
    {K N : ℕ} (hK : 1 ≤ K) (code : SideInfoJSCCCode U S X Y V K N) {D : ℝ}
    (hdist : siJsccAvgDistortion pUS Wch d code ≤ D) :
    (K : ℝ) * siRateDistortion pUS d D ≤
      condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / Real.log 2 := by
  let P := (siJsccJointLaw pUS Wch code).toMeasure
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hdist_int : (∑ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P) / (K : ℝ) ≤ D := by
    have heq : (∑ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P) / (K : ℝ) =
        siJsccAvgDistortion pUS Wch d code := by
      rw [siJsccAvgDistortion_eq_sum]
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      have hint : ∀ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P =
          ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 i) (z.2.2.2.2 i) := fun i ↦ by
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp [P]
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      simp_rw [hint]
      refine congrArg (· / (K : ℝ)) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
    rwa [heq]
  exact condMutualInfoRVReal_ge_mul_siRateDistortion hK
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete
    (siJsccJointLaw_iIndepFun pUS Wch code) (siJsccJointLaw_map_coord pUS Wch code) hdist_int

omit [Fintype X] in
/-- **Converse Equation (11)** (`Appendix.tex`, lines 234–237): data
processing inequality along the Markov chain $U^K - (Y^N, S^K) - V^K$,
$$\frac{1}{K} I(U^K; V^K \mid S^K) \le \frac{1}{K} I(U^K; Y^N \mid S^K).$$ -/
theorem appendixC_proof_eq2 [Finite X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / (K : ℝ) ≤
      condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / (K : ℝ) :=
  div_le_div_of_nonneg_right (siJscc_condMutualInfo_le_output pUS Wch code) (Nat.cast_nonneg K)

omit [Fintype V] in
/-- **Converse Equation (12)** (`Appendix.tex`, lines 240–249): conditional
chain rule, Markov chain $(U^K, Y^{<j}) - X_j - Y_j$ given $S^K$, and discrete memoryless channel
capacity bound,
$$I(U^K; Y^N \mid S^K) \le N C.$$ -/
theorem appendixC_proof_eq3 [Finite V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / Real.log 2 ≤
      (N : ℝ) * infoCapacity Wch :=
  siJscc_output_condMutualInfo_le_channelCapacity pUS Wch code

/-! ### Section 2: Theorem 1 Converse and Separation Achievability -/

/-- **Theorem 1 non-asymptotic converse** (`Appendix.tex`, Theorem 1 & Equations (10)–(12), lines
212–251): combining Equations (10), (11), and (12) yields
$$K R_{\mathrm{SI}}(D) \le N C$$
for every $(K, N)$ code ($K \ge 1$) with normalized expected distortion at most $D$. -/
theorem appendixC_theorem1_converse_nonasymptotic
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ)
    {K N : ℕ} (hK : 1 ≤ K) (code : SideInfoJSCCCode U S X Y V K N) {D : ℝ}
    (hdist : siJsccAvgDistortion pUS Wch d code ≤ D) :
    (K : ℝ) * siRateDistortion pUS d D ≤ (N : ℝ) * infoCapacity Wch := by
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have h10 := appendixC_proof_eq1 pUS Wch d hK code hdist
  have h11 := appendixC_proof_eq2 pUS Wch code
  have h12 := appendixC_proof_eq3 pUS Wch code
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlog2 := log_two_pos_appC
  have hmid :
      condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure ≤
      condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure :=
    (div_le_div_iff_of_pos_right hK_pos).mp h11
  exact h10.trans ((div_le_div_of_nonneg_right hmid hlog2.le).trans h12)

/-- **Theorem 1 non-asymptotic rate-ratio converse** (`Appendix.tex:214`): when $K, N \ge 1$ and
$R_{\mathrm{SI}}(D) > 0$, any $(K, N)$ code achieving distortion at most $D$ satisfies
$$K / N \le C / R_{\mathrm{SI}}(D).$$ -/
theorem appendixC_theorem1_converse_nonasymptotic_ratio
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ)
    {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (code : SideInfoJSCCCode U S X Y V K N) {D : ℝ}
    (hR : 0 < siRateDistortion pUS d D) (hdist : siJsccAvgDistortion pUS Wch d code ≤ D) :
    (K : ℝ) / (N : ℝ) ≤ infoCapacity Wch / siRateDistortion pUS d D := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hN_pos hR]
  simpa [mul_comm] using appendixC_theorem1_converse_nonasymptotic pUS Wch d hK code hdist

/-- **Theorem 1 asymptotic converse** (`Appendix.tex:214`): if a source-to-channel symbol ratio
$\rho \ge 0$ is operationally achievable at distortion level $D$ with two-sided side information,
then $\rho R_{\mathrm{SI}}(D) \le C$. -/
theorem appendixC_theorem1_converse
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hρ : 0 ≤ ρ) (hach : IsAchievableSideInfoJSCCRatio pUS Wch d D ρ) :
    ρ * siRateDistortion pUS d D ≤ infoCapacity Wch :=
  isAchievableSideInfoJSCCRatio_converse pUS Wch d hρ hach

/-- **Theorem 1 asymptotic rate-ratio converse** (`Appendix.tex:214`): when
$R_{\mathrm{SI}}(D) > 0$, any operationally achievable ratio $\rho \ge 0$ satisfies
$\rho \le C / R_{\mathrm{SI}}(D)$. -/
theorem appendixC_theorem1_converse_ratio
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 < siRateDistortion pUS d D)
    (hach : IsAchievableSideInfoJSCCRatio pUS Wch d D ρ) :
    ρ ≤ infoCapacity Wch / siRateDistortion pUS d D :=
  (le_div_iff₀ hR).mpr (appendixC_theorem1_converse pUS Wch d hρ hach)

/-- **Theorem 1 separation achievability** (`Appendix.tex:214, 221`): separate source-channel
coding achieves every ratio $\rho \ge 0$ in the strict interior
$\rho R_{\mathrm{SI}}(D) < C$ (and whenever $R_{\mathrm{SI}}(D) = 0 \le C$). -/
theorem appendixC_theorem1_achievable [Nonempty X]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hstrict : ρ * siRateDistortion pUS d D < infoCapacity Wch ∨
      (siRateDistortion pUS d D = 0 ∧ 0 ≤ infoCapacity Wch)) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ :=
  isAchievableSideInfoJSCCRatio_achievable pUS Wch d hfeas hρ hstrict

/-- **Theorem 1 interior equivalence** (`Appendix.tex:214`): for any $\rho \ge 0$ away from the
capacity boundary $\rho R_{\mathrm{SI}}(D) = C$, $\rho$ is operationally achievable at distortion
level $D$ if and only if $\rho R_{\mathrm{SI}}(D) \le C$. -/
theorem appendixC_theorem1_iff [Nonempty X]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hinterior : ρ * siRateDistortion pUS d D ≠ infoCapacity Wch) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ρ * siRateDistortion pUS d D ≤ infoCapacity Wch :=
  isAchievableSideInfoJSCCRatio_iff pUS Wch d hfeas hρ hinterior

/-- **Theorem 1 ratio-form interior equivalence** (`Appendix.tex:214`): when
$R_{\mathrm{SI}}(D) > 0$ and $\rho \neq C / R_{\mathrm{SI}}(D)$, a ratio $\rho \ge 0$ is
operationally achievable at distortion level $D$ if and only if
$\rho \le C / R_{\mathrm{SI}}(D)$. -/
theorem appendixC_theorem1_ratio_iff [Nonempty X]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hR : 0 < siRateDistortion pUS d D)
    (hinterior : ρ ≠ infoCapacity Wch / siRateDistortion pUS d D) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ρ ≤ infoCapacity Wch / siRateDistortion pUS d D := by
  have hinterior' : ρ * siRateDistortion pUS d D ≠ infoCapacity Wch := by
    intro heq
    apply hinterior
    rw [← heq, mul_div_cancel_right₀ _ hR.ne']
  rw [appendixC_theorem1_iff pUS Wch d hfeas hρ hinterior', le_div_iff₀ hR]

/-- **Theorem 1 sharp positive-ratio equivalence (including capacity boundary)**
(`Appendix.tex:214`): for any strictly positive symbol ratio $\rho > 0$, $\rho$ is operationally
achievable at feasible distortion $D$ if and only if $\rho R_{\mathrm{SI}}(D) \le C$, without
excluding the capacity boundary $\rho R_{\mathrm{SI}}(D) = C$. -/
theorem appendixC_theorem1_iff_of_pos [Nonempty X]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 < ρ) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ρ * siRateDistortion pUS d D ≤ infoCapacity Wch := by
  constructor
  · exact appendixC_theorem1_converse pUS Wch d hρ.le
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact appendixC_theorem1_achievable pUS Wch d hfeas hρ.le (Or.inl hlt)
    · by_cases hR0 : siRateDistortion pUS d D = 0
      · exact appendixC_theorem1_achievable pUS Wch d hfeas hρ.le
          (Or.inr ⟨hR0, by rw [← heq, hR0, mul_zero]⟩)
      · have hR_pos : 0 < siRateDistortion pUS d D :=
          lt_of_le_of_ne (siRateDistortion_nonneg hfeas) (Ne.symm hR0)
        intro ε hε
        let δ : ℝ := min (ε / 2) (ρ / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hρ)
        have hρ'_nonneg : 0 ≤ ρ - δ := by
          have : δ ≤ ρ / 2 := min_le_right _ _
          linarith
        have hlt' : (ρ - δ) * siRateDistortion pUS d D < infoCapacity Wch := by
          rw [← heq]
          exact mul_lt_mul_of_pos_right (sub_lt_self ρ hδ_pos) hR_pos
        obtain ⟨K, N, code, hK, hN, hKN, hdist⟩ :=
          appendixC_theorem1_achievable pUS Wch d hfeas hρ'_nonneg (Or.inl hlt')
            (ε / 2) (half_pos hε)
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        exact ⟨K, N, code, hK, hN, by linarith, by linarith⟩

/-- **Theorem 1 sharp ratio equivalence for positive capacity** (`Appendix.tex:214`): when
$R_{\mathrm{SI}}(D) > 0$ and $C > 0$, a ratio $\rho \ge 0$ is operationally achievable at feasible
distortion $D$ if and only if $\rho \le C / R_{\mathrm{SI}}(D)$ (including $\rho = C /
R_{\mathrm{SI}}(D)$). -/
theorem appendixC_theorem1_ratio_iff_of_pos_cap [Nonempty X]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hR : 0 < siRateDistortion pUS d D) (hC : 0 < infoCapacity Wch) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ρ ≤ infoCapacity Wch / siRateDistortion pUS d D := by
  by_cases hinterior : ρ = infoCapacity Wch / siRateDistortion pUS d D
  · subst hinterior
    have hρ_pos : 0 < infoCapacity Wch / siRateDistortion pUS d D := div_pos hC hR
    rw [appendixC_theorem1_iff_of_pos pUS Wch d hfeas hρ_pos, div_mul_cancel₀ _ hR.ne']
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · exact appendixC_theorem1_ratio_iff pUS Wch d hfeas hρ hR hinterior

end ConverseChain

/-! ### Section 3: CE-HARQ Round-$i$ Binary Residual-Error Specialization -/

/-- Binary XOR self-inverse cancellation in $\mathrm{ZMod}\,2$: $u \oplus (u \oplus e) = e$. -/
@[simp, grind =]
theorem zmodTwo_add_add_cancel_left (u e : ZMod 2) : u + (u + e) = e := by
  revert u e; decide

/-- Binary XOR equation inversion in $\mathrm{ZMod}\,2$: $u \oplus e = s \iff e = u \oplus s$. -/
theorem zmodTwo_add_eq_iff (u e s : ZMod 2) : u + e = s ↔ e = u + s :=
  ⟨fun h ↦ by rw [← h, zmodTwo_add_add_cancel_left],
   fun h ↦ by rw [h, zmodTwo_add_add_cancel_left]⟩

/-- Joint source and previous-estimate side-information law $(U, S) = (U, U \oplus E)$ for round
$i$ of CE-HARQ (`Appendix.tex:199-201`, `fig:source_channel`), where $U \sim p_U$ and the residual
error $E \sim p_E$ is independent of $U$. -/
def ceHarqRoundSourceSideInfoPMF (pU pE : PMF (ZMod 2)) : PMF (ZMod 2 × ZMod 2) :=
  pU.bind fun u ↦ pE.map fun e ↦ (u, u + e)

/-- Unfolding lemma for `ceHarqRoundSourceSideInfoPMF`. -/
theorem ceHarqRoundSourceSideInfoPMF_def (pU pE : PMF (ZMod 2)) :
    ceHarqRoundSourceSideInfoPMF pU pE = pU.bind fun u ↦ pE.map fun e ↦ (u, u + e) := by
  rfl

/-- Pointwise evaluation of `ceHarqRoundSourceSideInfoPMF pU pE`:
$\Pr(U = u, S = s) = p_U(u)\, p_E(u \oplus s)$. -/
@[simp, grind =]
theorem ceHarqRoundSourceSideInfoPMF_apply (pU pE : PMF (ZMod 2)) (u s : ZMod 2) :
    ceHarqRoundSourceSideInfoPMF pU pE (u, s) = pU u * pE (u + s) := by
  rw [ceHarqRoundSourceSideInfoPMF, PMF.bind_apply, tsum_eq_single u]
  · rw [PMF.map_apply, tsum_eq_single (u + s)]
    · simp [zmodTwo_add_add_cancel_left]
    · intro e he
      have hne : ¬ (u, s) = (u, u + e) := by
        intro h
        exact he ((zmodTwo_add_eq_iff u e s).mp (Prod.ext_iff.mp h).2.symm)
      simp [hne]
  · intro u' hu'
    have h0 : (pE.map fun e ↦ (u', u' + e)) (u, s) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : ¬ (u, s) = (u', u' + e) := fun h ↦ hu' (Prod.ext_iff.mp h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma zmodTwo_sum_ennreal_eq_zero_add_one (f : ZMod 2 → ℝ≥0∞) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma zmodTwo_eq_zero_or_one_appC (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmodTwo_add_ne_zero_of_ne {u s : ZMod 2} (hne : u ≠ s) : u + s ≠ 0 := by
  rcases zmodTwo_eq_zero_or_one_appC u with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one_appC s with rfl | rfl <;>
    simp_all

/-- The source marginal of `ceHarqRoundSourceSideInfoPMF pU pE` equals `pU`. -/
theorem ceHarqRoundSourceSideInfoPMF_map_fst (pU pE : PMF (ZMod 2)) :
    (ceHarqRoundSourceSideInfoPMF pU pE).map Prod.fst = pU := by
  ext u
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [↓reduceIte, ceHarqRoundSourceSideInfoPMF_apply]
    have hsumE : (∑ s : ZMod 2, pE (u + s)) = 1 := by
      have ht := pE.tsum_coe
      rw [tsum_fintype, zmodTwo_sum_ennreal_eq_zero_add_one] at ht
      rw [zmodTwo_sum_ennreal_eq_zero_add_one]
      rcases zmodTwo_eq_zero_or_one_appC u with rfl | rfl
      · simpa using ht
      · have h10 : (1 : ZMod 2) + 0 = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h10, h11, add_comm]
        exact ht
    rw [← Finset.mul_sum, hsumE, mul_one]
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [Ne.symm hu']
  · intro hu; exact False.elim (hu (Finset.mem_univ _))

/-- The residual-error pushforward $(u, s) \mapsto u \oplus s$ of
`ceHarqRoundSourceSideInfoPMF pU pE` equals `pE`. -/
theorem ceHarqRoundSourceSideInfoPMF_map_add (pU pE : PMF (ZMod 2)) :
    (ceHarqRoundSourceSideInfoPMF pU pE).map (fun p : ZMod 2 × ZMod 2 ↦ p.1 + p.2) = pE := by
  ext e
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hrow : ∀ u : ZMod 2,
      (∑ s : ZMod 2, if e = u + s then ceHarqRoundSourceSideInfoPMF pU pE (u, s) else 0) =
        pU u * pE e := fun u ↦ by
    rw [Finset.sum_eq_single (u + e)]
    · simp [zmodTwo_add_add_cancel_left]
    · intro s _ hs
      have hne : e ≠ u + s := fun h ↦ hs ((zmodTwo_add_eq_iff u s e).mp h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  trans ∑ u : ZMod 2, pU u * pE e
  · exact Finset.sum_congr rfl fun u _ ↦ by convert hrow u
  · rw [← Finset.sum_mul]
    have ht := pU.tsum_coe
    rw [tsum_fintype] at ht
    rw [ht, one_mul]

/-- Binary Hamming symbol distortion $d(u, v) = \mathbf{1}[u \neq v]$ on $\mathrm{ZMod}\,2$. -/
def hammingSymbolDist (u v : ZMod 2) : ℝ :=
  if u = v then 0 else 1

/-- Unfolding lemma for `hammingSymbolDist`. -/
theorem hammingSymbolDist_def (u v : ZMod 2) :
    hammingSymbolDist u v = if u = v then 0 else 1 := by
  rfl

@[simp, grind =]
theorem hammingSymbolDist_self (u : ZMod 2) : hammingSymbolDist u u = 0 := by
  simp [hammingSymbolDist]

theorem hammingSymbolDist_nonneg (u v : ZMod 2) : 0 ≤ hammingSymbolDist u v := by
  unfold hammingSymbolDist
  split_ifs <;> norm_num

theorem hammingSymbolDist_le_one (u v : ZMod 2) : hammingSymbolDist u v ≤ 1 := by
  unfold hammingSymbolDist
  split_ifs <;> norm_num

/-- For any binary source-side-information PMF and any $D \ge 0$, the feasible test-channel set
`siRdFeasibleChannels pUS hammingSymbolDist D` is nonempty (witnessed by $V = U$). -/
theorem siRdFeasibleChannels_hammingSymbolDist_nonempty (pUS : PMF (ZMod 2 × ZMod 2))
    {D : ℝ} (hD : 0 ≤ D) :
    (siRdFeasibleChannels pUS hammingSymbolDist D).Nonempty := by
  refine ⟨fun z ↦ PMF.pure z.1, ?_⟩
  rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
  have hzero : (∑ u : ZMod 2, ∑ s : ZMod 2, ∑ v : ZMod 2,
      (pUS (u, s)).toReal * (PMF.pure u v).toReal * hammingSymbolDist u v) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦
      Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [PMF.pure_apply, Ne.symm huv]
  linarith

/-- Viewing a single round `BlockFeedbackRound K N` (from `SystemModel`) followed by hard-decision
binary channel outputs as a two-sided side-information JSCC code on $\mathrm{ZMod}\,2$. -/
def BlockFeedbackRound.toDiscreteSideInfoJSCCCode {K N : ℕ} (r : BlockFeedbackRound K N) :
    SideInfoJSCCCode (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) K N where
  enc p := r.encoder p.1 p.2
  dec p := r.decoder (bitVecToReal p.1) p.2

/-- Viewing a single round `BlockFeedbackRound K N` with BPSK modulation (`bpskModVec`) at the
channel output as a two-sided side-information JSCC code on $\mathrm{ZMod}\,2$. -/
def BlockFeedbackRound.toBpskDiscreteSideInfoJSCCCode {K N : ℕ} (r : BlockFeedbackRound K N) :
    SideInfoJSCCCode (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) K N where
  enc p := r.encoder p.1 p.2
  dec p := r.decoder (bpskModVec p.1) p.2

/-- **CE-HARQ round-$i$ source-channel separation theorem** (`Appendix.tex`, Theorem 1 &
`fig:source_channel`): for binary message $U \sim p_U$ and previous-round estimate side
information $S = U \oplus E$ with $E \sim p_E$, at any distortion level $D \ge 0$ and ratio
$\rho \ge 0$ away from the capacity boundary, $\rho$ is operationally achievable under Hamming
distortion if and only if $\rho R_{\mathrm{SI}}(p_{U,S}, d_H, D) \le C$. -/
theorem ceHarqRound_sourceChannelSeparation_iff
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (pU pE : PMF (ZMod 2)) (Wch : DiscreteChannel X Y) {D ρ : ℝ}
    (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hinterior : ρ * siRateDistortion (ceHarqRoundSourceSideInfoPMF pU pE)
      hammingSymbolDist D ≠ infoCapacity Wch) :
    IsAchievableSideInfoJSCCRatio (ceHarqRoundSourceSideInfoPMF pU pE)
        Wch hammingSymbolDist D ρ ↔
      ρ * siRateDistortion (ceHarqRoundSourceSideInfoPMF pU pE)
        hammingSymbolDist D ≤ infoCapacity Wch :=
  appendixC_theorem1_iff (ceHarqRoundSourceSideInfoPMF pU pE) Wch hammingSymbolDist
    (siRdFeasibleChannels_hammingSymbolDist_nonempty _ hD) hρ hinterior

/-- **CE-HARQ round-$i$ source-channel separation theorem (including capacity boundary)** for
strictly positive symbol ratios $\rho > 0$. -/
theorem ceHarqRound_sourceChannelSeparation_iff_of_pos
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (pU pE : PMF (ZMod 2)) (Wch : DiscreteChannel X Y) {D ρ : ℝ}
    (hD : 0 ≤ D) (hρ : 0 < ρ) :
    IsAchievableSideInfoJSCCRatio (ceHarqRoundSourceSideInfoPMF pU pE)
        Wch hammingSymbolDist D ρ ↔
      ρ * siRateDistortion (ceHarqRoundSourceSideInfoPMF pU pE)
        hammingSymbolDist D ≤ infoCapacity Wch :=
  appendixC_theorem1_iff_of_pos (ceHarqRoundSourceSideInfoPMF pU pE) Wch hammingSymbolDist
    (siRdFeasibleChannels_hammingSymbolDist_nonempty _ hD) hρ

/-! ### Section 4: Counterexamples to Literal Finite-Blocklength / Zero-Rate Theorem 1 -/

/-- **Zero-rate-distortion counterexample** (`Appendix.tex:214`): when $S = U$ ($E = 0$ almost
surely, `pE = PMF.pure 0`), $R_{\mathrm{SI}}(0) = 0$ so $C / R_{\mathrm{SI}}(0) = 0$ under real
division by zero, yet for every $K, N \ge 1$ the side-information-only decoder
$\mathrm{dec}(y^N, s^K) = s^K$ achieves zero distortion even over a zero-capacity channel, and
every symbol ratio $\rho \ge 0$ is operationally achievable at $D = 0$. -/
theorem appendixC_zero_rateDistortion_counterexample
    (pU : PMF (ZMod 2)) {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (Wch : DiscreteChannel X Y) :
    let pUS := ceHarqRoundSourceSideInfoPMF pU (PMF.pure 0)
    siRateDistortion pUS hammingSymbolDist 0 = 0 ∧
      infoCapacity Wch / siRateDistortion pUS hammingSymbolDist 0 = 0 ∧
      (∀ (K N : ℕ) (x₀ : X),
        let code : SideInfoJSCCCode (ZMod 2) (ZMod 2) X Y (ZMod 2) K N :=
          { enc := fun _ _ ↦ x₀, dec := fun p ↦ p.2 }
        siJsccAvgDistortion pUS Wch hammingSymbolDist code = 0) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → IsAchievableSideInfoJSCCRatio pUS Wch hammingSymbolDist 0 ρ) := by
  classical
  intro pUS
  have hfeas : (siRdFeasibleChannels pUS hammingSymbolDist 0).Nonempty :=
    siRdFeasibleChannels_hammingSymbolDist_nonempty pUS le_rfl
  have hR0 : siRateDistortion pUS hammingSymbolDist 0 = 0 := by
    rw [siRateDistortion_eq_zero_iff pUS hammingSymbolDist 0 hfeas]
    refine ⟨id, le_of_eq <| Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_⟩
    by_cases hus : u = s
    · subst hus; simp
    · have hp0 : pUS (u, s) = 0 := by
        have hne : u + s ≠ (0 : ZMod 2) := zmodTwo_add_ne_zero_of_ne hus
        simp [pUS, PMF.pure_apply, hne]
      simp [hp0]
  have hdiv0 : infoCapacity Wch / siRateDistortion pUS hammingSymbolDist 0 = 0 := by
    rw [hR0, div_zero]
  have hcode0 : ∀ (K N : ℕ) (x₀ : X),
      let code : SideInfoJSCCCode (ZMod 2) (ZMod 2) X Y (ZMod 2) K N :=
        { enc := fun _ _ ↦ x₀, dec := fun p ↦ p.2 }
      siJsccAvgDistortion pUS Wch hammingSymbolDist code = 0 := by
    intro K N x₀ code
    rw [siJsccAvgDistortion_eq_sum]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : siJsccJointLaw pUS Wch code z = 0
    · simp [hz]
    · rcases z with ⟨uK, sK, xN, yN, vK⟩
      have hv_eq : vK = sK := by
        by_contra hne
        apply hz
        rw [siJsccJointLaw_apply]
        simp only [code, mul_eq_zero, ite_eq_right_iff]
        exact Or.inr fun hvs ↦ absurd hvs hne
      subst hv_eq
      have hsum_k : (∑ i : Fin K, hammingSymbolDist (uK i) (vK i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi_ne : pUS (uK i, vK i) ≠ 0 := by
          intro hpi
          apply hz
          rw [siJsccJointLaw_apply]
          have hprod0 : (∏ j : Fin K, pUS (uK j, vK j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) hpi
          simp [hprod0]
        have hu_eq : uK i = vK i := by
          by_contra hne
          apply hi_ne
          have hadd : uK i + vK i ≠ (0 : ZMod 2) := zmodTwo_add_ne_zero_of_ne hne
          simp [pUS, PMF.pure_apply, hadd]
        simp [hu_eq]
      simp [hsum_k]
  have hach : ∀ ρ : ℝ, 0 ≤ ρ → IsAchievableSideInfoJSCCRatio pUS Wch hammingSymbolDist 0 ρ := by
    intro ρ hρ
    exact appendixC_theorem1_achievable pUS Wch hammingSymbolDist hfeas hρ
      (Or.inr ⟨hR0, infoCapacity_nonneg Wch⟩)
  exact ⟨hR0, hdiv0, hcode0, hach⟩

private lemma fin3_sum_eq (f : Fin 3 → ℝ) :
    (∑ u : Fin 3, f u) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three, add_assoc]

/-- **Finite-blocklength counterexample** (`Appendix.tex:214`): for a uniform ternary source
$U \sim \mathrm{Unif}(\mathrm{Fin}\,3)$ with trivial side information $S = ()$, Hamming
distortion $d(u, v) = \mathbf{1}[u \neq v]$, target distortion $D = 1/4$, and a noiseless binary
channel $X = Y = \mathrm{Bool}$ ($W = \mathrm{PMF.pure}$, $C = 1$), we have
$0 < R_{\mathrm{SI}}(1/4) < 1$ so $1 / 1 < C / R_{\mathrm{SI}}(1/4)$, yet every $(1, 1)$ code
incurs normalized expected distortion at least $1/3 > 1/4$. -/
theorem appendixC_finite_blocklength_counterexample :
    let pUS : PMF (Fin 3 × Unit) := PMF.uniformFintype (Fin 3 × Unit)
    let Wch : DiscreteChannel Bool Bool := PMF.pure
    let d : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
    infoCapacity Wch = 1 ∧
      0 < siRateDistortion pUS d (1 / 4) ∧
      siRateDistortion pUS d (1 / 4) < infoCapacity Wch ∧
      (1 : ℝ) / (1 : ℝ) < infoCapacity Wch / siRateDistortion pUS d (1 / 4) ∧
      ∀ code : SideInfoJSCCCode (Fin 3) Unit Bool Bool (Fin 3) 1 1,
        1 / 3 ≤ siJsccAvgDistortion pUS Wch d code ∧
          ¬ siJsccAvgDistortion pUS Wch d code ≤ 1 / 4 := by
  intro pUS Wch d
  have hlog2 := log_two_pos_appC
  have hcap : infoCapacity Wch = 1 := by
    refine le_antisymm ?_ ?_
    · calc infoCapacity Wch ≤ Real.logb 2 (Fintype.card Bool) := infoCapacity_le_logb_card_left Wch
        _ = 1 := by
            rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    · have hle := channelMutualInfo_le_infoCapacity (PMF.uniformFintype Bool) Wch
      have hmi : channelMutualInfo (PMF.uniformFintype Bool) Wch = 1 := by
        rw [channelMutualInfo_def]
        have hout : channelOutputPMF (PMF.uniformFintype Bool) Wch = PMF.uniformFintype Bool := by
          ext b
          rw [channelOutputPMF_apply_fintype]
          cases b <;> simp [Wch, PMF.uniformFintype_apply, PMF.pure_apply]
        have hHout : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
          have h1 := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
          simpa using h1
        have hHpure : ∀ b : Bool, pmfShannonEntropyReal (Wch b) = 0 := fun b ↦ by
          rw [pmfShannonEntropyReal_def]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hby : y = b
          · subst hby; simp [Wch, PMF.pure_apply]
          · simp [Wch, PMF.pure_apply, hby]
        rw [hout, hHout]
        simp [hHpure, div_self hlog2.ne']
      linarith
  have hd_nonneg : ∀ u v : Fin 3, 0 ≤ d u v := fun u v ↦ by
    dsimp [d]; split_ifs <;> norm_num
  have hfeas : (siRdFeasibleChannels pUS d (1 / 4)).Nonempty := by
    refine ⟨fun z ↦ PMF.pure z.1, ?_⟩
    rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
    have h0 : (∑ u : Fin 3, ∑ s : Unit, ∑ v : Fin 3,
        (pUS (u, s)).toReal * (PMF.pure u v).toReal * d u v) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp [d]
      · simp [PMF.pure_apply, Ne.symm huv]
    linarith
  have hR_pos : 0 < siRateDistortion pUS d (1 / 4) := by
    refine lt_of_le_of_ne (siRateDistortion_nonneg hfeas) ?_
    intro h0
    obtain ⟨g, hg⟩ := (siRateDistortion_eq_zero_iff pUS d (1 / 4) hfeas).mp h0.symm
    have hsum : (∑ u : Fin 3, ∑ s : Unit, (pUS (u, s)).toReal * d u (g s)) = 2 / 3 := by
      simp only [Fintype.sum_unique, fin3_sum_eq, pUS, PMF.uniformFintype_apply,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_unique, mul_one, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, d]
      have hv0 : g default = g () := rfl
      have hcases : g () = 0 ∨ g () = 1 ∨ g () = 2 := by
        have h : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        exact h (g ())
      rw [hv0]
      rcases hcases with h | h | h <;> rw [h] <;> norm_num
    linarith
  have hR_lt_one : siRateDistortion pUS d (1 / 4) < 1 := by
    let a : ℝ≥0 := ⟨5 / 8, by norm_num⟩
    let b : ℝ≥0 := ⟨3 / 8, by norm_num⟩
    have hab : a + b = 1 := Subtype.ext (by
      change (5 / 8 : ℝ) + 3 / 8 = 1
      norm_num)
    let W_test : DiscreteChannel (Fin 3 × Unit) (Fin 3) := fun z ↦
      (PMF.pure z.1).mix hab (PMF.uniformFintype (Fin 3))
    have hW_eval : ∀ (u v : Fin 3) (s : Unit),
        (W_test (u, s) v).toReal = if u = v then 3 / 4 else 1 / 8 := fun u v s ↦ by
      change ((PMF.pure u).mix hab (PMF.uniformFintype (Fin 3)) v).toReal =
        if u = v then 3 / 4 else 1 / 8
      rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul, PMF.pure_apply, PMF.uniformFintype_apply, Fintype.card_fin]
      have ha_tr : (a : ℝ≥0∞).toReal = 5 / 8 := by rw [ENNReal.coe_toReal]; rfl
      have hb_tr : (b : ℝ≥0∞).toReal = 3 / 8 := by rw [ENNReal.coe_toReal]; rfl
      rw [ha_tr, hb_tr]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        norm_num
      · have hvu : v ≠ u := Ne.symm huv
        simp only [huv, ↓reduceIte, hvu, ENNReal.toReal_zero, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        norm_num
    have hW_mem : W_test ∈ siRdFeasibleChannels pUS d (1 / 4) := by
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
      have hdist_eq : (∑ u : Fin 3, ∑ s : Unit, ∑ v : Fin 3,
          (pUS (u, s)).toReal * (W_test (u, s) v).toReal * d u v) = 1 / 4 := by
        simp only [Fintype.sum_unique, fin3_sum_eq, pUS, PMF.uniformFintype_apply,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_unique, mul_one, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        rw [hW_eval 0 0 default, hW_eval 0 1 default, hW_eval 0 2 default,
          hW_eval 1 0 default, hW_eval 1 1 default, hW_eval 1 2 default,
          hW_eval 2 0 default, hW_eval 2 1 default, hW_eval 2 2 default]
        dsimp [d]
        norm_num
      linarith
    refine (siRateDistortion_le_of_mem hW_mem).trans_lt ?_
    rw [siChannelMutualInfo_def, siChannelMutualInfoNat_def, Fintype.sum_unique]
    have hs_ne : siMarginal pUS () ≠ 0 := by
      intro h0
      have htr : (siMarginal pUS ()).toReal = 0 := by simp [h0]
      rw [toReal_siMarginal_apply_fintype, fin3_sum_eq] at htr
      simp only [pUS, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unique, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast] at htr
      norm_num at htr
    simp only [hs_ne, ne_eq, not_false_eq_true, ↓reduceDIte]
    have hmarg_one : (siMarginal pUS ()).toReal = 1 := by
      rw [toReal_siMarginal_apply_fintype, fin3_sum_eq]
      simp only [pUS, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unique, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      norm_num
    have hfib_unif : siFiberSourcePMF pUS () hs_ne = PMF.uniformFintype (Fin 3) := by
      ext u
      rw [siFiberSourcePMF_apply]
      have hmarg_enn : siMarginal pUS () = 1 := (ENNReal.toReal_eq_one_iff _).mp hmarg_one
      simp [hmarg_enn, pUS, PMF.uniformFintype_apply]
    have hunit : (default : Unit) = () := rfl
    rw [hunit, hmarg_one, one_mul, hfib_unif,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hout_unif : channelOutputPMF (PMF.uniformFintype (Fin 3)) (fun u ↦ W_test (u, ())) =
        PMF.uniformFintype (Fin 3) := by
      ext v
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ v) (PMF.apply_ne_top _ v),
        toReal_channelOutputPMF_apply, fin3_sum_eq]
      simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      rw [hW_eval 0 v (), hW_eval 1 v (), hW_eval 2 v ()]
      fin_cases v <;> norm_num
    have hHout : pmfShannonEntropyReal
        (channelOutputPMF (PMF.uniformFintype (Fin 3)) (fun u ↦ W_test (u, ()))) = Real.log 3 := by
      rw [hout_unif]
      have h1 := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 3))).mpr rfl
      simpa using h1
    have hHcond : ∀ u : Fin 3, pmfShannonEntropyReal (W_test (u, ())) =
        Real.negMulLog (3 / 4) + 2 * Real.negMulLog (1 / 8) := fun u ↦ by
      rw [pmfShannonEntropyReal_def, fin3_sum_eq, hW_eval u 0 (), hW_eval u 1 (), hW_eval u 2 ()]
      fin_cases u <;> simp <;> ring
    rw [hHout, fin3_sum_eq, hHcond 0, hHcond 1, hHcond 2]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hneg_eval :
        Real.log 3 - ((1 / 3 : ℝ) * (Real.negMulLog (3 / 4) + 2 * Real.negMulLog (1 / 8)) +
          (1 / 3 : ℝ) * (Real.negMulLog (3 / 4) + 2 * Real.negMulLog (1 / 8)) +
          (1 / 3 : ℝ) * (Real.negMulLog (3 / 4) + 2 * Real.negMulLog (1 / 8))) =
        (7 / 4 : ℝ) * Real.log 3 - (9 / 4 : ℝ) * Real.log 2 := by
      simp only [Real.negMulLog]
      have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4, Real.log_pow]; push_cast; ring
      have h18 : Real.log ((1 : ℝ) / 8) = -3 * Real.log 2 := by
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
        have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
        rw [h8, Real.log_pow]; push_cast; ring
      rw [h34, h18]
      ring
    norm_num at hneg_eval ⊢
    rw [hneg_eval, div_lt_one hlog2]
    have hpow_lt : Real.log ((3 : ℝ) ^ 7) < Real.log ((2 : ℝ) ^ 13) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow_lt
    push_cast at hpow_lt
    linarith
  have hR_lt_C : siRateDistortion pUS d (1 / 4) < infoCapacity Wch := by
    rw [hcap]; exact hR_lt_one
  have hratio_lt : (1 : ℝ) / (1 : ℝ) < infoCapacity Wch / siRateDistortion pUS d (1 / 4) := by
    rw [div_one, lt_div_iff₀ hR_pos, one_mul]
    exact hR_lt_C
  have hcode_lower : ∀ code : SideInfoJSCCCode (Fin 3) Unit Bool Bool (Fin 3) 1 1,
      1 / 3 ≤ siJsccAvgDistortion pUS Wch d code ∧
        ¬ siJsccAvgDistortion pUS Wch d code ≤ 1 / 4 := by
    intro code
    let decBool : Bool → Fin 3 := fun b ↦ code.dec (fun _ ↦ b, fun _ ↦ ()) 0
    have hex : ∃ u₀ : Fin 3, u₀ ≠ decBool false ∧ u₀ ≠ decBool true := by
      have hall : ∀ a b : Fin 3, ∃ u₀ : Fin 3, u₀ ≠ a ∧ u₀ ≠ b := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      exact hall (decBool false) (decBool true)
    obtain ⟨u₀, hu₀_f, hu₀_t⟩ := hex
    let zOf : Fin 3 → (Fin 1 → Fin 3) × (Fin 1 → Unit) × (Fin 1 → Bool) ×
        (Fin 1 → Bool) × (Fin 1 → Fin 3) := fun u ↦
      let uK : Fin 1 → Fin 3 := fun _ ↦ u
      let sK : Fin 1 → Unit := fun _ ↦ ()
      let xN : Fin 1 → Bool := code.enc (uK, sK)
      (uK, sK, xN, xN, code.dec (xN, sK))
    have hprob_zOf : ∀ u : Fin 3, (siJsccJointLaw pUS Wch code (zOf u)).toReal = 1 / 3 := fun u ↦ by
      rw [siJsccJointLaw_apply]
      simp [pUS, Wch, PMF.uniformFintype_apply, PMF.pure_apply]
    have hd_u₀ : d u₀ ((zOf u₀).2.2.2.2 0) = 1 := by
      have hx_eq : code.enc (fun _ ↦ u₀, fun _ ↦ ()) =
          fun _ ↦ code.enc (fun _ ↦ u₀, fun _ ↦ ()) 0 := by
        ext i; fin_cases i; rfl
      have hv_eq : (zOf u₀).2.2.2.2 0 = decBool (code.enc (fun _ ↦ u₀, fun _ ↦ ()) 0) := by
        dsimp [zOf, decBool]
        rw [hx_eq]
      rw [hv_eq]
      have hne : u₀ ≠ decBool (code.enc (fun _ ↦ u₀, fun _ ↦ ()) 0) := by
        cases h : code.enc (fun _ ↦ u₀, fun _ ↦ ()) 0
        · exact hu₀_f
        · exact hu₀_t
      simp [d, hne]
    have hdist_ge : 1 / 3 ≤ siJsccAvgDistortion pUS Wch d code := by
      rw [siJsccAvgDistortion_eq_sum]
      have hterm_nn : ∀ z, 0 ≤ ((siJsccJointLaw pUS Wch code) z).toReal *
          ((∑ i : Fin 1, d (z.1 i) (z.2.2.2.2 i)) / ((1 : ℕ) : ℝ)) := fun z ↦ by
        simp only [Fin.sum_univ_one, Nat.cast_one, div_one]
        exact mul_nonneg ENNReal.toReal_nonneg (hd_nonneg _ _)
      calc (1 / 3 : ℝ)
          = ((siJsccJointLaw pUS Wch code) (zOf u₀)).toReal *
              ((∑ i : Fin 1, d ((zOf u₀).1 i) ((zOf u₀).2.2.2.2 i)) / ((1 : ℕ) : ℝ)) := by
            simp only [Fin.sum_univ_one, Nat.cast_one, div_one, hprob_zOf u₀]
            change (1 / 3 : ℝ) = (1 / 3 : ℝ) * d u₀ ((zOf u₀).2.2.2.2 0)
            rw [hd_u₀, mul_one]
        _ ≤ ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
              ((∑ i : Fin 1, d (z.1 i) (z.2.2.2.2 i)) / ((1 : ℕ) : ℝ)) :=
            Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ (zOf u₀))
    exact ⟨hdist_ge, by linarith⟩
  exact ⟨hcap, hR_pos, hR_lt_C, hratio_lt, hcode_lower⟩

/-- **Infeasible-distortion counterexample** (`Appendix.tex:214`): when `siRdFeasibleChannels pUS d
D` is empty (here `D = -1` under nonnegative Hamming distortion), `siRateDistortion pUS d (-1)`
totalizes to `sInf ∅ = 0 ≤ C`, yet no code can achieve distortion `≤ -1 + 1/2`, demonstrating why
the feasibility hypothesis `hfeas` is necessary in Theorem 1. -/
theorem appendixC_infeasible_distortion_counterexample :
    let pUS : PMF (ZMod 2 × Unit) := PMF.uniformFintype (ZMod 2 × Unit)
    let Wch : DiscreteChannel Bool Bool := PMF.pure
    siRdFeasibleChannels pUS hammingSymbolDist (-1) = ∅ ∧
      siRateDistortion pUS hammingSymbolDist (-1) = 0 ∧
      (∀ ρ : ℝ, ρ * siRateDistortion pUS hammingSymbolDist (-1) ≤ infoCapacity Wch) ∧
      (∀ ρ : ℝ, ¬ IsAchievableSideInfoJSCCRatio pUS Wch hammingSymbolDist (-1) ρ) := by
  intro pUS Wch
  have hemp : siRdFeasibleChannels pUS hammingSymbolDist (-1) = ∅ := by
    ext W
    simp only [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def, Set.mem_empty_iff_false,
      iff_false, not_le]
    have hnn : 0 ≤ ∑ u : ZMod 2, ∑ s : Unit, ∑ v : ZMod 2,
        (pUS (u, s)).toReal * (W (u, s) v).toReal * hammingSymbolDist u v :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (hammingSymbolDist_nonneg u v)
    linarith
  have hR0 : siRateDistortion pUS hammingSymbolDist (-1) = 0 := by
    rw [siRateDistortion_def, hemp, Set.image_empty, Real.sInf_empty]
  refine ⟨hemp, hR0, fun ρ ↦ ?_, fun ρ hach ↦ ?_⟩
  · rw [hR0, mul_zero]
    exact infoCapacity_nonneg Wch
  · obtain ⟨K, N, code, hK, -, -, hdist⟩ := hach (1 / 2) (by norm_num)
    have hdist_nn : 0 ≤ siJsccAvgDistortion pUS Wch hammingSymbolDist code := by
      rw [siJsccAvgDistortion_eq_sum]
      refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hammingSymbolDist_nonneg _ _)
        (Nat.cast_nonneg K)
    linarith

/-- **Zero-capacity boundary counterexample** (`Appendix.tex:214`): for a uniform binary source
with trivial side information, Hamming distortion at `D = 0`, and a zero-capacity channel
(`Unit → PMF Unit`, `C = 0`), we have `0 < R_SI(0)` and `0 * R_SI(0) = C`, yet `ρ = 0` is not
operationally achievable at `D = 0`, demonstrating why the `ρ = 0, C = 0` boundary is excluded in
`appendixC_theorem1_iff`. -/
theorem appendixC_zero_capacity_boundary_counterexample :
    let pUS : PMF (ZMod 2 × Unit) := PMF.uniformFintype (ZMod 2 × Unit)
    let Wch : DiscreteChannel Unit Unit := fun _ ↦ PMF.pure ()
    infoCapacity Wch = 0 ∧
      0 < siRateDistortion pUS hammingSymbolDist 0 ∧
      (0 : ℝ) * siRateDistortion pUS hammingSymbolDist 0 = infoCapacity Wch ∧
      ¬ IsAchievableSideInfoJSCCRatio pUS Wch hammingSymbolDist 0 0 := by
  intro pUS Wch
  have hcap : infoCapacity Wch = 0 := by
    refine le_antisymm ?_ (infoCapacity_nonneg Wch)
    calc infoCapacity Wch ≤ Real.logb 2 (Fintype.card Unit) := infoCapacity_le_logb_card_left Wch
      _ = 0 := by simp
  have hfeas0 : (siRdFeasibleChannels pUS hammingSymbolDist 0).Nonempty := by
    refine ⟨fun z ↦ PMF.pure z.1, ?_⟩
    rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
    have h0 : (∑ u : ZMod 2, ∑ s : Unit, ∑ v : ZMod 2,
        (pUS (u, s)).toReal * (PMF.pure u v).toReal * hammingSymbolDist u v) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [PMF.pure_apply, Ne.symm huv]
    linarith
  have hfeasq : (siRdFeasibleChannels pUS hammingSymbolDist (1 / 4)).Nonempty := by
    obtain ⟨W, hW⟩ := hfeas0
    exact ⟨W, mem_siRdFeasibleChannels_iff.mpr
      (le_trans (mem_siRdFeasibleChannels_iff.mp hW) (by norm_num))⟩
  have hRq_pos : 0 < siRateDistortion pUS hammingSymbolDist (1 / 4) := by
    refine lt_of_le_of_ne (siRateDistortion_nonneg hfeasq) ?_
    intro h0
    obtain ⟨g, hg⟩ := (siRateDistortion_eq_zero_iff pUS hammingSymbolDist (1 / 4) hfeasq).mp h0.symm
    have hsum : (∑ u : ZMod 2, ∑ s : Unit,
        (pUS (u, s)).toReal * hammingSymbolDist u (g s)) = 1 / 2 := by
      simp only [Fintype.sum_unique]
      have hz01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hz01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      have hc : Fintype.card (ZMod 2 × Unit) = 2 := by decide
      simp only [pUS, PMF.uniformFintype_apply, hc, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, hammingSymbolDist]
      have hcases : g default = 0 ∨ g default = 1 := zmodTwo_eq_zero_or_one_appC (g default)
      rcases hcases with h | h <;> rw [h] <;> norm_num
    linarith
  have hR0_pos : 0 < siRateDistortion pUS hammingSymbolDist 0 :=
    lt_of_lt_of_le hRq_pos (siRateDistortion_anti pUS hammingSymbolDist hfeas0 (by norm_num))
  refine ⟨hcap, hR0_pos, by rw [zero_mul, hcap], fun hach ↦ ?_⟩
  obtain ⟨K, N, code, hK, -, -, hdist⟩ := hach (1 / 4) (by norm_num)
  have hconv := appendixC_theorem1_converse_nonasymptotic pUS Wch hammingSymbolDist hK code
    (by linarith : siJsccAvgDistortion pUS Wch hammingSymbolDist code ≤ 1 / 4)
  rw [hcap, mul_zero] at hconv
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  linarith [mul_pos hK_pos hRq_pos]

end Papers.arxiv_2302_10170

end
