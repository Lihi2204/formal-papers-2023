module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04657.ContractiveIterations

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Moment Bounds and Strong Law of Large Numbers Criteria (`Remark 2`)

This module formalizes the moment estimates and strong law of large numbers (SLLN) criteria of
Section 2 (`Remark 2`) in Györfi, Lovas, and Rásonyi, *On the strong
stability of ergodic iterations* (`arXiv:2304.04657`) under standard Lean axioms (see
`Papers.arxiv_2304_04657.ContractivePerpetuity` for `Remark 3`):

- Fatou and telescoping $L^1$ bound (`lintegral_enorm_contractiveLimit_le_tsum`,
  `integrable_contractiveLimit_of_tsum_lintegral_ne_top`) controlling $\mathbb{E}[\|V^*\|]$ and
  establishing `SatisfiesSLLN`.
- Truquet's comparison (`ennrealLog_contraction_of_lintegral_lt_one`), proving that
  $\mathbb{E}[\|F_k \circ \dots \circ F_1\|] < 1$ implies logarithmic contraction `\eqref{Cont}`.
- Bounded-kick SLLN under long-run moment contraction `\eqref{eq:longrun}`
  (`satisfiesSLLN_of_longRunMomentContraction_ennreal`,
  `satisfiesSLLN_of_longRunMomentContraction`).
- Multi-step Hölder inequality $\mathbb{E}[\|F_k \circ \dots \circ F_1\|] \le
  \mathbb{E}[\|F_1\|^k]$ (`lintegral_lipSeminorm_iterSteps_le_pow`,
  `integral_lipSeminorm_iterSteps_le_pow`), bounded-kick geometric-series SLLN
  (`satisfiesSLLN_of_lipSeminorm_lt_one_geometric`), and the sharp counterexample to the omitted
  $k = 0$ term (`remark2_omitted_k0_counterexample`).
- Independent and identically distributed one-step contraction criterion $\mathbb{E}[\|F_1\|] < 1$
  (`satisfiesSLLN_of_iid_lipSeminorm_lt_one`).

## Main declarations

- `Papers.arxiv_2304_04657.lintegral_enorm_contractiveLimit_le_tsum`,
  `Papers.arxiv_2304_04657.integrable_contractiveLimit_of_tsum_lintegral_ne_top`.
- `Papers.arxiv_2304_04657.ennrealLog_contraction_of_lintegral_lt_one`,
  `Papers.arxiv_2304_04657.satisfiesSLLN_of_longRunMomentContraction_ennreal`,
  `Papers.arxiv_2304_04657.satisfiesSLLN_of_longRunMomentContraction`.
- `Papers.arxiv_2304_04657.lintegral_lipSeminorm_iterSteps_le_pow`,
  `Papers.arxiv_2304_04657.integral_lipSeminorm_iterSteps_le_pow`,
  `Papers.arxiv_2304_04657.satisfiesSLLN_of_lipSeminorm_lt_one_geometric`,
  `Papers.arxiv_2304_04657.remark2_omitted_k0_counterexample`,
  `Papers.arxiv_2304_04657.satisfiesSLLN_of_iid_lipSeminorm_lt_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 2,
`Remark 2` (`\label{eq:longrun}`, lines 410–449).

## Formalization Notes

In `Remark 2` (lines 437–439), passing from $\sum_{k=0}^\infty$ (line 422) to
$\sum_{k=1}^\infty \|F_1\|^k = \|F_1\| / (1 - \|F_1\|)$ omits the $k = 0$ term $1$ (see
`remark2_omitted_k0_counterexample`, where $F(x, b) \equiv e_0$ gives $\|V^*\| = 1$ while
$\|F_1\| = 0$); the sharp quantitative bound in
`satisfiesSLLN_of_lipSeminorm_lt_one_geometric` is
$\mathbb{E}[\|V^*\|] \le C (1 + \mathbb{E}[\|F_1\| / (1 - \|F_1\|)])$. See
`README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section Remark2MomentBounds

private lemma enorm_negIter_le_sum_edist {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (n : ℕ) (ω : Ω) :
    ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ ≤
      ∑ k ∈ Finset.range n,
        edist (negIter F Z (-(k : ℤ)) 0 0 ω) (negIter F Z (-(k : ℤ) - 1) 0 0 ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hidx : -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by omega
    rw [hidx, ← ofReal_norm, ← dist_zero_left, ← edist_dist]
    refine (edist_triangle 0 (negIter F Z (-(n : ℤ)) 0 0 ω)
      (negIter F Z (-(n : ℤ) - 1) 0 0 ω)).trans ?_
    rw [edist_dist, dist_zero_left, ofReal_norm]
    exact add_le_add_left ih _

private lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) :
    ∀ N : ℕ, ∑ i ∈ Finset.range N, f i + ∑' i : ℕ, f (i + N) = ∑' i : ℕ, f i
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, add_assoc, ← ennreal_sum_add_tsum_nat_add f N]
    congr 1
    have h0 := (tsum_eq_zero_add' (f := fun i ↦ f (i + N)) CompleteLattice.summable).symm
    simpa only [zero_add, add_assoc, add_comm 1 N] using h0

private lemma lintegral_comp_twoSidedProcessShift {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) {φ : (ℤ → α) → ℝ≥0∞} (hφ : Measurable φ) (m : ℤ) :
    ∫⁻ ω, φ (twoSidedProcessShift Z m ω) ∂μ = ∫⁻ z, φ z ∂(twoSidedPathLaw μ Z) := by
  let W : ℤ → Ω → α := fun j ↦ (hZ.aemeasurable (j + m)).mk (Z (j + m))
  have hW_meas : Measurable (fun ω j ↦ W j ω) :=
    Measurable.of_eval fun j ↦ (hZ.aemeasurable (j + m)).measurable_mk
  have hZW : twoSidedProcessShift Z m =ᵐ[μ] (fun ω j ↦ W j ω) :=
    (ae_all_iff.mpr fun j ↦ (hZ.aemeasurable (j + m)).ae_eq_mk).mono fun _ h ↦ funext h
  have hmap : μ.map (fun ω j ↦ W j ω) = twoSidedPathLaw μ Z :=
    (Measure.map_congr hZW.symm).trans (hZ.map_twoSidedProcessShift_eq m)
  have hcongr : (fun ω ↦ φ (twoSidedProcessShift Z m ω)) =ᵐ[μ] fun ω ↦ φ (fun j ↦ W j ω) :=
    hZW.mono fun _ h ↦ congrArg φ h
  rw [lintegral_congr_ae hcongr, ← lintegral_map hφ hW_meas, hmap]

private lemma aemeasurable_lipSeminorm_iterSteps {Ω E α : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hZ_meas : ∀ i : ℤ, AEMeasurable (Z i) μ) (m : ℤ) (k : ℕ) :
    AEMeasurable (fun ω ↦ lipSeminorm (iterSteps F Z m k ω)) μ := by
  let W : ℤ → Ω → α := fun j ↦ (hZ_meas (j + m)).mk (Z (j + m))
  have hW_path : Measurable (fun ω j ↦ W j ω) :=
    Measurable.of_eval fun j ↦ (hZ_meas (j + m)).measurable_mk
  have hφ : Measurable (fun z : ℤ → α ↦ lipSeminorm (iterSteps F (fun i x ↦ x i) 0 k z)) :=
    measurable_lipSeminorm (fun z ↦ continuous_iterSteps hF_cont (fun i x ↦ x i) 0 k z)
      (fun x ↦ measurable_iterSteps hF_meas (fun i ↦ measurable_pi_apply i) 0 k x)
  refine (hφ.comp hW_path).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun j ↦ (hZ_meas (j + m)).ae_eq_mk] with ω hω
  have hit : ∀ r : ℕ, iterSteps F (fun i (x : ℤ → α) ↦ x i) 0 r (fun j ↦ W j ω) =
      iterSteps F Z m r ω := fun r ↦ by
    ext v; induction r with
    | zero => simp
    | succ r ih =>
      rw [iterSteps_succ, iterSteps_succ, ih]
      have hj := hω ((r : ℤ) + 1)
      have hidx_eq : (r : ℤ) + 1 + m = m + (r : ℤ) + 1 := by omega
      dsimp only [W]
      rw [zero_add, ← hj, hidx_eq]
  dsimp only [Function.comp_apply]
  rw [hit k]

private lemma lintegral_lipSeminorm_iterSteps_eq {Ω E α : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z) (m : ℤ) (k : ℕ) :
    ∫⁻ ω, lipSeminorm (iterSteps F Z m k ω) ∂μ = ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ := by
  let φ : (ℤ → α) → ℝ≥0∞ := fun z ↦ lipSeminorm (iterSteps F (fun i x ↦ x i) 0 k z)
  have hφ : Measurable φ :=
    measurable_lipSeminorm (fun z ↦ continuous_iterSteps hF_cont (fun i x ↦ x i) 0 k z)
      (fun x ↦ measurable_iterSteps hF_meas (fun i ↦ measurable_pi_apply i) 0 k x)
  have heq : ∀ r : ℤ, ∀ ω : Ω, lipSeminorm (iterSteps F Z r k ω) =
      φ (twoSidedProcessShift Z r ω) := fun r ω ↦ by
    dsimp [φ]
    have hit : ∀ n : ℕ, iterSteps F (fun i (x : ℤ → α) ↦ x i) 0 n (twoSidedProcessShift Z r ω) =
        iterSteps F Z r n ω := fun n ↦ by
      ext v; induction n with
      | zero => simp
      | succ n ih =>
        rw [iterSteps_succ, iterSteps_succ, ih, twoSidedProcessShift_apply]
        congr 2; omega
    rw [hit k]
  simp_rw [heq]
  rw [lintegral_comp_twoSidedProcessShift hZ hφ m, lintegral_comp_twoSidedProcessShift hZ hφ 0]

/-- Fatou and telescoping `lintegral` bound on `‖contractiveLimit F Z ω‖ₑ`: whenever
`negIter F Z (-n) 0 0 ω` converges `μ`-almost surely to `contractiveLimit F Z ω`,
$\int^- \|V^*\|_e\,d\mu \le \sum_{k=0}^\infty \int^- \|F_0 \circ \dots \circ F_{-k+1}\| \cdot
\|F(0, Z_{-k})\|_e\,d\mu$. -/
theorem lintegral_enorm_contractiveLimit_le_tsum {Ω E α : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hZ_meas : ∀ i : ℤ, AEMeasurable (Z i) μ)
    (htend : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ negIter F Z (-(n : ℤ)) 0 0 ω) atTop (𝓝 (contractiveLimit F Z ω))) :
    ∫⁻ ω, ‖contractiveLimit F Z ω‖ₑ ∂μ ≤
      ∑' k : ℕ, ∫⁻ ω,
        lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ := by
  let g : ℕ → Ω → ℝ≥0∞ :=
    fun k ω ↦ lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ
  have hg_meas : ∀ k : ℕ, AEMeasurable (g k) μ := fun k ↦
    (aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont hZ_meas (-(k : ℤ)) k).mul
      ((hF_meas.comp_aemeasurable (aemeasurable_const.prodMk (hZ_meas (-(k : ℤ))))).eNorm)
  have hu_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ) μ := fun n ↦ by
    have hle : -(n : ℤ) ≤ 0 := by omega
    have heq : (fun ω ↦ ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ) =
        fun ω ↦ ‖iterSteps F Z (-(n : ℤ)) n ω 0‖ₑ := funext fun ω ↦ by simp [negIter_def, hle]
    rw [heq]; exact (aemeasurable_iterSteps hF_meas hZ_meas (-(n : ℤ)) n 0).eNorm
  have hae_liminf : (fun ω ↦ ‖contractiveLimit F Z ω‖ₑ) =ᵐ[μ]
      fun ω ↦ liminf (fun n : ℕ ↦ ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ) atTop := by
    filter_upwards [htend] with ω hω
    exact (continuous_eNorm.tendsto _ |>.comp hω).liminf_eq.symm
  rw [lintegral_congr_ae hae_liminf]
  refine (lintegral_liminf_le' hu_meas).trans ?_
  have hle_n : ∀ n : ℕ, (∫⁻ ω, ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ ∂μ) ≤
      ∑' k : ℕ, ∫⁻ ω, g k ω ∂μ := fun n ↦ by
    have hpw : ∀ ω : Ω, ‖negIter F Z (-(n : ℤ)) 0 0 ω‖ₑ ≤ ∑' k : ℕ, g k ω := fun ω ↦
      (enorm_negIter_le_sum_edist F Z n ω).trans
        ((Finset.sum_le_sum fun k _ ↦ edist_negIter_sub_one_le F Z k ω).trans
          (sum_le_tsum (Finset.range n)))
    exact (lintegral_mono hpw).trans_eq (lintegral_tsum hg_meas)
  refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
  obtain ⟨n, hn⟩ := eventually_atTop.mp hb
  exact (hn n le_rfl).trans (hle_n n)

/-- General telescoping $L^1$ bound and strong law of large numbers: under the hypotheses of
`isStronglyStable_of_longRunContraction`, finiteness of
$\sum_{k=0}^\infty \int^- \|F_0 \circ \dots \circ F_{-k+1}\| \cdot \|F(0, Z_{-k})\|_e\,d\mu$
yields `Integrable (contractiveLimit F Z) μ`, the explicit series norm bound, and
`SatisfiesSLLN F Z μ`. -/
theorem integrable_contractiveLimit_of_tsum_lintegral_ne_top
    {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ)
    (htsum : (∑' k : ℕ, ∫⁻ ω,
        lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≠ ⊤) :
    Integrable (contractiveLimit F Z) μ ∧
    ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ≤
      ∑' k : ℕ, (∫⁻ ω,
        lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ).toReal ∧
    SatisfiesSLLN F Z μ := by
  obtain ⟨_, _, htend⟩ := ae_summable_and_tendsto_contractiveLimit hZ hF_meas hF_cont hF0_posLog
    hlip_ne_top hlip_posLog hn₀ hCont
  obtain ⟨hErg, hConv⟩ := ae_tendsto_forwardIterRand_contractiveLimit hZ hF_meas hF_cont
    hF0_posLog hlip_ne_top hlip_posLog hn₀ hCont
  have hle := lintegral_enorm_contractiveLimit_le_tsum hF_meas hF_cont
    (fun i ↦ hZ.aemeasurable i) htend
  have hV_ae : AEMeasurable (contractiveLimit F Z) μ := by simpa using hErg.aemeasurable 0
  have hInt : Integrable (contractiveLimit F Z) μ :=
    ⟨hV_ae.aestronglyMeasurable, lt_of_le_of_lt hle htsum.lt_top⟩
  let gInt : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ
  have hterm_nt : ∀ k : ℕ, gInt k ≠ ⊤ :=
    fun k ↦ ne_top_of_le_ne_top htsum (le_tsum gInt k)
  have hnorm_le : ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ≤ ∑' k : ℕ, (gInt k).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hV_ae.aestronglyMeasurable,
      ← ENNReal.tsum_toReal_eq hterm_nt]
    exact ENNReal.toReal_mono htsum hle
  exact ⟨hInt, hnorm_le, satisfiesSLLN_of_witness_integrable hErg (fun V _ ↦ hConv V) hInt⟩

/-- If a nonnegative extended-real random variable `S` on a probability space satisfies
`∫⁻ ω, S ω ∂μ < 1`, then `S` satisfies strict logarithmic contraction
`(∫⁻ ω, ENNReal.ofReal (max (ennrealLog (S ω)).toReal 0) ∂μ) <
∫⁻ ω, (-ennrealLog (S ω)).toENNReal ∂μ`. -/
theorem ennrealLog_contraction_of_lintegral_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ≥0∞} (hS_meas : AEMeasurable S μ)
    (hS_lt : ∫⁻ ω, S ω ∂μ < 1) :
    (∫⁻ ω, ENNReal.ofReal (max (ennrealLog (S ω)).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (S ω)).toENNReal ∂μ := by
  have hS_nt : ∀ᵐ ω ∂μ, S ω ≠ ⊤ :=
    (ae_lt_top' hS_meas (hS_lt.trans_le le_top).ne).mono fun _ h ↦ h.ne
  let fPos : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (max (ennrealLog (S ω)).toReal 0)
  let fNeg : Ω → ℝ≥0∞ := fun ω ↦ (-ennrealLog (S ω)).toENNReal
  have hfPos_meas : AEMeasurable fPos μ :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_ennrealLog.ereal_toReal).max measurable_const)).comp_aemeasurable hS_meas
  have hpw_le : ∀ᵐ ω ∂μ, fPos ω ≤ S ω := by
    filter_upwards [hS_nt] with ω hnt
    dsimp [fPos]
    rcases eq_or_ne (S ω) 0 with h0 | hpos
    · simp [h0]
    · have ht : 0 < (S ω).toReal := ENNReal.toReal_pos hpos hnt
      rw [ennrealLog_of_ne_top hnt, MeasureTheory.erealLog_of_pos ht, EReal.toReal_coe]
      conv_rhs => rw [← ENNReal.ofReal_toReal hnt]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ht.le)
      exact (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  have hfPos_lt_one : ∫⁻ ω, fPos ω ∂μ < 1 := (lintegral_mono_ae hpw_le).trans_lt hS_lt
  rcases eq_top_or_lt_top (∫⁻ ω, fNeg ω ∂μ) with htop | hNeg_lt
  · exact (hfPos_lt_one.trans_le le_top).trans_eq htop.symm
  · have hpw_add : ∀ᵐ ω ∂μ, fPos ω + 1 ≤ S ω + fNeg ω := by
      filter_upwards [hS_nt] with ω hnt
      dsimp [fPos, fNeg]
      rcases eq_or_ne (S ω) 0 with h0 | hpos
      · simp [h0]
      · have ht : 0 < (S ω).toReal := ENNReal.toReal_pos hpos hnt
        rw [ennrealLog_of_ne_top hnt, MeasureTheory.erealLog_of_pos ht, EReal.toReal_coe,
          ← EReal.coe_neg, EReal.real_coe_toENNReal]
        conv_rhs => enter [1]; rw [← ENNReal.ofReal_toReal hnt]
        have hneg_eq : ENNReal.ofReal (-(Real.log (S ω).toReal)) =
            ENNReal.ofReal (max (-(Real.log (S ω).toReal)) 0) := by
          simp [ENNReal.ofReal_max]
        rw [hneg_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (le_max_right _ _) zero_le_one,
          ← ENNReal.ofReal_add ht.le (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hid := max_zero_sub_max_neg_zero_eq_self (Real.log (S ω).toReal)
        have hlog := Real.log_le_sub_one_of_pos ht
        linarith
    have hadd_le : (∫⁻ ω, fPos ω ∂μ) + 1 ≤ (∫⁻ ω, S ω ∂μ) + ∫⁻ ω, fNeg ω ∂μ := by
      have h1 : (∫⁻ ω, fPos ω ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ = ∫⁻ ω, (fPos ω + 1) ∂μ :=
        (lintegral_add_left' hfPos_meas _).symm
      have h2 : ∫⁻ ω, (S ω + fNeg ω) ∂μ = (∫⁻ ω, S ω ∂μ) + ∫⁻ ω, fNeg ω ∂μ :=
        lintegral_add_left' hS_meas _
      have hu : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ = 1 := by simp
      rw [← hu, h1, ← h2]
      exact lintegral_mono_ae hpw_add
    have hstrict : (∫⁻ ω, S ω ∂μ) + ∫⁻ ω, fNeg ω ∂μ < (∫⁻ ω, fNeg ω ∂μ) + 1 := by
      rw [add_comm _ 1]
      exact ENNReal.add_lt_add_right hNeg_lt.ne hS_lt
    exact (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).mp (hadd_le.trans_lt hstrict)

private lemma posLog_integrable_of_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → ℝ≥0∞} (hS_meas : AEMeasurable S μ)
    (hS_nt : ∫⁻ ω, S ω ∂μ ≠ ⊤) :
    (∀ᵐ ω ∂μ, S ω ≠ ⊤) ∧ Integrable (fun ω ↦ Real.posLog (S ω).toReal) μ := by
  have hae : ∀ᵐ ω ∂μ, S ω ≠ ⊤ := (ae_lt_top' hS_meas hS_nt).mono fun _ h ↦ h.ne
  refine ⟨hae, (Real.continuous_posLog.measurable.comp ENNReal.measurable_toReal
      |>.comp_aemeasurable hS_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hS_nt.lt_top
  filter_upwards [hae] with ω hω
  conv_rhs => rw [← ENNReal.ofReal_toReal hω]
  refine ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg ?_)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := S ω)) with h0 | hpos
  · rw [← h0]; simp
  · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

/-- Bounded-kick strong law of large numbers under extended-real long-run moment contraction
`limsup_{k → ∞} (∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ) ^ (1 / k) < 1`: implies logarithmic
contraction automatically and yields `Integrable (contractiveLimit F Z) μ` and
`SatisfiesSLLN F Z μ`. -/
theorem satisfiesSLLN_of_longRunMomentContraction_ennreal
    {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    {C : ℝ} (hF0_le : ∀ z : α, ‖F 0 z‖ ≤ C)
    (hlip_fin : ∀ k : ℕ, ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ ≠ ⊤)
    (h_longrun :
      limsup (fun k : ℕ ↦ (∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ) ^ ((k : ℝ)⁻¹)) atTop <
        1) :
    Integrable (contractiveLimit F Z) μ ∧ SatisfiesSLLN F Z μ := by
  have hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ := by
    refine Integrable.of_bound
      ((Real.continuous_posLog.measurable.comp_aemeasurable
        ((hF_meas.comp_aemeasurable (aemeasurable_const.prodMk (hZ.aemeasurable 1))).norm)
        ).aestronglyMeasurable)
      C (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine (max_le (norm_nonneg _) ?_).trans (hF0_le (Z 1 ω))
    rcases eq_or_lt_of_le (norm_nonneg (F 0 (Z 1 ω))) with h0 | hp
    · rw [← h0]; simp
    · exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have h1_eq : (fun ω ↦ lipSeminorm (fun x ↦ F x (Z 1 ω))) =
      fun ω ↦ lipSeminorm (iterSteps F Z 0 1 ω) :=
    funext fun ω ↦ congrArg lipSeminorm (funext fun v ↦ (iterSteps_one F Z 0 ω v).symm)
  have h1_meas : AEMeasurable (fun ω ↦ lipSeminorm (fun x ↦ F x (Z 1 ω))) μ := by
    rw [h1_eq]
    exact aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont (fun i ↦ hZ.aemeasurable i) 0 1
  obtain ⟨hlip_ne_top, hlip_posLog⟩ :=
    posLog_integrable_of_lintegral_ne_top h1_meas (by rw [h1_eq]; exact hlip_fin 1)
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between h_longrun
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr_gt)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hr_le : ∀ k : ℕ, N ≤ k → ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ ≤ r ^ k :=
    fun k hk ↦ by
      have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (hN1.trans hk)
      have hlt := hN₀ k ((le_max_left N₀ 1).trans hk)
      have hpow := ENNReal.rpow_le_rpow hlt.le hk0.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hk0.ne', ENNReal.rpow_one, ENNReal.rpow_natCast]
        at hpow
  have hN_lt_one : ∫⁻ ω, lipSeminorm (iterSteps F Z 0 N ω) ∂μ < 1 :=
    (hr_le N le_rfl).trans_lt (pow_lt_one₀ bot_le hr_lt (Nat.pos_iff_ne_zero.mp hN1))
  have hCont := ennrealLog_contraction_of_lintegral_lt_one
    (aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont (fun i ↦ hZ.aemeasurable i) 0 N) hN_lt_one
  have htsum : (∑' k : ℕ, ∫⁻ ω,
      lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≠ ⊤ := by
    let a : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ
    have hbound : ∀ k : ℕ,
        (∫⁻ ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≤
          ENNReal.ofReal C * a k := fun k ↦ by
      have hpw : ∀ ω : Ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ≤
          ENNReal.ofReal C * lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) := fun ω ↦ by
        rw [mul_comm, ← ofReal_norm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hF0_le _)) bot_le
      refine (lintegral_mono hpw).trans_eq ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lipSeminorm_iterSteps_eq hZ.isTwoSidedStationaryProcess hF_meas hF_cont]
    have ha_sum : (∑' k : ℕ, a k) ≠ ⊤ := by
      rw [← ennreal_sum_add_tsum_nat_add a N]
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · exact ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ (hlip_fin k).lt_top)
      · refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦ hr_le (k + N) (Nat.le_add_left N k))
        simp only [pow_add, ENNReal.tsum_mul_right]
        exact ENNReal.mul_ne_top ((ENNReal.tsum_geometric r) ▸
          ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr_lt).ne')
          (ENNReal.pow_ne_top (hr_lt.trans_le le_top).ne)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) ha_sum) ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hbound
  obtain ⟨hInt, _, hSLLN⟩ := integrable_contractiveLimit_of_tsum_lintegral_ne_top
    hZ hF_meas hF_cont hF0_posLog hlip_ne_top hlip_posLog hN1 hCont htsum
  exact ⟨hInt, hSLLN⟩

/-- Real Bochner-integral formulation of `satisfiesSLLN_of_longRunMomentContraction_ennreal` when
each `(lipSeminorm (iterSteps F Z 0 k ω)).toReal` is integrable and
`limsup_{k → ∞} (∫ (lipSeminorm (iterSteps F Z 0 k ω)).toReal) ^ (1 / k) < 1`. -/
theorem satisfiesSLLN_of_longRunMomentContraction
    {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    {C : ℝ} (hF0_le : ∀ z : α, ‖F 0 z‖ ≤ C)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_int : ∀ k : ℕ, Integrable (fun ω ↦ (lipSeminorm (iterSteps F Z 0 k ω)).toReal) μ)
    (h_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ) ^ ((k : ℝ)⁻¹)))
    (h_longrun :
      limsup (fun k : ℕ ↦ (∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ) ^ ((k : ℝ)⁻¹))
        atTop < 1) :
    Integrable (contractiveLimit F Z) μ ∧ SatisfiesSLLN F Z μ := by
  have hgood_all : ∀ᵐ ω ∂μ, ∀ i : ℤ, lipSeminorm (fun x ↦ F x (Z i ω)) ≠ ⊤ := by
    have hbad : MeasurableSet {a : α | lipSeminorm (fun x ↦ F x a) = ⊤} :=
      (measurableSet_singleton ⊤).preimage (measurable_lipSeminorm hF_cont
        fun _ ↦ hF_meas.comp (measurable_const.prodMk measurable_id))
    rw [ae_all_iff]; intro i
    have h1 : μ ((Z 1) ⁻¹' {a : α | lipSeminorm (fun x ↦ F x a) = ⊤}) = 0 := by
      simpa [ae_iff, not_ne_iff] using hlip_ne_top
    have hi :=
      ((hZ.isTwoSidedStationaryProcess.identDistrib_coord i 1).measure_mem_eq hbad).trans h1
    simpa [ae_iff, not_ne_iff] using hi
  have hk_nt : ∀ k : ℕ, ∀ᵐ ω ∂μ, lipSeminorm (iterSteps F Z 0 k ω) ≠ ⊤ := fun k ↦ by
    filter_upwards [hgood_all] with ω hω
    induction k with
    | zero =>
      have hid : iterSteps F Z 0 0 ω = id := funext fun _ ↦ by simp
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hid ▸ lipSeminorm_id_le)
    | succ k ih =>
      have hc : iterSteps F Z 0 (k + 1) ω =
          (fun x ↦ F x (Z (0 + k + 1) ω)) ∘ iterSteps F Z 0 k ω :=
        funext fun v ↦ iterSteps_succ F Z 0 k ω v
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hω _) ih) (hc ▸ lipSeminorm_comp_le _ _)
  have hl_eq : ∀ k : ℕ, ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ =
      ENNReal.ofReal (∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ) := fun k ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hlip_int k)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae ((hk_nt k).mono fun _ h ↦ (ENNReal.ofReal_toReal h).symm)
  refine satisfiesSLLN_of_longRunMomentContraction_ennreal hZ hF_meas hF_cont hF0_le
    (fun k ↦ by rw [hl_eq k]; exact ENNReal.ofReal_ne_top) ?_
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between h_longrun
  have hmr_lt : max r 0 < 1 := max_lt hr_lt zero_lt_one
  have hev := eventually_lt_of_limsup_lt (lt_of_lt_of_le hr_gt (le_max_left r 0)) h_bdd
  have hev_enn : ∀ᶠ k : ℕ in atTop,
      (∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ) ^ ((k : ℝ)⁻¹) ≤
        ENNReal.ofReal (max r 0) := by
    filter_upwards [hev] with k hk
    have hint0 : 0 ≤ ∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [hl_eq k, ENNReal.ofReal_rpow_of_nonneg hint0 (inv_nonneg.mpr (Nat.cast_nonneg k))]
    exact ENNReal.ofReal_le_ofReal hk.le
  exact (limsup_le_of_le (h := hev_enn)).trans_lt (ENNReal.ofReal_lt_one.mpr hmr_lt)

private lemma lintegral_prod_rpow_le_of_forall_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    ∀ (m : ℕ), 1 ≤ m → ∀ {U : Fin m → Ω → ℝ≥0∞}, (∀ j : Fin m, AEMeasurable (U j) μ) →
      ∀ {r : ℝ}, 0 < r → ∀ {A : ℝ≥0∞},
        (∀ j : Fin m, ∫⁻ ω, (U j ω) ^ ((m : ℝ) * r) ∂μ ≤ A) →
          ∫⁻ ω, (∏ j : Fin m, U j ω) ^ r ∂μ ≤ A
  | 0, hm, _, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, U, _, r, _, A, hA => by
    have h0 := hA 0
    simpa only [Fin.prod_univ_one, Nat.cast_one, one_mul] using h0
  | (m + 1) + 1, _, U, hU, r, hr, A, hA => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hM_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    let p : ℝ := ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    let q : ℝ := ((m + 2 : ℕ) : ℝ)
    have hp1 : 1 < p := (one_lt_div hm_pos).mpr (by exact_mod_cast Nat.lt_succ_self (m + 1))
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp [p, q]
      rw [inv_div]
      have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
      field_simp [hne]; push_cast; ring
    have hp_meas : AEMeasurable (fun ω ↦ (∏ j : Fin (m + 1), U j.castSucc ω) ^ r) μ := by
      simpa only [Finset.prod_apply] using
        (Finset.aemeasurable_prod (Finset.univ : Finset (Fin (m + 1)))
          fun j _ ↦ hU j.castSucc).pow_const r
    have hq_meas : AEMeasurable (fun ω ↦ (U (Fin.last (m + 1)) ω) ^ r) μ :=
      (hU (Fin.last (m + 1))).pow_const r
    have hsplit : (fun ω ↦ (∏ j : Fin ((m + 1) + 1), U j ω) ^ r) =
        fun ω ↦ (∏ j : Fin (m + 1), U j.castSucc ω) ^ r * (U (Fin.last (m + 1)) ω) ^ r :=
      funext fun ω ↦ by rw [Fin.prod_univ_castSucc, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [hsplit]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hp_meas hq_meas
    have h1 : ∫⁻ ω, ((∏ j : Fin (m + 1), U j.castSucc ω) ^ r) ^ p ∂μ ≤ A := by
      simp_rw [← ENNReal.rpow_mul]
      refine lintegral_prod_rpow_le_of_forall_le (m + 1) hm1 (fun j ↦ hU j.castSucc)
        (mul_pos hr hp_pos) fun j ↦ ?_
      have hexp : ((m + 1 : ℕ) : ℝ) * (r * p) = ((m + 2 : ℕ) : ℝ) * r := by
        dsimp [p]; field_simp [hm_pos.ne']
      rw [hexp]; exact hA j.castSucc
    have h2 : ∫⁻ ω, ((U (Fin.last (m + 1)) ω) ^ r) ^ q ∂μ ≤ A := by
      simp_rw [← ENNReal.rpow_mul]
      have hexp : r * q = ((m + 2 : ℕ) : ℝ) * r := mul_comm r q
      rw [hexp]; exact hA (Fin.last (m + 1))
    refine hhold.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h1 (by positivity))
      (ENNReal.rpow_le_rpow h2 (by positivity))).trans ?_)
    have hsum : 1 / p + 1 / q = 1 := by
      simpa only [one_div] using (Real.holderConjugate_iff.mp hpq).2
    rcases eq_or_ne A 0 with rfl | hA0
    · rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos), zero_mul]
    · rcases eq_or_ne A ⊤ with rfl | hAt
      · exact le_top
      · rw [← ENNReal.rpow_add _ _ hA0 hAt, hsum, ENNReal.rpow_one]

private lemma lipSeminorm_iterSteps_le_prod_fin {Ω S α : Type*} [MetricSpace S]
    (F : S → α → S) (Z : ℤ → Ω → α) (m : ℤ) (k : ℕ) (ω : Ω) :
    lipSeminorm (iterSteps F Z m k ω) ≤
      ∏ j : Fin k, lipSeminorm (fun x ↦ F x (Z (m + (j : ℕ) + 1) ω)) := by
  induction k with
  | zero =>
    have hid : iterSteps F Z m 0 ω = id := funext fun _ ↦ by simp
    simpa only [Fin.prod_univ_zero, hid] using lipSeminorm_id_le
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hc : iterSteps F Z m (k + 1) ω =
        (fun x ↦ F x (Z (m + k + 1) ω)) ∘ iterSteps F Z m k ω :=
      funext fun v ↦ iterSteps_succ F Z m k ω v
    refine (hc ▸ lipSeminorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ih bot_le

/-- Multi-step Hölder inequality for random Lipschitz seminorms under a two-sided stationary
driving sequence: $\int^- \|F_k \circ \dots \circ F_1\|\,d\mu \le \int^- \|F_1\|^k\,d\mu$ for every
`k : ℕ`. -/
theorem lintegral_lipSeminorm_iterSteps_le_pow {Ω E α : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z) (k : ℕ) :
    ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ ≤
      ∫⁻ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)) ^ k ∂μ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero]
    refine lintegral_mono fun ω ↦ ?_
    have hid : iterSteps F Z 0 0 ω = id := funext fun _ ↦ by simp
    exact hid ▸ lipSeminorm_id_le
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let L : α → ℝ≥0∞ := fun a ↦ lipSeminorm (fun x ↦ F x a)
    have hL_meas : Measurable L :=
      measurable_lipSeminorm hF_cont fun _ ↦ hF_meas.comp (measurable_const.prodMk measurable_id)
    let U : Fin k → Ω → ℝ≥0∞ := fun j ω ↦ L (Z ((j : ℕ) + 1) ω)
    have hU_meas : ∀ j : Fin k, AEMeasurable (U j) μ :=
      fun j ↦ hL_meas.comp_aemeasurable (hZ.aemeasurable ((j : ℕ) + 1))
    have hpw : ∀ ω : Ω, lipSeminorm (iterSteps F Z 0 k ω) ≤ (∏ j : Fin k, U j ω) ^ (1 : ℝ) :=
      fun ω ↦ by
        rw [ENNReal.rpow_one]
        simpa only [U, L, zero_add] using lipSeminorm_iterSteps_le_prod_fin F Z 0 k ω
    refine (lintegral_mono hpw).trans
      (lintegral_prod_rpow_le_of_forall_le k hk1 hU_meas zero_lt_one fun j ↦ ?_)
    rw [mul_one]
    simp_rw [ENNReal.rpow_natCast]
    have hj_eq : ∫⁻ ω, (U j ω) ^ k ∂μ = ∫⁻ ω, (L (Z 1 ω)) ^ k ∂μ := by
      have hid := (hZ.identDistrib_coord ((j : ℕ) + 1) 1).comp (hL_meas.pow_const k)
      exact hid.lintegral_eq
    exact hj_eq.le

/-- Real Bochner-integral multi-step Hölder inequality: if `(lipSeminorm fun x ↦ F x (Z 1 ω)) ^ k`
is integrable in real form, then `(lipSeminorm (iterSteps F Z 0 k ω)).toReal` is integrable and
$\int \|F_k \circ \dots \circ F_1\|\,d\mu \le \int \|F_1\|^k\,d\mu$. -/
theorem integral_lipSeminorm_iterSteps_le_pow {Ω E α : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedStationaryProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤) {k : ℕ}
    (hk_int : Integrable (fun ω ↦ ((lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ^ k) μ) :
    Integrable (fun ω ↦ (lipSeminorm (iterSteps F Z 0 k ω)).toReal) μ ∧
    ∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ ≤
      ∫ ω, ((lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ^ k ∂μ := by
  have hrhs_eq : ∫⁻ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)) ^ k ∂μ =
      ENNReal.ofReal (∫ ω, ((lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ^ k ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr_ae (hlip_ne_top.mono fun ω hω ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  have hle := (lintegral_lipSeminorm_iterSteps_le_pow hZ hF_meas hF_cont k).trans_eq hrhs_eq
  have hl_meas := aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont (fun i ↦ hZ.aemeasurable i) 0 k
  have hl_nt : ∀ᵐ ω ∂μ, lipSeminorm (iterSteps F Z 0 k ω) ≠ ⊤ :=
    (ae_lt_top' hl_meas (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
  have hint_lhs : Integrable (fun ω ↦ (lipSeminorm (iterSteps F Z 0 k ω)).toReal) μ := by
    refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable hl_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      lintegral_congr_ae (hl_nt.mono fun _ h ↦ ENNReal.ofReal_toReal h)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  have hlhs_eq : ENNReal.ofReal (∫ ω, (lipSeminorm (iterSteps F Z 0 k ω)).toReal ∂μ) =
      ∫⁻ ω, lipSeminorm (iterSteps F Z 0 k ω) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hl_nt.mono fun _ h ↦ ENNReal.ofReal_toReal h)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).mp (hlhs_eq ▸ hle)

/-- Bounded-kick geometric-series moment bound and SLLN: if `‖F 0 z‖ ≤ C` (`0 ≤ C`),
`lipSeminorm (F · (Z 1 ω)) < 1` `μ`-a.s., and `s ω / (1 - s ω)` is integrable where
`s ω = (lipSeminorm (F · (Z 1 ω))).toReal`, then `contractiveLimit F Z` is integrable with
`∫ ‖contractiveLimit F Z ω‖ ∂μ ≤ C * (1 + ∫ s ω / (1 - s ω) ∂μ)` and `SatisfiesSLLN F Z μ`
holds. -/
theorem satisfiesSLLN_of_lipSeminorm_lt_one_geometric
    {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    {C : ℝ} (hC0 : 0 ≤ C) (hF0_le : ∀ z : α, ‖F 0 z‖ ≤ C)
    (hlip_lt_one : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) < 1)
    (hgeom_int : Integrable (fun ω ↦
      (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
        (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal)) μ) :
    Integrable (contractiveLimit F Z) μ ∧
    ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ≤
      C * (1 + ∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
        (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ∂μ) ∧
    SatisfiesSLLN F Z μ := by
  let L₁ : Ω → ℝ≥0∞ := fun ω ↦ lipSeminorm (fun x ↦ F x (Z 1 ω))
  let s : Ω → ℝ := fun ω ↦ (L₁ ω).toReal
  have h1_meas : AEMeasurable L₁ μ :=
    (measurable_lipSeminorm hF_cont fun _ ↦
      hF_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable (hZ.aemeasurable 1)
  have hL₁_le_one : ∫⁻ ω, L₁ ω ∂μ ≤ 1 :=
    (lintegral_mono_ae (hlip_lt_one.mono fun _ h ↦ h.le)).trans_eq (by simp)
  obtain ⟨hlip_ne_top, hlip_posLog⟩ :=
    posLog_integrable_of_lintegral_ne_top h1_meas (hL₁_le_one.trans_lt ENNReal.one_lt_top).ne
  have hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ := by
    refine Integrable.of_bound
      ((Real.continuous_posLog.measurable.comp_aemeasurable
        ((hF_meas.comp_aemeasurable (aemeasurable_const.prodMk (hZ.aemeasurable 1))).norm)
        ).aestronglyMeasurable)
      C (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine (max_le (norm_nonneg _) ?_).trans (hF0_le (Z 1 ω))
    rcases eq_or_lt_of_le (norm_nonneg (F 0 (Z 1 ω))) with h0 | hp
    · rw [← h0]; simp
    · exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have h1_lt : ∫⁻ ω, lipSeminorm (iterSteps F Z 0 1 ω) ∂μ < 1 := by
    have heq : (fun ω ↦ lipSeminorm (iterSteps F Z 0 1 ω)) = L₁ :=
      funext fun ω ↦ congrArg lipSeminorm (funext fun v ↦ iterSteps_one F Z 0 ω v)
    rw [heq]
    have hsum1 : (∫⁻ ω, L₁ ω ∂μ) + ∫⁻ ω, (1 - L₁ ω) ∂μ = 1 := by
      rw [← lintegral_add_left' h1_meas,
        lintegral_congr_ae (hlip_lt_one.mono fun _ h ↦ add_tsub_cancel_of_le h.le)]
      simp
    have hpos_gap : 0 < ∫⁻ ω, (1 - L₁ ω) ∂μ := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      have hae0 := (lintegral_eq_zero_iff' (aemeasurable_const.sub h1_meas)).mp h0
      have hfalse : ∀ᵐ _ : Ω ∂μ, False := by
        filter_upwards [hlip_lt_one, hae0] with ω hlt heq0
        exact (tsub_pos_iff_lt.mpr hlt).ne' heq0
      have hu : μ univ = 0 := by rw [← compl_empty]; exact ae_iff.mp hfalse
      exact one_ne_zero ((measure_univ (μ := μ)).symm.trans hu)
    rw [← hsum1]
    exact ENNReal.lt_add_right (hL₁_le_one.trans_lt ENNReal.one_lt_top).ne hpos_gap.ne'
  have hCont := ennrealLog_contraction_of_lintegral_lt_one
    (aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont (fun i ↦ hZ.aemeasurable i) 0 1) h1_lt
  have htsum_le : (∑' k : ℕ, ∫⁻ ω,
      lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≤
        ENNReal.ofReal (C * (1 + ∫ ω, s ω / (1 - s ω) ∂μ)) := by
    have hterm : ∀ k : ℕ,
        (∫⁻ ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≤
          ENNReal.ofReal C * ∫⁻ ω, (L₁ ω) ^ k ∂μ := fun k ↦ by
      have hpw : ∀ ω : Ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ≤
          ENNReal.ofReal C * lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) := fun ω ↦ by
        rw [mul_comm, ← ofReal_norm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hF0_le _)) bot_le
      refine (lintegral_mono hpw).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lipSeminorm_iterSteps_eq hZ.isTwoSidedStationaryProcess hF_meas hF_cont]
      exact mul_le_mul_of_nonneg_left
        (lintegral_lipSeminorm_iterSteps_le_pow hZ.isTwoSidedStationaryProcess hF_meas hF_cont k)
        bot_le
    have hgeom_eq : (∑' k : ℕ, ∫⁻ ω, (L₁ ω) ^ k ∂μ) =
        ENNReal.ofReal (1 + ∫ ω, s ω / (1 - s ω) ∂μ) := by
      rw [← lintegral_tsum fun k ↦ h1_meas.pow_const k]
      have hae_g : (fun ω ↦ ∑' k : ℕ, (L₁ ω) ^ k) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (1 + s ω / (1 - s ω)) := by
        filter_upwards [hlip_lt_one, hlip_ne_top] with ω hlt hnt
        have hs1 : s ω < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
        have hsub_pos : 0 < 1 - s ω := sub_pos.mpr hs1
        have h1s : 1 + s ω / (1 - s ω) = (1 - s ω)⁻¹ := by
          field_simp [hsub_pos.ne']; ring
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_toReal hnt, h1s,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
          ENNReal.ofReal_inv_of_pos hsub_pos]
      have h1g_int : Integrable (fun ω ↦ 1 + s ω / (1 - s ω)) μ :=
        (integrable_const 1).add hgeom_int
      have h1g_nonneg : ∀ᵐ ω ∂μ, 0 ≤ 1 + s ω / (1 - s ω) := by
        filter_upwards [hlip_lt_one] with ω hlt
        have hs1 : s ω < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
        have hdiv : 0 ≤ s ω / (1 - s ω) := div_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hs1).le
        linarith
      rw [lintegral_congr_ae hae_g, ← ofReal_integral_eq_lintegral_ofReal h1g_int h1g_nonneg,
        integral_add (integrable_const 1) hgeom_int, integral_const, probReal_univ, one_smul]
    calc (∑' k : ℕ, ∫⁻ ω,
          lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal C * ∫⁻ ω, (L₁ ω) ^ k ∂μ := tsum_le_tsum hterm
      _ = ENNReal.ofReal C * ∑' k : ℕ, ∫⁻ ω, (L₁ ω) ^ k ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C * ENNReal.ofReal (1 + ∫ ω, s ω / (1 - s ω) ∂μ) := by rw [hgeom_eq]
      _ = ENNReal.ofReal (C * (1 + ∫ ω, s ω / (1 - s ω) ∂μ)) :=
        (ENNReal.ofReal_mul hC0).symm
  have htsum_nt : (∑' k : ℕ, ∫⁻ ω,
      lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  obtain ⟨hInt, _, hSLLN⟩ := integrable_contractiveLimit_of_tsum_lintegral_ne_top
    hZ hF_meas hF_cont hF0_posLog hlip_ne_top hlip_posLog (le_rfl : 1 ≤ 1) hCont htsum_nt
  have ⟨_, _, htend⟩ := ae_summable_and_tendsto_contractiveLimit hZ hF_meas hF_cont hF0_posLog
    hlip_ne_top hlip_posLog (le_rfl : 1 ≤ 1) hCont
  have hle_V := (lintegral_enorm_contractiveLimit_le_tsum hF_meas hF_cont
    (fun i ↦ hZ.aemeasurable i) htend).trans htsum_le
  have h1s_nonneg : 0 ≤ 1 + ∫ ω, s ω / (1 - s ω) ∂μ := by
    have hdiv_ae : ∀ᵐ ω ∂μ, 0 ≤ s ω / (1 - s ω) := by
      filter_upwards [hlip_lt_one] with ω hlt
      exact div_nonneg ENNReal.toReal_nonneg
        (sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt))).le
    linarith [integral_nonneg_of_ae hdiv_ae]
  have hnorm_le : ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ≤ C * (1 + ∫ ω, s ω / (1 - s ω) ∂μ) := by
    rw [integral_norm_eq_lintegral_eNorm hInt.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_V).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC0 h1s_nonneg))
  exact ⟨hInt, hnorm_le, hSLLN⟩

/-- Counterexample to the literal inequality in Remark 2 (`main.tex`, lines 437–439) omitting
the `k = 0` term: on `EuclideanSpace ℝ (Fin 1)` driven by fair coin flips, the constant map
`F _ _ = EuclideanSpace.single 0 1` satisfies all hypotheses of
`satisfiesSLLN_of_lipSeminorm_lt_one_geometric` with `C = 1` and `s ω = 0`, yet
`C * ∫ ω, s ω / (1 - s ω) ∂μ = 0 < 1 = ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ`, whereas the sharp
bound `1 ≤ C * (1 + ∫ ω, s ω / (1 - s ω) ∂μ)` holds with equality. -/
theorem remark2_omitted_k0_counterexample :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let Z : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
    let F : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let C : ℝ := 1
    IsProbabilityMeasure μ ∧
      IsTwoSidedErgodicProcess Z μ ∧
      Measurable (Function.uncurry F) ∧
      (∀ b : Bool, Continuous fun x ↦ F x b) ∧
      (0 : ℝ) ≤ C ∧
      (∀ b : Bool, ‖F 0 b‖ ≤ C) ∧
      (∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) < 1) ∧
      Integrable (fun ω ↦
        (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
          (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal)) μ ∧
      C * ∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
        (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ∂μ <
        ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ∧
      ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ ≤
        C * (1 + ∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
          (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) ∂μ) := by
  intro μ Z F C
  have hZ : IsTwoSidedErgodicProcess Z μ := isTwoSidedErgodicProcess_coinFlip
  have hF_meas : Measurable (Function.uncurry F) := measurable_const
  have hF_cont : ∀ b : Bool, Continuous fun x ↦ F x b := fun _ ↦ continuous_const
  have hF0_le : ∀ b : Bool, ‖F 0 b‖ ≤ C := fun _ ↦ by simp [F, C, PiLp.norm_single]
  have hlip_zero : ∀ z : Bool, lipSeminorm (fun x ↦ F x z) = 0 := fun z ↦ by
    refine le_antisymm ?_ bot_le
    rw [lipSeminorm_le_iff]
    intro x y
    simp [F]
  have hlip_lt : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) < 1 :=
    Eventually.of_forall fun ω ↦ by rw [hlip_zero (Z 1 ω)]; exact zero_lt_one
  have hs_zero : (fun ω ↦
      (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
        (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal)) = fun _ ↦ (0 : ℝ) :=
    funext fun ω ↦ by simp [hlip_zero (Z 1 ω)]
  have hgeom_int : Integrable (fun ω ↦
      (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal /
        (1 - (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal)) μ := by
    rw [hs_zero]; exact integrable_zero _ _ _
  have hV_eq : ∀ ω : ℤ → Bool, contractiveLimit F Z ω = EuclideanSpace.single 0 (1 : ℝ) :=
    fun ω ↦ by
      rw [contractiveLimit_apply]
      let u : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun n ↦ negIter F (fun i (x : ℤ → Bool) ↦ x i) (-(n : ℤ)) 0 0 (fun i ↦ Z i ω)
      have hu_ev : ∀ n : ℕ, 1 ≤ n → u n = EuclideanSpace.single 0 (1 : ℝ) := fun n hn ↦ by
        cases n with
        | zero => omega
        | succ m =>
          have hle : -((m + 1 : ℕ) : ℤ) ≤ 0 := by omega
          have htoNat : (0 - -((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
          simp only [u, negIter_def, hle, ↓reduceIte, htoNat, iterSteps_succ, F]
      have htend : Tendsto u atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) :=
        tendsto_atTop_of_eventually_const (i₀ := 1) hu_ev
      exact tendsto_nhds_unique
        (tendsto_negIter_contractivePathLimit_of_cauchySeq htend.cauchySeq) htend
  have hint_V : ∫ ω, ‖contractiveLimit F Z ω‖ ∂μ = 1 := by
    have heq : (fun ω ↦ ‖contractiveLimit F Z ω‖) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by rw [hV_eq ω, PiLp.norm_single, norm_one]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨inferInstance, hZ, hF_meas, hF_cont, zero_le_one, hF0_le, hlip_lt, hgeom_int, ?_, ?_⟩
  · rw [hs_zero, integral_zero, mul_zero, hint_V]; norm_num
  · rw [hs_zero, integral_zero, add_zero, mul_one, hint_V]

private lemma lintegral_prod_range_of_iIndepFun₀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} (hY_indep : iIndepFun Y μ)
    (hY_meas : ∀ n : ℕ, AEMeasurable (Y n) μ) (m : ℕ) :
    ∫⁻ ω, ∏ n ∈ Finset.range m, Y n ω ∂μ = ∏ n ∈ Finset.range m, ∫⁻ ω, Y n ω ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    have hind : (∏ n ∈ Finset.range m, Y n) ⟂ᵢ[μ] Y m :=
      hY_indep.indepFun_prod_range_succ₀ hY_meas m
    have hm_prod : AEMeasurable (∏ n ∈ Finset.range m, Y n) μ :=
      Finset.aemeasurable_prod (Finset.range m) fun n _ ↦ hY_meas n
    have hmul : ∫⁻ ω, (∏ n ∈ Finset.range m, Y n ω) * Y m ω ∂μ =
        (∫⁻ ω, ∏ n ∈ Finset.range m, Y n ω ∂μ) * ∫⁻ ω, Y m ω ∂μ := by
      simpa only [Finset.prod_apply] using
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm_prod (hY_meas m) hind
    rw [hmul, ih]

/-- I.i.d. one-step contraction criterion for integrability and SLLN: if `Z` is mutually
independent and identically distributed with `Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ` and
`∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal ∂μ < 1`, then `Integrable (contractiveLimit F Z) μ`
and `SatisfiesSLLN F Z μ` hold. -/
theorem satisfiesSLLN_of_iid_lipSeminorm_lt_one
    {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) μ μ)
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_int : Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_int : Integrable (fun ω ↦ (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    (hlip_lt_one : ∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal ∂μ < 1) :
    Integrable (contractiveLimit F Z) μ ∧ SatisfiesSLLN F Z μ := by
  have hZ : IsTwoSidedErgodicProcess Z μ :=
    isTwoSidedErgodicProcess_of_iIndepFun_identDistrib hZ_indep hZ_ident
  have hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ := by
    refine hF0_int.mono'
      ((Real.continuous_posLog.measurable.comp_aemeasurable
        ((hF_meas.comp_aemeasurable (aemeasurable_const.prodMk (hZ.aemeasurable 1))).norm)
        ).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine max_le (norm_nonneg _) ?_
    rcases eq_or_lt_of_le (norm_nonneg (F 0 (Z 1 ω))) with h0 | hp
    · rw [← h0]; simp
    · exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  let L : α → ℝ≥0∞ := fun a ↦ lipSeminorm (fun x ↦ F x a)
  have hL_meas : Measurable L :=
    measurable_lipSeminorm hF_cont fun _ ↦ hF_meas.comp (measurable_const.prodMk measurable_id)
  let G : α → ℝ≥0∞ := fun a ↦ ‖F 0 a‖ₑ
  have hG_meas : Measurable G :=
    (hF_meas.comp (measurable_const.prodMk measurable_id)).eNorm
  have hL1_eq : ∫⁻ ω, L (Z 1 ω) ∂μ =
      ENNReal.ofReal (∫ ω, (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlip_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hlip_ne_top.mono fun _ h ↦ (ENNReal.ofReal_toReal h).symm)
  have hL1_lt : ∫⁻ ω, L (Z 1 ω) ∂μ < 1 := by
    rw [hL1_eq]; exact ENNReal.ofReal_lt_one.mpr hlip_lt_one
  have ⟨_, hlip_posLog⟩ := posLog_integrable_of_lintegral_ne_top
    (hL_meas.comp_aemeasurable (hZ.aemeasurable 1)) (hL1_lt.trans_le le_top).ne
  have h1_step : (fun ω ↦ lipSeminorm (iterSteps F Z 0 1 ω)) = fun ω ↦ L (Z 1 ω) :=
    funext fun ω ↦ congrArg lipSeminorm (funext fun v ↦ iterSteps_one F Z 0 ω v)
  have hCont := ennrealLog_contraction_of_lintegral_lt_one
    (aemeasurable_lipSeminorm_iterSteps hF_meas hF_cont (fun i ↦ hZ.aemeasurable i) 0 1)
    (h1_step ▸ hL1_lt)
  have hG1_nt : ∫⁻ ω, G (Z 1 ω) ∂μ ≠ ⊤ := by
    have heq : ∫⁻ ω, G (Z 1 ω) ∂μ = ∫⁻ ω, ‖‖F 0 (Z 1 ω)‖‖ₑ ∂μ := by simp [G]
    exact heq ▸ hF0_int.2.ne
  have htsum : (∑' k : ℕ, ∫⁻ ω,
      lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≠ ⊤ := by
    let r : ℝ≥0∞ := ∫⁻ ω, L (Z 1 ω) ∂μ
    have hterm : ∀ k : ℕ,
        (∫⁻ ω, lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ∂μ) ≤
          r ^ k * ∫⁻ ω, G (Z 1 ω) ∂μ := fun k ↦ by
      let ψ : ℕ → α → ℝ≥0∞ := fun n ↦ if n = 0 then G else L
      have hψ_meas : ∀ n : ℕ, Measurable (ψ n) := fun n ↦ by
        dsimp [ψ]; split_ifs <;> assumption
      let idx : ℕ → ℤ := fun n ↦ -(k : ℤ) + (n : ℤ)
      have hinj : Function.Injective idx := fun _ _ h ↦ by dsimp [idx] at h; omega
      let Y : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ψ n (Z (idx n) ω)
      have hY_indep : iIndepFun Y μ := (hZ_indep.precomp hinj).comp ψ hψ_meas
      have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) μ :=
        fun n ↦ (hψ_meas n).comp_aemeasurable (hZ.aemeasurable (idx n))
      have hpw : ∀ ω : Ω,
          lipSeminorm (iterSteps F Z (-(k : ℤ)) k ω) * ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ ≤
            ∏ n ∈ Finset.range (k + 1), Y n ω := fun ω ↦ by
        rw [Finset.prod_range_succ']
        have hY0 : Y 0 ω = ‖F 0 (Z (-(k : ℤ)) ω)‖ₑ := by simp [Y, ψ, idx, G]
        have hprod_eq : ∏ j ∈ Finset.range k, Y (j + 1) ω =
            ∏ j : Fin k, L (Z (-(k : ℤ) + (j : ℕ) + 1) ω) := by
          rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp [Y, ψ, idx]
          congr 2; omega
        rw [hY0, hprod_eq]
        exact mul_le_mul_of_nonneg_right (lipSeminorm_iterSteps_le_prod_fin F Z (-(k : ℤ)) k ω)
          bot_le
      refine (lintegral_mono hpw).trans_eq ?_
      rw [lintegral_prod_range_of_iIndepFun₀ hY_indep hY_meas (k + 1), Finset.prod_range_succ']
      have h0_eq : ∫⁻ ω, Y 0 ω ∂μ = ∫⁻ ω, G (Z 1 ω) ∂μ := by
        dsimp [Y, ψ, idx]
        exact ((hZ.isTwoSidedStationaryProcess.identDistrib_coord (-(k : ℤ) + 0) 1).comp
          hG_meas).lintegral_eq
      have hstep_eq : ∀ j ∈ Finset.range k, ∫⁻ ω, Y (j + 1) ω ∂μ = r := fun j _ ↦ by
        dsimp [Y, ψ, idx, r]
        exact ((hZ.isTwoSidedStationaryProcess.identDistrib_coord _ 1).comp hL_meas).lintegral_eq
      rw [h0_eq, Finset.prod_congr rfl hstep_eq, Finset.prod_const, Finset.card_range]
    have hgeom : (∑' k : ℕ, r ^ k * ∫⁻ ω, G (Z 1 ω) ∂μ) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hL1_lt).ne') hG1_nt
    exact ne_top_of_le_ne_top hgeom (tsum_le_tsum hterm)
  obtain ⟨hInt, _, hSLLN⟩ := integrable_contractiveLimit_of_tsum_lintegral_ne_top
    hZ hF_meas hF_cont hF0_posLog hlip_ne_top hlip_posLog (le_rfl : 1 ≤ 1) hCont htsum
  exact ⟨hInt, hSLLN⟩

end Remark2MomentBounds

end Papers.arxiv_2304_04657
