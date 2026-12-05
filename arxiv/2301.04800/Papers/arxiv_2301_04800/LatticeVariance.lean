module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_04800.LatticePassage

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2301_04800.LatticeAsymptotics
import Papers.arxiv_2301_04800.PivotalVariance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Variance Asymptotics, Moment Hierarchy, and Non-i.i.d. Lattice Witness

This module formalizes Theorem 1 (`\label{thm1}`(c)) and the ensuing moment-hierarchy remark from
Section 3 of Ghurumuruhan Ganesan, *Minimum Weight Random Graphs with Edge Constraints*
(`arXiv:2301.04800`), together with a concrete inhomogeneous non-i.i.d. lattice witness verifying
joint consistency of all Theorem 1 hypotheses.

## Main declarations

- **Variance asymptotics (Theorem 1(c))**:
  `Papers.arxiv_2301_04800.tendsto_variance_unconstrainedPassageTime_div`,
  `Papers.arxiv_2301_04800.exists_variance_unconstrainedPassageTime_le`.
- **Moment hierarchy and i.i.d. specialization (Section 3 Remark)**:
  `Papers.arxiv_2301_04800.usi_of_memLp_rpow_bddAbove`,
  `Papers.arxiv_2301_04800.bddAbove_sq_of_usi`,
  `Papers.arxiv_2301_04800.tendsto_iSup_le_iff_ae_pos_of_identDistrib`,
  `Papers.arxiv_2301_04800.usi_and_pos_of_identDistrib`.
- **Non-i.i.d. intended-domain non-vacuity witness**:
  `Papers.arxiv_2301_04800.nonIidEdgeMeasure`,
  `Papers.arxiv_2301_04800.nonIidLatticeMeasure`,
  `Papers.arxiv_2301_04800.nonIidPassageTime`,
  `Papers.arxiv_2301_04800.not_identDistrib_nonIidPassageTime`,
  `Papers.arxiv_2301_04800.nonIidPassageTime_satisfies_hypotheses`,
  `Papers.arxiv_2301_04800.nonIidLattice_thm1_bounds`.

## Source correspondence

- `main.tex`:
  - Theorem `\label{thm1}`(c), uniform square integrability part (lines 354 and 460–487):
    `Papers.arxiv_2301_04800.tendsto_variance_unconstrainedPassageTime_div`.
  - Theorem `\label{thm1}`(c), bounded $p$-th moment part (lines 354 and 488–495):
    `Papers.arxiv_2301_04800.exists_variance_unconstrainedPassageTime_le`.
  - Section 3 Remark (line 497):
    `Papers.arxiv_2301_04800.usi_of_memLp_rpow_bddAbove`,
    `Papers.arxiv_2301_04800.bddAbove_sq_of_usi`,
    `Papers.arxiv_2301_04800.tendsto_iSup_le_iff_ae_pos_of_identDistrib`,
    `Papers.arxiv_2301_04800.usi_and_pos_of_identDistrib`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open Combinatorics.Grid SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal

/-! ### Shared helpers -/

private lemma tendsto_const_div_nat_rpow {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-r))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ r)⁻¹) atTop (nhds 0) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _), mul_zero] using h0.const_mul C
  simpa [div_eq_mul_inv] using h1


private lemma integrable_if_le_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 P) (M : ℝ) :
    Integrable (fun ω ↦ if M ≤ f ω then (f ω) ^ 2 else 0) P := by
  have hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P := by simpa using hf2.integrable_sq
  have hmeas : Measurable (fun ω ↦ if M ≤ f ω then (f ω) ^ 2 else 0) :=
    Measurable.ite (hf measurableSet_Ici) (hf.pow_const 2) measurable_const
  refine hf2_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  split_ifs <;> simp [Real.norm_of_nonneg (sq_nonneg _), sq_nonneg (f ω)]

private lemma integral_if_le_sq_le_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 P) (M : ℝ) :
    ∫ ω, (if M ≤ f ω then (f ω) ^ 2 else 0) ∂P ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  have hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P := by simpa using hf2.integrable_sq
  exact integral_mono (integrable_if_le_sq hf hf2 M) hf2_int fun ω ↦ by
    split_ifs <;> simp [sq_nonneg (f ω)]

private lemma ofReal_ite_sq (M x : ℝ) :
    ENNReal.ofReal (if M ≤ x then x ^ 2 else 0) =
      if M ≤ x then ENNReal.ofReal (x ^ 2) else 0 := by
  split_ifs <;> simp

private lemma ofReal_integral_if_le_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 P) (M : ℝ) :
    ENNReal.ofReal (∫ ω, (if M ≤ f ω then (f ω) ^ 2 else 0) ∂P) =
      ∫⁻ ω, (if M ≤ f ω then ENNReal.ofReal ((f ω) ^ 2) else 0) ∂P := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_if_le_sq hf hf2 M)
    (ae_of_all _ fun ω ↦ by dsimp only; split_ifs <;> simp [sq_nonneg])]
  simp_rw [ofReal_ite_sq]


/-! ### Section 2: Variance Asymptotics and Moment Hierarchy (Theorem 1(c) and Remark) -/

section VarianceAsymptotics

private lemma variance_unconstrained_sub_constrained_le {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P) {n k : ℕ} (hnk : n ≤ k)
    {M η : ℝ}
    (htail : ∀ e, ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P ≤ η) :
    variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        constrainedPassageTime d hd n k (fun e ↦ t e ω)) P ≤
      (n : ℝ) ^ 2 * (M ^ 2 * P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
        constrainedPassageTime d hd n k (fun e ↦ t e ω)} + η) := by
  let T : Ω → ℝ := fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)
  let U : Ω → ℝ := fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)
  let Diff : Set Ω := {ω | T ω ≠ U ω}
  have hDiff_meas : MeasurableSet Diff :=
    (measurableSet_eq_fun (measurable_unconstrainedPassageTime_comp hd n ht_meas)
      (measurable_constrainedPassageTime_comp hd n k ht_meas)).compl
  have hT2 : MemLp T 2 P :=
    memLp_unconstrainedPassageTime hd n ht_meas
      (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e) ht_sq
  have hU2 : MemLp U 2 P := memLp_constrainedPassageTime hd n k ht_meas ht_sq
  have hTU2 : MemLp (fun ω ↦ T ω - U ω) 2 P := hT2.sub hU2
  have hvar_le : variance (fun ω ↦ T ω - U ω) P ≤ ∫ ω, (T ω - U ω) ^ 2 ∂P := by
    simpa [Pi.pow_apply] using variance_le_expectation_sq hTU2.aestronglyMeasurable
  have hTU_sq_int : Integrable (fun ω ↦ (T ω - U ω) ^ 2) P := by
    simpa using hTU2.integrable_sq
  have hpt : ∀ᵐ ω ∂P, (T ω - U ω) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n,
      (if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0) := by
    filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
    by_cases hmem : ω ∈ Diff
    · have h0 : 0 ≤ T ω := unconstrainedPassageTime_nonneg d hd n hω
      have hTU : T ω ≤ U ω := unconstrainedPassageTime_le_constrainedPassageTime d hd hnk hω
      have hU_le : U ω ≤ ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω :=
        constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)
      have hsq : (T ω - U ω) ^ 2 ≤ (U ω) ^ 2 := by nlinarith
      have hU_sq : (U ω) ^ 2 ≤ (∑ i ∈ Finset.range n, t (horizEdge d hd i) ω) ^ 2 :=
        pow_le_pow_left₀ (h0.trans hTU) hU_le 2
      have hcs : (∑ i ∈ Finset.range n, t (horizEdge d hd i) ω) ^ 2 ≤
          (n : ℝ) * ∑ i ∈ Finset.range n, (t (horizEdge d hd i) ω) ^ 2 := by
        simpa [Finset.card_range] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ t (horizEdge d hd i) ω))
      have hrew : ∑ i ∈ Finset.range n, (t (horizEdge d hd i) ω) ^ 2 =
          ∑ i ∈ Finset.range n, if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hmem]
      rw [hrew] at hcs
      exact hsq.trans (hU_sq.trans hcs)
    · have heq : T ω = U ω := by simpa [Diff] using hmem
      simp [heq, hmem]
  have hterm_int : ∀ i : ℕ, Integrable
      (fun ω ↦ if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0) P := fun i ↦ by
    have hfun : (fun ω ↦ if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0) =
        Diff.indicator (fun ω ↦ (t (horizEdge d hd i) ω) ^ 2) := by
      ext ω; by_cases hmem : ω ∈ Diff <;> simp [hmem]
    rw [hfun]
    have hint2 : Integrable (fun ω ↦ (t (horizEdge d hd i) ω) ^ 2) P := by
      simpa using (ht_sq (horizEdge d hd i)).integrable_sq
    exact hint2.indicator hDiff_meas
  have hsum_int : Integrable (fun ω ↦ (n : ℝ) * ∑ i ∈ Finset.range n,
      (if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0)) P :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul _
  have hterm_bound : ∀ e : (intLatticeGraph d).edgeSet,
      ∫ ω, (if ω ∈ Diff then (t e ω) ^ 2 else 0) ∂P ≤ M ^ 2 * P.real Diff + η := by
    intro e
    let B : Ω → ℝ := fun ω ↦
      Diff.indicator (fun _ ↦ M ^ 2) ω + (if M ≤ t e ω then (t e ω) ^ 2 else 0)
    have ht2_int : Integrable (fun ω ↦ (t e ω) ^ 2) P := by
      simpa using (ht_sq e).integrable_sq
    have htail_int := integrable_if_le_sq (ht_meas e) (ht_sq e) M
    have hlhs_int : Integrable (fun ω ↦ if ω ∈ Diff then (t e ω) ^ 2 else 0) P := by
      have hfun : (fun ω ↦ if ω ∈ Diff then (t e ω) ^ 2 else 0) =
          Diff.indicator (fun ω ↦ (t e ω) ^ 2) := by
        ext ω; by_cases hmem : ω ∈ Diff <;> simp [hmem]
      rw [hfun]
      exact ht2_int.indicator hDiff_meas
    have hB_int : Integrable B P := ((integrable_const _).indicator hDiff_meas).add htail_int
    have hpt_e : ∀ᵐ ω ∂P, (if ω ∈ Diff then (t e ω) ^ 2 else 0) ≤ B ω := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      have h0 : 0 ≤ t e ω := hω e
      dsimp [B]
      by_cases hmem : ω ∈ Diff <;> by_cases hM_le : M ≤ t e ω
      · simp [hmem, hM_le, sq_nonneg M]
      · have hlt : t e ω < M := lt_of_not_ge hM_le
        have hsq : (t e ω) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hlt.le 2
        simp [hmem, hM_le, hsq]
      · simp [hmem, hM_le, sq_nonneg (t e ω)]
      · simp [hmem, hM_le]
    calc ∫ ω, (if ω ∈ Diff then (t e ω) ^ 2 else 0) ∂P
        ≤ ∫ ω, B ω ∂P := integral_mono_ae hlhs_int hB_int hpt_e
      _ = M ^ 2 * P.real Diff + ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P := by
          rw [integral_add ((integrable_const _).indicator hDiff_meas) htail_int,
            integral_indicator_const _ hDiff_meas, smul_eq_mul, mul_comm]
      _ ≤ M ^ 2 * P.real Diff + η := by gcongr; exact htail e
  calc variance (fun ω ↦ T ω - U ω) P
      ≤ ∫ ω, (T ω - U ω) ^ 2 ∂P := hvar_le
    _ ≤ ∫ ω, (n : ℝ) * ∑ i ∈ Finset.range n,
          (if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0) ∂P :=
        integral_mono_ae hTU_sq_int hsum_int hpt
    _ = (n : ℝ) * ∑ i ∈ Finset.range n,
          ∫ ω, (if ω ∈ Diff then (t (horizEdge d hd i) ω) ^ 2 else 0) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ ≤ (n : ℝ) * ∑ _i ∈ Finset.range n, (M ^ 2 * P.real Diff + η) := by
        gcongr with i _
        exact hterm_bound (horizEdge d hd i)
    _ = (n : ℝ) ^ 2 * (M ^ 2 * P.real Diff + η) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Section 3 Remark (hierarchy step 2)**: uniform square integrability of nonnegative measurable
edge weights implies both $L^2$ integrability and uniformly bounded second moments. -/
theorem bddAbove_sq_of_usi {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_nonneg : ∀ e, ∀ᵐ ω ∂P, 0 ≤ t e ω)
    (ht_usi : Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
      ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P) atTop (nhds 0)) :
    (∀ e, MemLp (t e) 2 P) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) := by
  obtain ⟨M, hM_sup⟩ := (ht_usi.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have hC_tail : ∀ e,
      ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P ≤ 1 := fun e ↦
    (le_iSup (fun e' : (intLatticeGraph d).edgeSet ↦
      ∫⁻ ω, (if M ≤ t e' ω then ENNReal.ofReal ((t e' ω) ^ 2) else 0) ∂P) e).trans hM_sup.le
  have hlint_le : ∀ e,
      ∫⁻ ω, ENNReal.ofReal ((t e ω) ^ 2) ∂P ≤ ENNReal.ofReal (M ^ 2) + 1 := fun e ↦ by
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((t e ω) ^ 2) ≤
        ENNReal.ofReal (M ^ 2) +
          (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) := by
      filter_upwards [ht_nonneg e] with ω hω
      by_cases hle : M ≤ t e ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
        exact le_add_left le_rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle), add_zero]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hω (le_of_not_ge hle) 2)
    calc ∫⁻ ω, ENNReal.ofReal ((t e ω) ^ 2) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (M ^ 2) +
            (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0)) ∂P :=
          lintegral_mono_ae hpt
      _ = ∫⁻ _ω, ENNReal.ofReal (M ^ 2) ∂P +
            ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (M ^ 2) +
            ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (M ^ 2) + 1 := by gcongr; exact hC_tail e
  have ht_sq : ∀ e, MemLp (t e) 2 P := fun e ↦ by
    rw [memLp_two_iff_integrable_sq_norm (ht_meas e).aestronglyMeasurable]
    refine ⟨((ht_meas e).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖‖t e ω‖ ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((t e ω) ^ 2) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (hlint_le e).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
  refine ⟨ht_sq, M ^ 2 + 1, ?_⟩
  rintro _ ⟨e, rfl⟩
  have ht2_int : Integrable (fun ω ↦ (t e ω) ^ 2) P := by simpa using (ht_sq e).integrable_sq
  have hof : ENNReal.ofReal (∫ ω, (t e ω) ^ 2 ∂P) ≤ ENNReal.ofReal (M ^ 2 + 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal ht2_int (ae_of_all _ fun ω ↦ sq_nonneg (t e ω)),
      ENNReal.ofReal_add (sq_nonneg M) zero_le_one, ENNReal.ofReal_one]
    exact hlint_le e
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof

/-- **Theorem 1(c), first part (uniform square integrability)**: under the hypotheses of Theorem 1,
if the edge passage times are uniformly square integrable, i.e.,
$\sup_e \mathbb{E}[t(e)^2 \mathbf{1}_{\{t(e) \ge M\}}] \to 0$ as $M \to \infty$, then
$\mathrm{Var}(T_n / n) \to 0$ as $n \to \infty$. -/
theorem tendsto_variance_unconstrainedPassageTime_div {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_usi : Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
      ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
      variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) / (n : ℝ)) P)
      atTop (nhds 0) := by
  obtain ⟨ht_sq, hμ₂⟩ :=
    bddAbove_sq_of_usi ht_meas
      (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e) ht_usi
  obtain ⟨M₂_bdd, hM₂_bdd⟩ := hμ₂
  obtain ⟨C_v, _, hvar_c⟩ :=
    exists_variance_constrainedPassageTime_le hd ht_meas ht_indep ht_pos ht_sq ⟨M₂_bdd, hM₂_bdd⟩
  obtain ⟨C₃, hC₃, htrunc⟩ :=
    exists_measureReal_unconstrained_ne_constrained_le hd ht_meas ht_indep ht_pos ht_sq
      ⟨M₂_bdd, hM₂_bdd⟩
  let tailSup : ℝ → ℝ := fun M ↦ (⨆ e : (intLatticeGraph d).edgeSet,
    ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P).toReal
  have htail_le : ∀ M : ℝ, ∀ e : (intLatticeGraph d).edgeSet,
      ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P ≤ tailSup M := fun M e ↦ by
    have hsup_ne_top : (⨆ e' : (intLatticeGraph d).edgeSet,
        ∫⁻ ω, (if M ≤ t e' ω then ENNReal.ofReal ((t e' ω) ^ 2) else 0) ∂P) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M₂_bdd)) (iSup_le fun e' ↦ ?_)
      rw [← ofReal_integral_if_le_sq (ht_meas e') (ht_sq e') M]
      exact ENNReal.ofReal_le_ofReal
        ((integral_if_le_sq_le_sq (ht_meas e') (ht_sq e') M).trans (hM₂_bdd ⟨e', rfl⟩))
    have hnn : 0 ≤ ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P :=
      integral_nonneg fun ω ↦ by split_ifs <;> simp [sq_nonneg]
    calc ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P
        = (ENNReal.ofReal (∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P)).toReal :=
          (ENNReal.toReal_ofReal hnn).symm
      _ = (∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P).toReal := by
          rw [ofReal_integral_if_le_sq (ht_meas e) (ht_sq e) M]
      _ ≤ tailSup M :=
          ENNReal.toReal_mono hsup_ne_top
            (le_iSup (fun e' : (intLatticeGraph d).edgeSet ↦
              ∫⁻ ω, (if M ≤ t e' ω then ENNReal.ofReal ((t e' ω) ^ 2) else 0) ∂P) e)
  let up : ℕ → ℝ := fun n ↦ 2 * ((1 / (n : ℝ) ^ 3 + tailSup (n : ℝ)) + C_v / (n : ℝ))
  have hup_tend : Tendsto up atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) atTop (nhds 0) := by
      simpa [Real.rpow_natCast] using tendsto_const_div_nat_rpow (by norm_num : (0 : ℝ) < 3) 1
    have h2 : Tendsto (fun n : ℕ ↦ tailSup (n : ℝ)) atTop (nhds 0) := by
      simpa [tailSup, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (ht_usi.comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun n : ℕ ↦ C_v / (n : ℝ)) atTop (nhds 0) := by
      simpa using tendsto_const_div_nat_rpow zero_lt_one C_v
    simpa [up] using (((h1.add h2).add h3).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend
    (Eventually.of_forall fun _ ↦ variance_nonneg _ _) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let k : ℕ := (⌈C₃⌉₊ + 1) * n ^ 5
  have hC₃_le_ceil : C₃ ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by push_cast; linarith)
  have hnk : n ≤ k := by
    have hn_le_n5 : n ≤ n ^ 5 := Nat.le_self_pow (by norm_num) n
    have h1_le : 1 ≤ ⌈C₃⌉₊ + 1 := by omega
    calc n ≤ n ^ 5 := hn_le_n5
      _ ≤ (⌈C₃⌉₊ + 1) * n ^ 5 := Nat.le_mul_of_pos_left _ h1_le
  have hk1 : 1 ≤ k := hn.trans hnk
  have hC₃n : C₃ * (n : ℝ) ≤ (k : ℝ) := by
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
    have h1 : C₃ * (n : ℝ) ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC₃_le_ceil (Nat.cast_nonneg _)
    have h2 : ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hn_le (by positivity)
    exact h1.trans (h2.trans_eq (by push_cast [k]; rfl))
  have hT2 : MemLp (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) 2 P :=
    memLp_unconstrainedPassageTime hd n ht_meas
      (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e) ht_sq
  have hU2 : MemLp (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) 2 P :=
    memLp_constrainedPassageTime hd n k ht_meas ht_sq
  have hsplit_eq : (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) =
      fun ω ↦ (unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        constrainedPassageTime d hd n k (fun e ↦ t e ω)) +
        constrainedPassageTime d hd n k (fun e ↦ t e ω) := by
    ext ω; ring
  have hvar_sum : variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P ≤
      2 * (variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        constrainedPassageTime d hd n k (fun e ↦ t e ω)) P +
        variance (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P) := by
    conv_lhs => rw [hsplit_eq]
    exact variance_add_le_two_mul (hT2.sub hU2) hU2
  have hvar_diff := variance_unconstrained_sub_constrained_le hd ht_meas ht_pos ht_sq hnk
    (htail_le (n : ℝ))
  have hP_le : P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
      constrainedPassageTime d hd n k (fun e ↦ t e ω)} ≤ C₃ / (k : ℝ) := htrunc hk1 hC₃n
  have hP_mul : (n : ℝ) ^ 2 * P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
      constrainedPassageTime d hd n k (fun e ↦ t e ω)} ≤ 1 / (n : ℝ) ^ 3 := by
    have hk_eq : (k : ℝ) = ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5 := by push_cast [k]; rfl
    calc (n : ℝ) ^ 2 * P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
          constrainedPassageTime d hd n k (fun e ↦ t e ω)}
        ≤ (n : ℝ) ^ 2 * (C₃ / (k : ℝ)) := mul_le_mul_of_nonneg_left hP_le (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * (((⌈C₃⌉₊ + 1 : ℕ) : ℝ) / (((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5)) := by
          rw [hk_eq]
          gcongr
      _ = 1 / (n : ℝ) ^ 3 := by
          have hceil_pos : (0 : ℝ) < ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) := by positivity
          field_simp [hceil_pos.ne', hn_pos.ne']
  have hvar_div_eq : variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) /
      (n : ℝ)) P =
      variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P / (n : ℝ) ^ 2 := by
    simp_rw [div_eq_mul_inv, variance_mul_const]
    ring
  rw [hvar_div_eq]
  have hvar_U := hvar_c hnk
  have hvar_diff_le : variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
      constrainedPassageTime d hd n k (fun e ↦ t e ω)) P ≤
      (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3 + tailSup (n : ℝ)) :=
    hvar_diff.trans (mul_le_mul_of_nonneg_left (add_le_add hP_mul le_rfl) (sq_nonneg _))
  calc variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P / (n : ℝ) ^ 2
      ≤ (2 * ((n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3 + tailSup (n : ℝ)) + C_v * (n : ℝ))) /
          (n : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right (hvar_sum.trans ?_) (sq_nonneg _)
        gcongr
    _ = 2 * ((1 / (n : ℝ) ^ 3 + tailSup (n : ℝ)) + C_v / (n : ℝ)) := by
        field_simp [hn_pos.ne']

private lemma rpow_bddAbove_sq_and_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {p : ℝ} (hp : 2 < p) (ht_lp : ∀ e, MemLp (t e) (ENNReal.ofReal p) P)
    (hμ_p : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ p ∂P)) :
    (∀ e, MemLp (t e) 2 P) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) ∧
      ∃ M_p : ℝ, 0 ≤ M_p ∧ (∀ e, ∫ ω, (t e ω) ^ p ∂P ≤ M_p) ∧
        ∀ {M : ℝ}, 0 < M → ∀ e,
          ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P ≤ M_p / M ^ (p - 2) := by
  have hp0 : 0 ≤ p := by linarith
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hp.le
  have ht_sq : ∀ e, MemLp (t e) 2 P := fun e ↦ (ht_lp e).mono_exponent h2_le_p
  obtain ⟨M₀, hM₀⟩ := hμ_p
  let M_p : ℝ := max M₀ 0
  have hM_p0 : 0 ≤ M_p := le_max_right _ _
  have hM_p_le : ∀ e, ∫ ω, (t e ω) ^ p ∂P ≤ M_p := fun e ↦
    (hM₀ ⟨e, rfl⟩).trans (le_max_left _ _)
  have htp_int : ∀ e, Integrable (fun ω ↦ (t e ω) ^ p) P := fun e ↦ by
    have hnorm := (ht_lp e).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0] at hnorm
    refine Integrable.congr hnorm ?_
    filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
    rw [Real.norm_of_nonneg (hω e)]
  have hbdd₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) := by
    refine ⟨1 + M_p, ?_⟩
    rintro _ ⟨e, rfl⟩
    have ht2_int : Integrable (fun ω ↦ (t e ω) ^ 2) P := by simpa using (ht_sq e).integrable_sq
    have hpt : ∀ᵐ ω ∂P, (t e ω) ^ 2 ≤ 1 + (t e ω) ^ p := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      have h0 : 0 ≤ t e ω := hω e
      by_cases h1 : t e ω ≤ 1
      · have : (t e ω) ^ 2 ≤ 1 := by nlinarith
        linarith [Real.rpow_nonneg h0 p]
      · have hgt : 1 ≤ t e ω := le_of_not_ge h1
        have hrpow : (t e ω) ^ (2 : ℝ) ≤ (t e ω) ^ p :=
          Real.rpow_le_rpow_of_exponent_le hgt hp.le
        rw [Real.rpow_two] at hrpow
        linarith
    calc ∫ ω, (t e ω) ^ 2 ∂P ≤ ∫ ω, (1 + (t e ω) ^ p) ∂P :=
          integral_mono_ae ht2_int ((integrable_const 1).add (htp_int e)) hpt
      _ = 1 + ∫ ω, (t e ω) ^ p ∂P := by
          rw [integral_add (integrable_const 1) (htp_int e), integral_const, probReal_univ,
            smul_eq_mul, mul_one]
      _ ≤ 1 + M_p := by linarith [hM_p_le e]
  refine ⟨ht_sq, hbdd₂, M_p, hM_p0, hM_p_le, ?_⟩
  intro M hM e
  have htail_int := integrable_if_le_sq (ht_meas e) (ht_sq e) M
  have hMpow_pos : 0 < M ^ (p - 2) := Real.rpow_pos_of_pos hM (p - 2)
  have hpt : ∀ᵐ ω ∂P,
      (if M ≤ t e ω then (t e ω) ^ 2 else 0) ≤ (t e ω) ^ p / M ^ (p - 2) := by
    filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
    have h0 : 0 ≤ t e ω := hω e
    by_cases hM_le : M ≤ t e ω
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hM_le), le_div_iff₀ hMpow_pos]
      have hx_pos : 0 < t e ω := hM.trans_le hM_le
      have hpow : M ^ (p - 2) ≤ (t e ω) ^ (p - 2) :=
        Real.rpow_le_rpow hM.le hM_le (by linarith)
      calc (t e ω) ^ 2 * M ^ (p - 2) ≤ (t e ω) ^ 2 * (t e ω) ^ (p - 2) :=
            mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = (t e ω) ^ (2 : ℝ) * (t e ω) ^ (p - 2) := by rw [Real.rpow_two]
        _ = (t e ω) ^ (2 + (p - 2)) := (Real.rpow_add hx_pos 2 (p - 2)).symm
        _ = (t e ω) ^ p := by ring_nf
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hM_le)]
      exact div_nonneg (Real.rpow_nonneg h0 p) hMpow_pos.le
  calc ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P
      ≤ ∫ ω, ((t e ω) ^ p / M ^ (p - 2)) ∂P :=
        integral_mono_ae htail_int ((htp_int e).div_const _) hpt
    _ = (∫ ω, (t e ω) ^ p ∂P) / M ^ (p - 2) := integral_div _ _
    _ ≤ M_p / M ^ (p - 2) := div_le_div_of_nonneg_right (hM_p_le e) hMpow_pos.le

/-- **Theorem 1(c), second part (bounded $p$-th moment, $p > 2$)**: under Theorem 1,
if $\sup_e \mathbb{E}[t(e)^p] < \infty$ for some $p > 2$, then $\mathrm{Var}(T_n) \le C n$ for a
constant $C > 0$ independent of $n$. -/
theorem exists_variance_unconstrainedPassageTime_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {p : ℝ} (hp : 2 < p) (ht_lp : ∀ e, MemLp (t e) (ENNReal.ofReal p) P)
    (hμ_p : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ p ∂P)) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄,
      variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P ≤ C * (n : ℝ) := by
  obtain ⟨ht_sq, hμ₂, M_p, hM_p0, _, htail⟩ :=
    rpow_bddAbove_sq_and_tail ht_meas ht_pos hp ht_lp hμ_p
  obtain ⟨C_v, _, hvar_c⟩ :=
    exists_variance_constrainedPassageTime_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨C₃, hC₃, htrunc⟩ :=
    exists_measureReal_unconstrained_ne_constrained_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  let q : ℕ := ⌈3 / (p - 2)⌉₊ + 1
  have hqp : (3 : ℝ) ≤ (q : ℝ) * (p - 2) := by
    have hp2 : 0 < p - 2 := by linarith
    have hceil : 3 / (p - 2) ≤ (q : ℝ) := (Nat.le_ceil _).trans (by dsimp [q]; push_cast; linarith)
    exact (div_le_iff₀ hp2).mp hceil
  refine ⟨2 * (1 + M_p + C_v), by positivity, fun {n} ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hae_zero : (fun ω ↦ unconstrainedPassageTime d hd 0 (fun e ↦ t e ω)) =ᵐ[P] 0 := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      have h0 := unconstrainedPassageTime_nonneg d hd 0 hω
      have hle := unconstrainedPassageTime_le_horizSum d hd 0 hω
      simp only [Finset.range_zero, Finset.sum_empty] at hle
      exact le_antisymm hle h0
    rw [variance_congr hae_zero, variance_zero]
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    let k : ℕ := (⌈C₃⌉₊ + 1) * n ^ (2 * q + 3)
    have hnk : n ≤ k := by
      have hpow : n ≤ n ^ (2 * q + 3) := Nat.le_self_pow (by omega) n
      have h1_le : 1 ≤ ⌈C₃⌉₊ + 1 := by omega
      exact hpow.trans (Nat.le_mul_of_pos_left _ h1_le)
    have hk1 : 1 ≤ k := hn.trans_le hnk
    have hC₃n : C₃ * (n : ℝ) ≤ (k : ℝ) := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (2 * q + 3) := by
        exact_mod_cast Nat.le_self_pow (by omega) n
      have hceil : C₃ ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by push_cast; linarith)
      have h1 : C₃ * (n : ℝ) ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
      have h2 : ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * q + 3) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
      exact h1.trans (h2.trans_eq (by push_cast [k]; rfl))
    let M : ℝ := (n : ℝ) ^ q
    have hM_pos : 0 < M := pow_pos hn_pos q
    have hM_pow : (n : ℝ) ^ 3 ≤ M ^ (p - 2) := by
      have h1 : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ ((q : ℝ) * (p - 2)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hqp
      have h3 : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) := by norm_cast
      have h2 : (n : ℝ) ^ ((q : ℝ) * (p - 2)) = M ^ (p - 2) := by
        dsimp [M]
        rw [← Real.rpow_natCast (n : ℝ) q, ← Real.rpow_mul hn_pos.le]
      rw [h3]
      exact h1.trans_eq h2
    have htail_n : ∀ e, ∫ ω, (if M ≤ t e ω then (t e ω) ^ 2 else 0) ∂P ≤ M_p / (n : ℝ) ^ 3 :=
      fun e ↦ (htail hM_pos e).trans (div_le_div_of_nonneg_left hM_p0 (by positivity) hM_pow)
    have hP_mul : M ^ 2 * P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
        constrainedPassageTime d hd n k (fun e ↦ t e ω)} ≤ 1 / (n : ℝ) ^ 3 := by
      have hP_le := htrunc hk1 hC₃n
      have hk_eq : (k : ℝ) = ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (2 * q) * (n : ℝ) ^ 3) := by
        push_cast [k]
        rw [pow_add]
      have hM_sq : M ^ 2 = (n : ℝ) ^ (2 * q) := by
        dsimp [M]; rw [← pow_mul]; congr 1; ring
      have hceil : C₃ ≤ ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by push_cast; linarith)
      have hceil_pos : (0 : ℝ) < ((⌈C₃⌉₊ + 1 : ℕ) : ℝ) := by positivity
      calc M ^ 2 * P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
            constrainedPassageTime d hd n k (fun e ↦ t e ω)}
          ≤ M ^ 2 * (C₃ / (k : ℝ)) := mul_le_mul_of_nonneg_left hP_le (sq_nonneg _)
        _ ≤ (n : ℝ) ^ (2 * q) *
              (((⌈C₃⌉₊ + 1 : ℕ) : ℝ) / (((⌈C₃⌉₊ + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (2 * q) *
                (n : ℝ) ^ 3))) := by
            rw [hM_sq, hk_eq]
            gcongr
        _ = 1 / (n : ℝ) ^ 3 := by
            field_simp [hceil_pos.ne', hn_pos.ne']
    have hT2 : MemLp (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) 2 P :=
      memLp_unconstrainedPassageTime hd n ht_meas
        (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e) ht_sq
    have hU2 : MemLp (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) 2 P :=
      memLp_constrainedPassageTime hd n k ht_meas ht_sq
    have hsplit_eq : (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) =
        fun ω ↦ (unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
          constrainedPassageTime d hd n k (fun e ↦ t e ω)) +
          constrainedPassageTime d hd n k (fun e ↦ t e ω) := by
      ext ω; ring
    have hvar_sum : variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P ≤
        2 * (variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
          constrainedPassageTime d hd n k (fun e ↦ t e ω)) P +
          variance (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P) := by
      conv_lhs => rw [hsplit_eq]
      exact variance_add_le_two_mul (hT2.sub hU2) hU2
    have hvar_diff : variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        constrainedPassageTime d hd n k (fun e ↦ t e ω)) P ≤ (1 + M_p) * (n : ℝ) := by
      have h0 := variance_unconstrained_sub_constrained_le hd ht_meas ht_pos ht_sq hnk
        htail_n
      have h1 : (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3 + M_p / (n : ℝ) ^ 3) = (1 + M_p) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have h2 : (1 + M_p) / (n : ℝ) ≤ (1 + M_p) * (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        nlinarith [show (1 : ℝ) ≤ (n : ℝ) * (n : ℝ) by nlinarith]
      exact h0.trans ((mul_le_mul_of_nonneg_left (add_le_add hP_mul le_rfl) (sq_nonneg _)).trans
        (h1 ▸ h2))
    have hvar_U := hvar_c hnk
    calc variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P
        ≤ 2 * ((1 + M_p) * (n : ℝ) + C_v * (n : ℝ)) := hvar_sum.trans (by gcongr)
      _ = 2 * (1 + M_p + C_v) * (n : ℝ) := by ring

/-- **Section 3 Remark (hierarchy step 1)**: uniform boundedness of the $p$-th moments ($p > 2$)
implies $L^2$ regularity, uniformly bounded second moments, and uniform square integrability. -/
theorem usi_of_memLp_rpow_bddAbove {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {p : ℝ} (hp : 2 < p) (ht_lp : ∀ e, MemLp (t e) (ENNReal.ofReal p) P)
    (hμ_p : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ p ∂P)) :
    (∀ e, MemLp (t e) 2 P) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) ∧
      Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
        ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P) atTop (nhds 0) := by
  obtain ⟨ht_sq, hbdd₂, M_p, _, _, htail⟩ :=
    rpow_bddAbove_sq_and_tail ht_meas ht_pos hp ht_lp hμ_p
  refine ⟨ht_sq, hbdd₂, ?_⟩
  have hu_tend : Tendsto (fun M : ℝ ↦ M_p / M ^ (p - 2)) atTop (nhds 0) := by
    have h0 : Tendsto (fun M : ℝ ↦ M ^ (-(p - 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < p - 2)
    have h1 : Tendsto (fun M : ℝ ↦ M_p * M ^ (-(p - 2))) atTop (nhds 0) := by
      simpa [mul_zero] using h0.const_mul M_p
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    dsimp only
    rw [Real.rpow_neg (by linarith), div_eq_mul_inv]
  have hu_enn : Tendsto (fun M : ℝ ↦ ENNReal.ofReal (M_p / M ^ (p - 2))) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hu_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_enn
    (Eventually.of_forall fun M ↦
      (zero_le : (0 : ℝ≥0∞) ≤ ∫⁻ ω, (if M ≤ t (horizEdge d hd 0) ω then
        ENNReal.ofReal ((t (horizEdge d hd 0) ω) ^ 2) else 0) ∂P).trans
        (le_iSup (fun e : (intLatticeGraph d).edgeSet ↦
          ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P)
          (horizEdge d hd 0)))
    (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  refine iSup_le fun e ↦ ?_
  rw [← ofReal_integral_if_le_sq (ht_meas e) (ht_sq e) M]
  exact ENNReal.ofReal_le_ofReal (htail (lt_of_lt_of_le zero_lt_one hM) e)

/-- **Section 3 Remark (i.i.d. specialization of uniform non-atomicity)**: for identically
distributed measurable edge passage times, the uniform small-weight condition
$\sup_e \mathbb{P}(t(e) \le \varepsilon) \to 0$ as $\varepsilon \downarrow 0$ is equivalent to
almost-sure strict positivity of the edge passage times. -/
theorem tendsto_iSup_le_iff_ae_pos_of_identDistrib {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_ident : ∀ e, IdentDistrib (t e) (t (horizEdge d hd 0)) P P) :
    Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔ ∀ᵐ ω ∂P, 0 < t (horizEdge d hd 0) ω := by
  let e₀ : (intLatticeGraph d).edgeSet := horizEdge d hd 0
  let _ : Nonempty (intLatticeGraph d).edgeSet := ⟨e₀⟩
  have hP_eq : ∀ ε : ℝ, ∀ e, P.real {ω | t e ω ≤ ε} = P.real {ω | t e₀ ω ≤ ε} := fun ε e ↦ by
    have hmeas_eq := (ht_ident e).measure_mem_eq (s := Iic ε) measurableSet_Iic
    change P (t e ⁻¹' Iic ε) = P (t e₀ ⁻¹' Iic ε) at hmeas_eq
    simp only [Measure.real]
    congr 1
  have hsup_eq : ∀ ε : ℝ,
      (⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε}) =
        P.real {ω | t e₀ ω ≤ ε} := fun ε ↦ by
    simp_rw [hP_eq ε]
    exact ciSup_const
  constructor
  · intro ht_pos
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
    have hle_zero : P.real {ω | t e₀ ω ≤ 0} ≤ 0 := by
      refine ge_of_tendsto ht_pos (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      rw [hsup_eq ε]
      exact measureReal_mono fun ω (hω : t e₀ ω ≤ 0) ↦ hω.trans (Set.mem_Ioi.mp hε).le
    have hreal_zero : P.real {ω | t e₀ ω ≤ 0} = 0 :=
      le_antisymm hle_zero measureReal_nonneg
    have hmeas_zero : P {ω | t e₀ ω ≤ 0} = 0 := by
      have h := (ENNReal.toReal_eq_zero_iff _).mp hreal_zero
      exact h.resolve_right (measure_ne_top P _)
    rw [ae_iff]
    convert hmeas_zero using 2
    ext ω
    simp [e₀]
  · intro ht_pos0
    have h_iInter_eq : (⋂ m : ℕ, t e₀ ⁻¹' Iic (1 / ((m : ℝ) + 1))) = t e₀ ⁻¹' Iic 0 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro h
        by_contra hlt
        have hpos : 0 < t e₀ ω := lt_of_not_ge hlt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact not_lt.mpr (h m) hm
      · intro h m
        exact h.trans (by positivity)
    have hP_zero : P (t e₀ ⁻¹' Iic 0) = 0 := by
      have h0 : P {ω | ¬ 0 < t e₀ ω} = 0 := ae_iff.mp ht_pos0
      convert h0 using 2
      ext ω
      simp [e₀]
    have hmeas_tend : Tendsto (fun m : ℕ ↦ P.real {ω | t e₀ ω ≤ 1 / ((m : ℝ) + 1)})
        atTop (nhds 0) := by
      have hm_lim := tendsto_measure_iInter_atTop
        (fun m : ℕ ↦ (ht_meas e₀ measurableSet_Iic).nullMeasurableSet)
        (fun i j hij ω (hω : t e₀ ω ≤ 1 / ((j : ℝ) + 1)) ↦
          hω.trans (one_div_le_one_div_of_le (by positivity) (by gcongr)))
        ⟨0, measure_ne_top P _⟩
      have hlim0 : P (⋂ m : ℕ, t e₀ ⁻¹' Iic (1 / ((m : ℝ) + 1))) = 0 := by
        rw [h_iInter_eq, hP_zero]
      rw [hlim0] at hm_lim
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_lim
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hmeas_tend.eventually (gt_mem_nhds hδ))
    have hm_val : P.real {ω | t e₀ ω ≤ 1 / ((m : ℝ) + 1)} < δ := hm m le_rfl
    have hinv_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hinv_pos] with ε hε
    rw [hsup_eq ε]
    have hle : P.real {ω | t e₀ ω ≤ ε} ≤ P.real {ω | t e₀ ω ≤ 1 / ((m : ℝ) + 1)} :=
      measureReal_mono fun ω (hω : t e₀ ω ≤ ε) ↦ hω.trans hε.2.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hle.trans_lt hm_val

/-- **Section 3 Remark (i.i.d. specialization)**: when all edge passage times are identically
distributed with `MemLp 2` and almost-sure strict positivity on a reference edge, all of the
Theorem 1 moment, uniform square integrability, and uniform non-atomicity hypotheses hold. -/
theorem usi_and_pos_of_identDistrib {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_ident : ∀ e, IdentDistrib (t e) (t (horizEdge d hd 0)) P P)
    (ht_pos0 : ∀ᵐ ω ∂P, 0 < t (horizEdge d hd 0) ω)
    (ht_sq0 : MemLp (t (horizEdge d hd 0)) 2 P) :
    (∀ e, MemLp (t e) 2 P) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) ∧
      Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
        ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P) atTop (nhds 0) ∧
      Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let e₀ : (intLatticeGraph d).edgeSet := horizEdge d hd 0
  let _ : Nonempty (intLatticeGraph d).edgeSet := ⟨e₀⟩
  have ht_sq : ∀ e, MemLp (t e) 2 P := fun e ↦ (ht_ident e).symm.memLp_snd ht_sq0
  have hsq_eq : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P = ∫ ω, (t e₀ ω) ^ 2 ∂P := fun e ↦
    (ht_ident e).sq.integral_eq
  have hbdd₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P) := by
    refine ⟨∫ ω, (t e₀ ω) ^ 2 ∂P, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact (hsq_eq e).le
  have htail_eq : ∀ M : ℝ, ∀ e,
      ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P =
        ENNReal.ofReal (∫ ω, (if M ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P) := fun M e ↦ by
    rw [← ofReal_integral_if_le_sq (ht_meas e) (ht_sq e) M]
    congr 1
    let g : ℝ → ℝ := fun x ↦ if M ≤ x then x ^ 2 else 0
    have hg_meas : Measurable g :=
      Measurable.ite measurableSet_Ici (measurable_id.pow_const 2) measurable_const
    exact ((ht_ident e).comp hg_meas).integral_eq
  have htail_nat : Tendsto (fun m : ℕ ↦ ∫ ω, (if (m : ℝ) ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P)
      atTop (nhds 0) := by
    let F : ℕ → Ω → ℝ := fun m ω ↦ if (m : ℝ) ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0
    have ht2_int : Integrable (fun ω ↦ (t e₀ ω) ^ 2) P := by simpa using ht_sq0.integrable_sq
    have hF_meas : ∀ m, AEStronglyMeasurable (F m) P := fun m ↦
      (Measurable.ite (ht_meas e₀ measurableSet_Ici) ((ht_meas e₀).pow_const 2)
        measurable_const).aestronglyMeasurable
    have hF_bound : ∀ m, ∀ᵐ ω ∂P, ‖F m ω‖ ≤ (t e₀ ω) ^ 2 := fun m ↦ ae_of_all _ fun ω ↦ by
      dsimp [F]
      split_ifs
      · exact (abs_of_nonneg (sq_nonneg (t e₀ ω))).le
      · rw [abs_zero]; exact sq_nonneg _
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ F m ω) atTop (nhds 0) :=
      ae_of_all _ fun ω ↦ by
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (t e₀ ω)
        refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
        have hlt : t e₀ ω < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr hm)
        simp [F, not_le.mpr hlt]
    simpa [F] using tendsto_integral_of_dominated_convergence (fun ω ↦ (t e₀ ω) ^ 2)
      hF_meas ht2_int hF_bound hF_lim
  have htail_real : Tendsto (fun M : ℝ ↦ ∫ ω, (if M ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htail_nat.eventually (gt_mem_nhds hη))
    refine ⟨(m : ℝ), fun M hM ↦ ?_⟩
    have hnn : 0 ≤ ∫ ω, (if M ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P :=
      integral_nonneg fun _ ↦ by split_ifs <;> simp [sq_nonneg _]
    have hmono : ∫ ω, (if M ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P ≤
        ∫ ω, (if (m : ℝ) ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P := by
      refine integral_mono (integrable_if_le_sq (ht_meas e₀) ht_sq0 M)
        (integrable_if_le_sq (ht_meas e₀) ht_sq0 (m : ℝ)) fun ω ↦ ?_
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 (hM.trans h1)
      · exact sq_nonneg _
      · rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hmono.trans_lt (hm m le_rfl)
  have htail_tend : Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
      ∫⁻ ω, (if M ≤ t e ω then ENNReal.ofReal ((t e ω) ^ 2) else 0) ∂P) atTop (nhds 0) := by
    have h0 : Tendsto (fun M : ℝ ↦
        ENNReal.ofReal (∫ ω, (if M ≤ t e₀ ω then (t e₀ ω) ^ 2 else 0) ∂P)) atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal htail_real
    refine h0.congr fun M ↦ ?_
    simp_rw [htail_eq M]
    exact iSup_const.symm
  exact ⟨ht_sq, hbdd₂, htail_tend,
    (tendsto_iSup_le_iff_ae_pos_of_identDistrib hd ht_meas ht_ident).mpr ht_pos0⟩

end VarianceAsymptotics

/-! ### Section 3: Non-i.i.d. Intended-Domain Non-Vacuity Witness -/

section NonIidWitness

/-- Edge-dependent marginal distribution on $\mathbb{R}$ for the lattice passage time witness:
uniform on $[2, 3]$ on the initial horizontal edge `horizEdge d hd 0`, and uniform on $[1, 2]$ on
every other edge of `SimpleGraph.intLatticeGraph d`. -/
noncomputable def nonIidEdgeMeasure (d : ℕ) (hd : 0 < d) (e : (intLatticeGraph d).edgeSet) :
    Measure ℝ :=
  let _ := Classical.propDecidable
  if e = horizEdge d hd 0 then volume.restrict (Icc (2 : ℝ) 3) else volume.restrict (Icc (1 : ℝ) 2)

/-- Definitional unfolding of `nonIidEdgeMeasure`. -/
lemma nonIidEdgeMeasure_def (d : ℕ) (hd : 0 < d) (e : (intLatticeGraph d).edgeSet) :
    nonIidEdgeMeasure d hd e =
      let _ := Classical.propDecidable
      if e = horizEdge d hd 0 then volume.restrict (Icc (2 : ℝ) 3)
      else volume.restrict (Icc (1 : ℝ) 2) := by
  rfl

/-- Every marginal `nonIidEdgeMeasure d hd e` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureNonIidEdgeMeasure (d : ℕ) (hd : 0 < d)
    (e : (intLatticeGraph d).edgeSet) :
    IsProbabilityMeasure (nonIidEdgeMeasure d hd e) := by
  refine ⟨?_⟩
  rw [nonIidEdgeMeasure_def]
  split_ifs <;> simp [Real.volume_Icc] <;> norm_num

/-- Infinite product probability measure on edge passage-time configurations
`(intLatticeGraph d).edgeSet → ℝ` with inhomogeneous marginals `nonIidEdgeMeasure d hd`. -/
noncomputable def nonIidLatticeMeasure (d : ℕ) (hd : 0 < d) :
    Measure ((intLatticeGraph d).edgeSet → ℝ) :=
  Measure.infinitePi (nonIidEdgeMeasure d hd)

/-- Definitional unfolding of `nonIidLatticeMeasure`. -/
lemma nonIidLatticeMeasure_def (d : ℕ) (hd : 0 < d) :
    nonIidLatticeMeasure d hd = Measure.infinitePi (nonIidEdgeMeasure d hd) := by
  rfl

/-- `nonIidLatticeMeasure d hd` is a probability measure on `(intLatticeGraph d).edgeSet → ℝ`. -/
instance instIsProbabilityMeasureNonIidLatticeMeasure (d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (nonIidLatticeMeasure d hd) := by
  rw [nonIidLatticeMeasure_def]
  infer_instance

/-- Coordinate passage time $t(e)(\omega) = \omega(e)$ on the product lattice space. -/
def nonIidPassageTime (d : ℕ) (e : (intLatticeGraph d).edgeSet)
    (ω : (intLatticeGraph d).edgeSet → ℝ) : ℝ :=
  ω e

/-- Definitional unfolding of `nonIidPassageTime`. -/
lemma nonIidPassageTime_def (d : ℕ) (e : (intLatticeGraph d).edgeSet)
    (ω : (intLatticeGraph d).edgeSet → ℝ) :
    nonIidPassageTime d e ω = ω e := by
  rfl

/-- Evaluating `nonIidPassageTime d e` at `ω` returns `ω e`. -/
@[simp, grind =]
theorem nonIidPassageTime_apply (d : ℕ) (e : (intLatticeGraph d).edgeSet)
    (ω : (intLatticeGraph d).edgeSet → ℝ) :
    nonIidPassageTime d e ω = ω e := by
  rfl

/-- The coordinate passage times `nonIidPassageTime d` under `nonIidLatticeMeasure d hd` are
genuinely non-identically distributed: `horizEdge d hd 0` and `horizEdge d hd 1` have distinct
laws. -/
theorem not_identDistrib_nonIidPassageTime (d : ℕ) (hd : 0 < d) :
    ¬ IdentDistrib (nonIidPassageTime d (horizEdge d hd 0))
        (nonIidPassageTime d (horizEdge d hd 1))
        (nonIidLatticeMeasure d hd) (nonIidLatticeMeasure d hd) := by
  intro h
  have hmem := h.measure_mem_eq (measurableSet_Icc (a := (2 : ℝ)) (b := 3))
  have hmp0 := measurePreserving_eval_infinitePi (nonIidEdgeMeasure d hd) (horizEdge d hd 0)
  have hmp1 := measurePreserving_eval_infinitePi (nonIidEdgeMeasure d hd) (horizEdge d hd 1)
  have hL : nonIidLatticeMeasure d hd
      (nonIidPassageTime d (horizEdge d hd 0) ⁻¹' Icc 2 3) = 1 := by
    have hpre : nonIidPassageTime d (horizEdge d hd 0) ⁻¹' Icc 2 3 =
        Function.eval (horizEdge d hd 0) ⁻¹' Icc 2 3 := rfl
    rw [hpre, nonIidLatticeMeasure_def, hmp0.measure_preimage measurableSet_Icc.nullMeasurableSet,
      nonIidEdgeMeasure_def, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  have hne10 : horizEdge d hd 1 ≠ horizEdge d hd 0 := fun heq ↦ by
    have := horizEdge_injective d hd heq
    omega
  have hR : nonIidLatticeMeasure d hd
      (nonIidPassageTime d (horizEdge d hd 1) ⁻¹' Icc 2 3) = 0 := by
    have hpre : nonIidPassageTime d (horizEdge d hd 1) ⁻¹' Icc 2 3 =
        Function.eval (horizEdge d hd 1) ⁻¹' Icc 2 3 := rfl
    rw [hpre, nonIidLatticeMeasure_def, hmp1.measure_preimage measurableSet_Icc.nullMeasurableSet,
      nonIidEdgeMeasure_def, ite_eq_right_of_eq_false _ _ (eq_false hne10),
      Measure.restrict_apply measurableSet_Icc]
    have hinter : Icc (2 : ℝ) 3 ∩ Icc (1 : ℝ) 2 = {2} := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
      · rintro rfl; norm_num
    rw [hinter, Real.volume_singleton]
  rw [hL, hR] at hmem
  exact one_ne_zero hmem

/-- On `(nonIidLatticeMeasure d hd, nonIidPassageTime d)`, every standing and $L^3$ hypothesis of
Theorem 1 (`\label{thm1}`(a), (b), (c)) holds jointly. -/
theorem nonIidPassageTime_satisfies_hypotheses (d : ℕ) (hd : 0 < d) :
    (∀ e, Measurable (nonIidPassageTime d e)) ∧
      iIndepFun (nonIidPassageTime d) (nonIidLatticeMeasure d hd) ∧
      Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
        (nonIidLatticeMeasure d hd).real {ω | nonIidPassageTime d e ω ≤ ε})
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ e, MemLp (nonIidPassageTime d e) (ENNReal.ofReal 3) (nonIidLatticeMeasure d hd)) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦
        ∫ ω, (nonIidPassageTime d e ω) ^ (3 : ℝ) ∂nonIidLatticeMeasure d hd) ∧
      (∀ e, MemLp (nonIidPassageTime d e) 2 (nonIidLatticeMeasure d hd)) ∧
      BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦
        ∫ ω, (nonIidPassageTime d e ω) ^ 2 ∂nonIidLatticeMeasure d hd) ∧
      Tendsto (fun M : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
        ∫⁻ ω, (if M ≤ nonIidPassageTime d e ω then
          ENNReal.ofReal ((nonIidPassageTime d e ω) ^ 2) else 0)
          ∂nonIidLatticeMeasure d hd) atTop (nhds 0) := by
  have hmeas : ∀ e, Measurable (nonIidPassageTime d e) := fun e ↦ measurable_pi_apply e
  have hindep : iIndepFun (nonIidPassageTime d) (nonIidLatticeMeasure d hd) := by
    rw [nonIidLatticeMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hae_Icc : ∀ e : (intLatticeGraph d).edgeSet,
      ∀ᵐ ω ∂nonIidLatticeMeasure d hd, nonIidPassageTime d e ω ∈ Icc (1 : ℝ) 3 := by
    intro e
    have hmp := measurePreserving_eval_infinitePi (nonIidEdgeMeasure d hd) e
    have hsub : ∀ᵐ x ∂nonIidEdgeMeasure d hd e, x ∈ Icc (1 : ℝ) 3 := by
      rw [nonIidEdgeMeasure_def]
      split_ifs
      · exact (ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩
      · exact (ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
    exact hmp.quasiMeasurePreserving.ae hsub
  have hpos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet,
      (nonIidLatticeMeasure d hd).real {ω | nonIidPassageTime d e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (⨆ e : (intLatticeGraph d).edgeSet,
          (nonIidLatticeMeasure d hd).real {ω | nonIidPassageTime d e ω ≤ ε}) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      have hzero : ∀ e : (intLatticeGraph d).edgeSet,
          (nonIidLatticeMeasure d hd).real {ω | nonIidPassageTime d e ω ≤ ε} = 0 := fun e ↦ by
        have hnull : nonIidLatticeMeasure d hd {ω | nonIidPassageTime d e ω ≤ ε} = 0 := by
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hae_Icc e))
          intro ⟨h1, _⟩
          have : ε < 1 := hε.2
          linarith [show nonIidPassageTime d e ω ≤ ε from hω]
        rw [Measure.real, hnull, ENNReal.toReal_zero]
      simp_rw [hzero]
      let _ : Nonempty (intLatticeGraph d).edgeSet := ⟨horizEdge d hd 0⟩
      exact ciSup_const
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlp3 : ∀ e, MemLp (nonIidPassageTime d e) (ENNReal.ofReal 3) (nonIidLatticeMeasure d hd) :=
    fun e ↦ MemLp.of_bound (hmeas e).aestronglyMeasurable 3
      ((hae_Icc e).mono fun ω hω ↦ by rw [Real.norm_of_nonneg (by linarith [hω.1])]; exact hω.2)
  have hμ3 : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦
      ∫ ω, (nonIidPassageTime d e ω) ^ (3 : ℝ) ∂nonIidLatticeMeasure d hd) := by
    refine ⟨27, ?_⟩
    rintro _ ⟨e, rfl⟩
    have hint : Integrable (fun ω ↦ (nonIidPassageTime d e ω) ^ (3 : ℝ))
        (nonIidLatticeMeasure d hd) := by
      have hn := (hlp3 e).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at hn
      exact Integrable.congr hn ((hae_Icc e).mono fun ω hω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (by linarith [hω.1])])
    calc ∫ ω, (nonIidPassageTime d e ω) ^ (3 : ℝ) ∂nonIidLatticeMeasure d hd
        ≤ ∫ _ω, (27 : ℝ) ∂nonIidLatticeMeasure d hd := by
          refine integral_mono_ae hint (integrable_const _) ((hae_Icc e).mono fun ω hω ↦ ?_)
          have h1 : (nonIidPassageTime d e ω) ^ (3 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow (by linarith [hω.1]) hω.2 (by norm_num)
          norm_num at h1 ⊢
          exact h1
      _ = 27 := by simp
  obtain ⟨hlp2, hμ2, husi⟩ := usi_of_memLp_rpow_bddAbove hd hmeas hpos (by norm_num) hlp3 hμ3
  exact ⟨hmeas, hindep, hpos, hlp3, hμ3, hlp2, hμ2, husi⟩

/-- Joint intended-domain instantiation of all parts of Theorem 1 (`\label{thm1}`(a), (b), (c)) on
the inhomogeneous non-i.i.d. lattice model `(nonIidLatticeMeasure d hd, nonIidPassageTime d)`. -/
theorem nonIidLattice_thm1_bounds (d : ℕ) (hd : 0 < d) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃n k : ℕ⦄, 1 ≤ n → n ≤ k →
      (1 - C₂ / (n : ℝ) ≤
        (nonIidLatticeMeasure d hd).real
          {ω | C₁ * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω) ∧
            unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω) ≤
              constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω) ∧
            constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω) ≤ C₂ * (n : ℝ)}) ∧
      variance (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω))
        (nonIidLatticeMeasure d hd) ≤ C₂ * (n : ℝ) ∧
      (C₁ * (n : ℝ) ≤ ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω)
          ∂nonIidLatticeMeasure d hd ∧
        ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω)
          ∂nonIidLatticeMeasure d hd ≤
          ∫ ω, constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω)
            ∂nonIidLatticeMeasure d hd ∧
        ∫ ω, constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω)
          ∂nonIidLatticeMeasure d hd ≤ C₂ * (n : ℝ))) ∧
    (∃ C₃ > 0, ∀ ⦃n k : ℕ⦄, 1 ≤ k → C₃ * (n : ℝ) ≤ (k : ℝ) →
      (nonIidLatticeMeasure d hd).real
        {ω | unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω) ≠
          constrainedPassageTime d hd n k (fun e ↦ nonIidPassageTime d e ω)} ≤ C₃ / (k : ℝ)) ∧
    (∀ᵐ ω ∂nonIidLatticeMeasure d hd, Tendsto (fun n : ℕ ↦
      (unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω) -
        ∫ ω', unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω')
          ∂nonIidLatticeMeasure d hd) / (n : ℝ)) atTop (nhds 0)) ∧
    Tendsto (fun n : ℕ ↦ variance (fun ω ↦
      unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω) / (n : ℝ))
      (nonIidLatticeMeasure d hd)) atTop (nhds 0) ∧
    (∃ C > 0, ∀ ⦃n : ℕ⦄,
      variance (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ nonIidPassageTime d e ω))
        (nonIidLatticeMeasure d hd) ≤ C * (n : ℝ)) := by
  obtain ⟨hmeas, hindep, hpos, hlp3, hμ3, hlp2, hμ2, husi⟩ :=
    nonIidPassageTime_satisfies_hypotheses d hd
  exact ⟨exists_passageTime_linear_bounds hd hmeas hindep hpos hlp2 hμ2,
    exists_measureReal_unconstrained_ne_constrained_le hd hmeas hindep hpos hlp2 hμ2,
    tendsto_unconstrainedPassageTime_sub_expectation_div_ae hd hmeas hindep hpos hlp2 hμ2,
    tendsto_variance_unconstrainedPassageTime_div hd hmeas hindep hpos husi,
    exists_variance_unconstrainedPassageTime_le hd hmeas hindep hpos (by norm_num) hlp3 hμ3⟩

end NonIidWitness

end Papers.arxiv_2301_04800
