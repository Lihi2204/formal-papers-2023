module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li and Giuseppe Caire,
"On the State Estimation Error of \"Beam-Pointing\" Channels: The Binary Case",
arXiv:2305.00544 (v1), https://arxiv.org/abs/2305.00544.
Original paper copyright (c) 2023 Siyao Li and Giuseppe Caire, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2305_00544.Strategy
public import Papers.arxiv_2305_00544.RandomizedStrategy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Intended-Domain Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

Concrete instantiations of the binary beam-pointing (BBP) channel model with in-block memory
and one-unit delayed feedback, verifying joint satisfiability of the main theorem hypotheses and
exhibiting explicit counterexamples on genuine BBP channels for each compiled-source discrepancy.

## Main declarations

- `Papers.«arxiv-2305.00544».nonvacuity_M4_L2_B2`: concrete non-vacuity witness for
  $M = 4, L = 2, B = 2$ (single-block strategy and 3-block encoder with uniform binary message
  prior achieving $D = 0$).
- `Papers.«arxiv-2305.00544».nonvacuity_M8_L2_B4_divisible`: concrete divisible-schedule witness
  for $M = 8, L = 2, B = 4$ with positive minimum distortion $D = 1$ and $c_0 = 4, c_1 = 2$.
- `Papers.«arxiv-2305.00544».nonvacuity_randomized_and_remark1`: concrete witness verifying
  peak-cost feasibility, exact distortion $D = 1$, and state symmetry for
  `uniformAdaptiveBeamStrategy 8 2 4`, Remark 1 realizability for $M = 5, B = 5/2, c = 3/2$,
  and the all-zero output mass identity for `adaptiveBeamStrategy 8 2 4`.
- `Papers.«arxiv-2305.00544».erratum1_peak_ck_intermediate_counterexample`: counterexample on a
  genuine peak-constrained BBP strategy ($M = 4, L = 2, B = 1$) showing $M P_{Y_1}(1) = 2 > 1$
  in `\eqref{eq:peak-ck}` while $c_1 = 1 \le 1$.
- `Papers.«arxiv-2305.00544».erratum2_fractional_card_counterexample`: counterexample
  ($M = 4, L = 3, B = 2$ and odd $M = 5, L = 2, B = 2$) showing $c_k / 2^{L - 1 - k} \notin
  \mathbb{Z}$ in Section III-B / `\eqref{eq:betaj-i}` while integer-rounded `adaptiveBeamStrategy`
  achieves exact minimum distortion.
- `Papers.«arxiv-2305.00544».erratum3_remark1_upper_bound_counterexample`: counterexample
  ($L = 1, M = 5, B = 2, c = 4$) showing $1 \le c \le M - 1$ violates $c \le B$ in Remark 1.
- `Papers.«arxiv-2305.00544».erratum4_bound_transmission_set_counterexample`: concrete trace
  ($M = 3, L = 2$) with $y_1 = 1$ and $\mathcal{B}_1^e \not\subseteq
  \mathcal{B}_{y^1}(\underline{x}^1)$ where $|\mathcal{B}_{y^2}(\underline{x}^2)| = 1 < 2$,
  reversing `\eqref{eq:bound-transmission-set}`.
- `Papers.«arxiv-2305.00544».erratum5_noninteger_peak_counterexample`: counterexample
  ($M = 4, L = 2, B = 3/2$) showing unrounded `peakDistortionFormula 4 2 (3/2) = 1/4 < 1/2`,
  whereas every strategy satisfying $b(\underline{x}_j) \le 3/2$ has distortion $\ge 1/2$.

## Source correspondence

Corresponds to concrete instantiations and compiled-source discrepancy checks for Section II
(`\label{def:C-Dmax}`), Section III-A (`\eqref{eq:peak-ck}`, `\label{thm:min-dis}`, Remark 1),
and Section III-B (`\eqref{eq:bound-transmission-set}`, `\eqref{eq:betaj-i}`) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators ENNReal

/-! ### Helper Evaluation Lemmas -/

private lemma peakDistortion_M4_L2_B2 : peakDistortionFormula 4 2 2 = 0 := by
  rw [peakDistortionFormula_eq_closedForm 4 2 (by norm_num)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

private lemma peakDistortion_M8_L2_B4 : peakDistortionFormula 8 2 4 = 1 := by
  rw [peakDistortionFormula_eq_closedForm 8 2 (by norm_num)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

private lemma peakDistortion_M4_L2_B1 : peakDistortionFormula 4 2 1 = 1 / 2 := by
  rw [peakDistortionFormula_eq_closedForm 4 2 (by norm_num)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

private lemma peakDistortion_M4_L2_B3half : peakDistortionFormula 4 2 (3 / 2) = 1 / 4 := by
  rw [peakDistortionFormula_eq_closedForm 4 2 (by norm_num)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Uniform binary message distribution on `Fin 2`. -/
@[expose] def uniformFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- Uniform 4-ary message distribution on `Fin 4`. -/
@[expose] def uniformFin4PMF : PMF (Fin 4) :=
  PMF.ofFintype (fun _ ↦ (4 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness for `M = 4, L = 2, B = 2`:
`adaptiveBeamStrategy 4 2 2` and `adaptiveMultiBlockEncoder (Fin 2) 4 2 3 2` satisfy the peak
cost budget `2` and attain the exact minimum distortion `0`. -/
theorem nonvacuity_M4_L2_B2 :
    WithinPeakCost (adaptiveBeamStrategy 4 2 2) 2 ∧
    strategyDistortion (by decide : 0 < 4) (adaptiveBeamStrategy 4 2 2) = 0 ∧
    peakDistortionFormula 4 2 2 = 0 ∧
    (∀ i j w yPrev x,
      x ∈ ((adaptiveMultiBlockEncoder (Fin 2) 4 2 3 2).encode i j w yPrev).support →
        inputCost x ≤ 2) ∧
    avgBlockDistortion (by decide : 0 < 4) uniformFin2PMF
      (adaptiveMultiBlockEncoder (Fin 2) 4 2 3 2) hammingOneHotDist
      (bayesBlockEstimator 4 2 3 hammingOneHotDist) = 0 := by
  refine ⟨withinPeakCost_adaptiveBeamStrategy 4 2 2, ?_, peakDistortion_M4_L2_B2,
    adaptiveMultiBlockEncoder_withinPeakCost (Fin 2) 4 2 3 2, ?_⟩
  · rw [strategyDistortion_adaptiveBeamStrategy (by decide : 0 < 4)]
    exact peakDistortion_M4_L2_B2
  · have havg := avgBlockDistortion_adaptiveMultiBlockEncoder (L := 2)
      (by decide : 0 < 4) (by decide : 0 < 3) uniformFin2PMF 2
    simpa [peakDistortion_M4_L2_B2] using havg

/-- Concrete divisible-schedule witness for `M = 8, L = 2, B = 4` with positive minimum
distortion `1`: `intOptSeq 8 4 0 = 4`, `intOptSeq 8 4 1 = 2`, both first-hit masses match
`intOptSeq`, and both single-block and multi-block strategies achieve exact distortion `1`. -/
theorem nonvacuity_M8_L2_B4_divisible :
    intOptSeq 8 4 0 = 4 ∧
    intOptSeq 8 4 1 = 2 ∧
    firstHitMass (adaptiveBeamStrategy 8 2 4) ⟨0, by decide⟩ = 4 ∧
    firstHitMass (adaptiveBeamStrategy 8 2 4) ⟨1, by decide⟩ = 2 ∧
    strategyDistortion (by decide : 0 < 8) (adaptiveBeamStrategy 8 2 4) = 1 ∧
    peakDistortionFormula 8 2 4 = 1 ∧
    avgBlockDistortion (by decide : 0 < 8) uniformFin4PMF
      (adaptiveMultiBlockEncoder (Fin 4) 8 2 2 4) hammingOneHotDist
      (bayesBlockEstimator 8 2 2 hammingOneHotDist) = 1 := by
  have hc0 : intOptSeq 8 4 0 = 4 := by
    rw [intOptSeq_def, intOptRem_zero]
    norm_num
  have hr1 : intOptRem 8 4 1 = 4 := by
    rw [intOptRem_succ, intOptRem_zero, hc0]
  have hc1 : intOptSeq 8 4 1 = 2 := by
    rw [intOptSeq_def, hr1]
    norm_num
  have hdvd0 : 2 ^ (2 - 1 - 0) ∣ intOptSeq 8 4 0 := by
    rw [hc0]
    norm_num
  have hdvd1 : 2 ^ (2 - 1 - 1) ∣ intOptSeq 8 4 1 := by
    rw [hc1]
    norm_num
  refine ⟨hc0, hc1, ?_, ?_, ?_, peakDistortion_M8_L2_B4, ?_⟩
  · rw [divisible_firstHitMass_eq ⟨0, by decide⟩ hdvd0, hc0]
    norm_num
  · rw [divisible_firstHitMass_eq ⟨1, by decide⟩ hdvd1, hc1]
    norm_num
  · rw [strategyDistortion_adaptiveBeamStrategy (by decide : 0 < 8)]
    exact peakDistortion_M8_L2_B4
  · have havg := avgBlockDistortion_adaptiveMultiBlockEncoder (L := 2)
      (by decide : 0 < 8) (by decide : 0 < 2) uniformFin4PMF 4
    simpa [peakDistortion_M8_L2_B4] using havg

/-- Concrete intended-domain witness for the randomized uniform-subset strategy
(`M = 8, L = 2, K = 4`), Remark 1 non-integer first-hit mass realizability
(`M = 5, L = 1, B = 5/2, c = 3/2`), and the all-zero output probability identity
(`M = 8, L = 2, B = 4`). -/
theorem nonvacuity_randomized_and_remark1 :
    WithinPeakCost (uniformAdaptiveBeamStrategy 8 2 4) 4 ∧
    strategyDistortion (by decide : 0 < 8) (uniformAdaptiveBeamStrategy 8 2 4) = 1 ∧
    (∀ s s' : OneHotState 8, ∀ ySeq : Fin 2 → Fin 2,
      condOutputProb (uniformAdaptiveBeamStrategy 8 2 4) s ySeq =
        condOutputProb (uniformAdaptiveBeamStrategy 8 2 4) s' ySeq) ∧
    (∃ strat : CausalStrategy 5 1,
      WithinRealPeakCost strat (5 / 2 : ℝ) ∧
      firstHitMass strat 0 = 3 / 2 ∧
      strategyDistortion (by decide : 0 < 5) strat = 6 / 5) ∧
    (∑ xSeq : Fin 2 → InputVec 8,
      (singleBlockXYPMF (by decide : 0 < 8) (adaptiveBeamStrategy 8 2 4)
        (xSeq, allZeroSeq 2)).toReal) = 1 / 4 := by
  refine ⟨withinPeakCost_uniformAdaptiveBeamStrategy 8 2 4, ?_, ?_, ?_, ?_⟩
  · rw [strategyDistortion_uniformAdaptiveBeamStrategy (by decide : 0 < 8)]
    exact peakDistortion_M8_L2_B4
  · intro s s' ySeq
    exact condOutputProb_uniformAdaptiveBeamStrategy_eq s s' ySeq
  · have hfloor52 : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    have hc2 : (3 / 2 : ℝ) ≤ min (⌊(5 / 2 : ℝ)⌋₊ : ℝ) ((5 : ℝ) - 1) := by
      rw [hfloor52]
      norm_num
    obtain ⟨strat, hpeak, hmass, hdist, hform⟩ :=
      remark1_realizable_optimal_strategy (by decide : 1 < 5)
        (by norm_num : (1 : ℝ) ≤ 5 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) hc2
    refine ⟨strat, hpeak, hmass, ?_⟩
    rw [hdist, hform]
    norm_num
  · have hc0 : intOptSeq 8 4 0 = 4 := by
      rw [intOptSeq_def, intOptRem_zero]
      norm_num
    have hr1 : intOptRem 8 4 1 = 4 := by
      rw [intOptRem_succ, intOptRem_zero, hc0]
    have hc1 : intOptSeq 8 4 1 = 2 := by
      rw [intOptSeq_def, hr1]
      norm_num
    rw [allZeroMass_adaptiveBeamStrategy (by decide : 0 < 8), Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hc0, hc1]
    norm_num

/-! ### Erratum 1: Intermediate Marginal Bound in `\eqref{eq:peak-ck}` -/

/-- Single-beam input vector probing direction `0` in `[4]`. -/
@[expose] def erratum1Input0 : InputVec 4 :=
  indicatorInput {⟨0, by decide⟩}

/-- Single-beam input vector probing direction `1` in `[4]`. -/
@[expose] def erratum1Input1 : InputVec 4 :=
  indicatorInput {⟨1, by decide⟩}

/-- Constructive causal strategy on `M = 4, L = 2` probing beam `0` at step `0`, then
re-probing beam `0` if `y₀ = 1` and probing beam `1` if `y₀ = 0`. -/
@[expose] def erratum1Strategy : CausalStrategy 4 2 :=
  fun j _ yPrev ↦
    if h : j.1 = 0 then PMF.pure erratum1Input0
    else if yPrev ⟨0, Nat.pos_of_ne_zero h⟩ = 1 then PMF.pure erratum1Input0
    else PMF.pure erratum1Input1

private def erratum1TraceInputs (ySeq : Fin 2 → Fin 2) : Fin 2 → InputVec 4 :=
  fun j ↦
    if j.1 = 0 then erratum1Input0
    else if ySeq ⟨0, by decide⟩ = 1 then erratum1Input0
    else erratum1Input1

private lemma erratum1Strategy_of_zero {j : Fin 2} (hj : j.1 = 0)
    (xPrev : Fin j.1 → InputVec 4) (yPrev : Fin j.1 → Fin 2) :
    erratum1Strategy j xPrev yPrev = PMF.pure erratum1Input0 := by
  simp [erratum1Strategy, hj]

private lemma erratum1Strategy_of_one {j : Fin 2} (hj : j.1 = 1)
    (xPrev : Fin j.1 → InputVec 4) (yPrev : Fin j.1 → Fin 2) :
    erratum1Strategy j xPrev yPrev =
      if yPrev ⟨0, by omega⟩ = 1 then PMF.pure erratum1Input0 else PMF.pure erratum1Input1 := by
  simp [erratum1Strategy, hj]

private lemma causalCondProb_erratum1Strategy (xSeq : Fin 2 → InputVec 4) (ySeq : Fin 2 → Fin 2) :
    causalCondProb erratum1Strategy xSeq ySeq =
      if xSeq = erratum1TraceInputs ySeq then 1 else 0 := by
  rw [causalCondProb_def, Fin.prod_univ_two]
  have h0 :
      (erratum1Strategy 0
        (fun r : Fin (0 : Fin 2).1 ↦ xSeq ⟨r.1, lt_trans r.2 (0 : Fin 2).2⟩)
        (fun r : Fin (0 : Fin 2).1 ↦ ySeq ⟨r.1, lt_trans r.2 (0 : Fin 2).2⟩)
        (xSeq 0)).toReal =
      if xSeq 0 = erratum1TraceInputs ySeq 0 then 1 else 0 := by
    have hR : erratum1TraceInputs ySeq 0 = erratum1Input0 := by
      simp [erratum1TraceInputs]
    rw [erratum1Strategy_of_zero rfl, hR, PMF.pure_apply]
    split_ifs <;> simp
  have h1 :
      (erratum1Strategy 1
        (fun r : Fin (1 : Fin 2).1 ↦ xSeq ⟨r.1, lt_trans r.2 (1 : Fin 2).2⟩)
        (fun r : Fin (1 : Fin 2).1 ↦ ySeq ⟨r.1, lt_trans r.2 (1 : Fin 2).2⟩)
        (xSeq 1)).toReal =
      if xSeq 1 = erratum1TraceInputs ySeq 1 then 1 else 0 := by
    rw [erratum1Strategy_of_one rfl]
    have hR : erratum1TraceInputs ySeq 1 =
        if ySeq 0 = 1 then erratum1Input0 else erratum1Input1 := by
      simp [erratum1TraceInputs]
    rw [hR]
    change ((if ySeq 0 = 1 then PMF.pure erratum1Input0 else PMF.pure erratum1Input1)
        (xSeq 1)).toReal =
      if xSeq 1 = (if ySeq 0 = 1 then erratum1Input0 else erratum1Input1) then 1 else 0
    by_cases hy : ySeq 0 = 1
    · simp only [hy, ↓reduceIte, PMF.pure_apply]
      split_ifs <;> simp
    · simp only [hy, ↓reduceIte, PMF.pure_apply]
      split_ifs <;> simp
  rw [h0, h1]
  by_cases hx : xSeq = erratum1TraceInputs ySeq
  · simp [hx]
  · have hex : xSeq 0 ≠ erratum1TraceInputs ySeq 0 ∨
        xSeq 1 ≠ erratum1TraceInputs ySeq 1 := by
      by_contra hboth
      push Not at hboth
      apply hx
      funext j
      fin_cases j
      · exact hboth.1
      · exact hboth.2
    rcases hex with hne0 | hne1
    · simp [hx, hne0]
    · simp [hx, hne1]

private lemma sum_erratum1_candidateBeams (ySeq : Fin 2 → Fin 2) :
    (∑ xSeq : Fin 2 → InputVec 4,
      causalCondProb erratum1Strategy xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)) =
    ((candidateBeams (erratum1TraceInputs ySeq) ySeq).card : ℝ) := by
  simp_rw [causalCondProb_erratum1Strategy]
  have hsum :
      (∑ xSeq : Fin 2 → InputVec 4,
        (if xSeq = erratum1TraceInputs ySeq then (1 : ℝ) else 0) *
          ((candidateBeams xSeq ySeq).card : ℝ)) =
      ∑ xSeq : Fin 2 → InputVec 4,
        if erratum1TraceInputs ySeq = xSeq then
          ((candidateBeams (erratum1TraceInputs ySeq) ySeq).card : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
    split_ifs with h1 h2 h2
    · subst h1
      rw [one_mul]
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · rw [zero_mul]
  rw [hsum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma indicatorInput_eq_one_iff {M : ℕ} (A : Finset (Fin M)) (m : Fin M) :
    indicatorInput A m = 1 ↔ m ∈ A := by
  rw [← mem_activeBeams, activeBeams_indicatorInput]

private lemma indicatorInput_apply_eq {M : ℕ} (A : Finset (Fin M)) (m : Fin M) :
    indicatorInput A m = if m ∈ A then 1 else 0 := by
  split_ifs with hm
  · exact (indicatorInput_eq_one_iff A m).mpr hm
  · have hne : indicatorInput A m ≠ 1 := fun h1 ↦ hm ((indicatorInput_eq_one_iff A m).mp h1)
    have hlt : (indicatorInput A m).1 < 2 := (indicatorInput A m).isLt
    have hne1 : (indicatorInput A m).1 ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
    exact Fin.ext (by omega)

private lemma card_erratum1_trace_11 :
    (candidateBeams (erratum1TraceInputs (fun _ ↦ 1)) (fun _ ↦ 1)).card = 1 := by
  have hset :
      candidateBeams (erratum1TraceInputs (fun _ ↦ 1)) (fun _ ↦ 1) = {⟨0, by decide⟩} := by
    ext m
    rw [mem_candidateBeams, Finset.mem_singleton]
    fin_cases m <;>
      simp [erratum1TraceInputs, erratum1Input0, indicatorInput_apply_eq]
  rw [hset, Finset.card_singleton]

private lemma card_erratum1_trace_01 :
    let y01 : Fin 2 → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
    (candidateBeams (erratum1TraceInputs y01) y01).card = 1 := by
  intro y01
  have hset : candidateBeams (erratum1TraceInputs y01) y01 = {⟨1, by decide⟩} := by
    ext m
    rw [mem_candidateBeams, Finset.mem_singleton]
    fin_cases m <;>
      simp [y01, erratum1TraceInputs, erratum1Input0, erratum1Input1, indicatorInput_apply_eq,
        Fin.forall_fin_two]
  rw [hset, Finset.card_singleton]

/-- **Erratum 1 counterexample (`\eqref{eq:peak-ck}`, line 438)**:
`erratum1Strategy` is a valid causal strategy on `M = 4, L = 2` satisfying peak Hamming weight
budget `1`, yet $M P_{Y_1}(y_1 = 1) = 4 \cdot (1/4 + 1/4) = 2 > 1 = B_{\mathrm{peak}}$,
refuting the intermediate inequality $M P_{Y_k}(y_k = 1) \le B_{\mathrm{peak}}$ for $k \ge 2$
while confirming that the outer bound $c_1 = 1 \le 1 = B_{\mathrm{peak}}$ holds. -/
theorem erratum1_peak_ck_intermediate_counterexample :
    WithinPeakCost erratum1Strategy 1 ∧
    (4 : ℝ) * (∑ ySeq : Fin 2 → Fin 2,
      if ySeq ⟨1, by decide⟩ = 1 then
        ∑ xSeq : Fin 2 → InputVec 4,
          (singleBlockXYPMF (by decide : 0 < 4) erratum1Strategy (xSeq, ySeq)).toReal
      else 0) = 2 ∧
    firstHitMass erratum1Strategy ⟨1, by decide⟩ = 1 := by
  have hpeak : WithinPeakCost erratum1Strategy 1 := by
    rw [withinPeakCost_def]
    intro j xPrev yPrev x hx
    fin_cases j
    · rw [erratum1Strategy_of_zero rfl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rw [erratum1Input0, inputCost_indicatorInput, Finset.card_singleton]
    · rw [erratum1Strategy_of_one rfl] at hx
      by_cases hy : yPrev ⟨0, by decide⟩ = 1
      · simp only [hy, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        rw [erratum1Input0, inputCost_indicatorInput, Finset.card_singleton]
      · simp only [hy, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        rw [erratum1Input1, inputCost_indicatorInput, Finset.card_singleton]
  let y01 : Fin 2 → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
  let y11 : Fin 2 → Fin 2 := fun _ ↦ 1
  have hfilter :
      (Finset.univ.filter fun ySeq : Fin 2 → Fin 2 ↦ ySeq ⟨1, by decide⟩ = 1) =
        {y01, y11} := by
    ext ySeq
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hy1⟩
      rcases Fin.exists_fin_two.mp ⟨ySeq ⟨0, by decide⟩, rfl⟩ with hy0 | hy0
      · left
        funext j
        fin_cases j
        · exact hy0
        · exact hy1
      · right
        funext j
        fin_cases j
        · exact hy0
        · exact hy1
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, rfl⟩
  have hne01_11 : y01 ≠ y11 := by
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [y01, y11] at h0
  have hxy_eval : ∀ ySeq : Fin 2 → Fin 2,
      (4 : ℝ) * (∑ xSeq : Fin 2 → InputVec 4,
        (singleBlockXYPMF (by decide : 0 < 4) erratum1Strategy (xSeq, ySeq)).toReal) =
      ((candidateBeams (erratum1TraceInputs ySeq) ySeq).card : ℝ) := by
    intro ySeq
    have hterm : ∀ xSeq : Fin 2 → InputVec 4,
        (4 : ℝ) * (singleBlockXYPMF (by decide : 0 < 4) erratum1Strategy (xSeq, ySeq)).toReal =
        causalCondProb erratum1Strategy xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ) := by
      intro xSeq
      rw [toReal_singleBlockXYPMF_eq_card_mul]
      ring
    rw [Finset.mul_sum]
    simp_rw [hterm]
    exact sum_erratum1_candidateBeams ySeq
  have hmarg :
      (4 : ℝ) * (∑ ySeq : Fin 2 → Fin 2,
        if ySeq ⟨1, by decide⟩ = 1 then
          ∑ xSeq : Fin 2 → InputVec 4,
            (singleBlockXYPMF (by decide : 0 < 4) erratum1Strategy (xSeq, ySeq)).toReal
        else 0) = 2 := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair hne01_11, mul_add, hxy_eval y01,
      hxy_eval y11]
    have hc01 : (candidateBeams (erratum1TraceInputs y01) y01).card = 1 :=
      card_erratum1_trace_01
    have hc11 : (candidateBeams (erratum1TraceInputs y11) y11).card = 1 :=
      card_erratum1_trace_11
    rw [hc01, hc11]
    norm_num
  have hfirst1 : firstHitMass erratum1Strategy ⟨1, by decide⟩ = 1 := by
    rw [firstHitMass_def]
    have hfh : firstHitSeqs 2 ⟨1, by decide⟩ = {y01} := by
      ext ySeq
      rw [mem_firstHitSeqs, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, ho⟩
        funext j
        fin_cases j
        · exact hz ⟨0, by decide⟩ (by decide)
        · exact ho
      · rintro rfl
        refine ⟨?_, rfl⟩
        intro r hr
        fin_cases r
        · rfl
        · simp at hr
    rw [hfh, Finset.sum_singleton, sum_erratum1_candidateBeams y01]
    have hc01 : (candidateBeams (erratum1TraceInputs y01) y01).card = 1 :=
      card_erratum1_trace_01
    rw [hc01, Nat.cast_one]
  exact ⟨hpeak, hmarg, hfirst1⟩

/-! ### Erratum 2: Non-Integrality of $c_k / 2^{L - 1 - k}$ in Section III-B -/

/-- **Erratum 2 counterexample (Section III-B lines 521–522 and `\eqref{eq:betaj-i}`, line 538)**:
For `M = 4, L = 3, B = 2` (even when `M` is a power of two), `optSeq 4 2 0 / 2^(3 - 1 - 0) = 1/2`
is non-integral (and for odd `M = 5, L = 2, B = 2`, `optSeq 5 2 1 = 3/2` is non-integral), so
integer candidate-set cardinalities $|\mathcal{B}_{y^L}(\underline{x}^L)|$ cannot equal
$c_k / 2^{L - 1 - k}$ in general; meanwhile, integer-rounded `adaptiveBeamStrategy` remains
well-defined, feasible, and achieves exact `peakDistortionFormula`. -/
theorem erratum2_fractional_card_counterexample :
    optSeq 4 2 0 / (2 : ℝ) ^ (3 - 1 - 0) = 1 / 2 ∧
    (∀ n : ℕ, (n : ℝ) ≠ optSeq 4 2 0 / (2 : ℝ) ^ (3 - 1 - 0)) ∧
    (∀ ySeq ∈ firstHitSeqs 3 ⟨0, by decide⟩,
      ((candidateBeams (adaptiveBlockInputs 4 3 2 ySeq) ySeq).card : ℝ) ≠
        optSeq 4 2 0 / (2 : ℝ) ^ (3 - 1 - 0)) ∧
    optSeq 5 2 1 = 3 / 2 ∧
    (∀ n : ℕ, (n : ℝ) ≠ optSeq 5 2 1) ∧
    WithinPeakCost (adaptiveBeamStrategy 4 3 2) 2 ∧
    strategyDistortion (by decide : 0 < 4) (adaptiveBeamStrategy 4 3 2) =
      peakDistortionFormula 4 3 2 ∧
    WithinPeakCost (adaptiveBeamStrategy 5 2 2) 2 ∧
    strategyDistortion (by decide : 0 < 5) (adaptiveBeamStrategy 5 2 2) =
      peakDistortionFormula 5 2 2 := by
  have hc0_4 : optSeq 4 2 0 = 2 := by
    rw [optSeq_def, optRem_zero]
    norm_num
  have hval_4 : optSeq 4 2 0 / (2 : ℝ) ^ (3 - 1 - 0) = 1 / 2 := by
    rw [hc0_4]
    norm_num
  have hnotnat_4 : ∀ n : ℕ, (n : ℝ) ≠ optSeq 4 2 0 / (2 : ℝ) ^ (3 - 1 - 0) := by
    intro n hn
    rw [hval_4] at hn
    rcases le_or_gt n 0 with hn0 | hn1
    · have : n = 0 := Nat.eq_zero_of_le_zero hn0
      subst this
      norm_num at hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
  have hr1_5 : optRem 5 2 1 = 3 := by
    rw [optRem_succ, optRem_zero]
    norm_num
  have hc1_5 : optSeq 5 2 1 = 3 / 2 := by
    rw [optSeq_def, hr1_5]
    norm_num
  have hnotnat_5 : ∀ n : ℕ, (n : ℝ) ≠ optSeq 5 2 1 := by
    intro n hn
    rw [hc1_5] at hn
    rcases le_or_gt n 1 with hn1 | hn2
    · have hle : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
      linarith
    · have hge : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
  refine ⟨hval_4, hnotnat_4, ?_, hc1_5, hnotnat_5,
    withinPeakCost_adaptiveBeamStrategy 4 3 2,
    strategyDistortion_adaptiveBeamStrategy (by decide : 0 < 4),
    withinPeakCost_adaptiveBeamStrategy 5 2 2,
    strategyDistortion_adaptiveBeamStrategy (by decide : 0 < 5)⟩
  · intro ySeq _
    exact hnotnat_4 (candidateBeams (adaptiveBlockInputs 4 3 2 ySeq) ySeq).card

/-! ### Erratum 3: Remark 1 Upper Bound Missing $\min(B_{\mathrm{peak}}, M - 1)$ -/

/-- **Erratum 3 counterexample (Remark 1, line 504)**:
When $L = 1, M = 5$, and $B_{\mathrm{peak}} = 2$, the value $c = 4$ satisfies the paper's stated
range $1 \le c \le M - 1$, yet violates the peak cost bound $c \le B_{\mathrm{peak}}$ and cannot
be realized as `firstHitMass strat 0` by any strategy `strat` with `WithinPeakCost strat 2`. -/
theorem erratum3_remark1_upper_bound_counterexample :
    (1 : ℝ) ≤ 4 ∧
    (4 : ℝ) ≤ (5 : ℝ) - 1 ∧
    ¬ ((4 : ℝ) ≤ min (2 : ℝ) ((5 : ℝ) - 1)) ∧
    ∀ strat : CausalStrategy 5 1, WithinPeakCost strat 2 →
      firstHitMass strat 0 ≠ 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro strat hpeak hmass
  have hle := firstHitMass_le_peak strat hpeak 0
  norm_num at hle
  linarith

/-! ### Erratum 4: Inequality Direction in `\eqref{eq:bound-transmission-set}` -/

/-- Input sequence on `M = 3, L = 2` probing `{0}` at step `0` and `{0, 1}` at step `1`. -/
@[expose] def erratum4XSeq : Fin 2 → InputVec 3 :=
  fun j ↦
    if j.1 = 0 then indicatorInput {⟨0, by decide⟩}
    else indicatorInput {⟨0, by decide⟩, ⟨1, by decide⟩}

/-- All-ones output sequence on `L = 2`. -/
@[expose] def erratum4YSeq : Fin 2 → Fin 2 := fun _ ↦ 1

/-- **Erratum 4 counterexample (`\eqref{eq:bound-transmission-set}`, line 516)**:
For $M = 3, L = 2$, probing $\{0\}$ at step $0$ ($y_0 = 1$, so $\mathcal{B}_{y^1} = \{0\}$) and
probing $\{0, 1\} \not\subseteq \{0\}$ at step $1$ ($y_1 = 1$) yields surviving candidate set
cardinality $|\mathcal{B}_{y^2}(\underline{x}^2)| = 1$, strictly smaller than the right-hand side
$y_1 |\mathcal{B}_1^e| + (1 - y_1)(|\mathcal{B}_{y^1}| - |\mathcal{B}_1^e|) = 2$. -/
theorem erratum4_bound_transmission_set_counterexample :
    erratum4YSeq ⟨1, by decide⟩ = 1 ∧
    (prefixCandidateBeams 2 erratum4XSeq erratum4YSeq).card = 1 ∧
    ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ) *
        ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ) +
      (1 - ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ)) *
        (((prefixCandidateBeams 1 erratum4XSeq erratum4YSeq).card : ℝ) -
          ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ)) = 2 ∧
    ((prefixCandidateBeams 2 erratum4XSeq erratum4YSeq).card : ℝ) <
      ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ) *
        ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ) +
      (1 - ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ)) *
        (((prefixCandidateBeams 1 erratum4XSeq erratum4YSeq).card : ℝ) -
          ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ)) := by
  have hcand2 : prefixCandidateBeams 2 erratum4XSeq erratum4YSeq = {⟨0, by decide⟩} := by
    ext m
    rw [mem_prefixCandidateBeams, Finset.mem_singleton]
    fin_cases m <;>
      simp [erratum4XSeq, erratum4YSeq, indicatorInput_apply_eq, Fin.forall_fin_two]
  have hcard2 : (prefixCandidateBeams 2 erratum4XSeq erratum4YSeq).card = 1 := by
    rw [hcand2, Finset.card_singleton]
  have hact1 : (activeBeams (erratum4XSeq ⟨1, by decide⟩)).card = 2 := by
    have hx1 :
        erratum4XSeq ⟨1, by decide⟩ =
          indicatorInput ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)) := by
      simp [erratum4XSeq]
    rw [hx1, activeBeams_indicatorInput]
    decide
  have hrhs :
      ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ) *
          ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ) +
        (1 - ((erratum4YSeq ⟨1, by decide⟩).1 : ℝ)) *
          (((prefixCandidateBeams 1 erratum4XSeq erratum4YSeq).card : ℝ) -
            ((activeBeams (erratum4XSeq ⟨1, by decide⟩)).card : ℝ)) = 2 := by
    have hy1 : (erratum4YSeq ⟨1, by decide⟩).1 = 1 := rfl
    rw [hy1, hact1]
    norm_num
  refine ⟨rfl, hcard2, hrhs, ?_⟩
  rw [hcard2, hrhs]
  norm_num

/-! ### Erratum 5: Floor Adjustment $\lfloor B_{\mathrm{peak}} \rfloor$ for Real Peak Budgets -/

/-- **Erratum 5 counterexample (Definition 2 line 310 and Theorem 1 `\eqref{eq:b0s-peak}`)**:
For $M = 4, L = 2$, and non-integer real peak budget $B_{\mathrm{peak}} = 3/2$, the unrounded
formula evaluates to `peakDistortionFormula 4 2 (3/2) = 1/4`, whereas every strategy satisfying
$b(\underline{X}_j) \le 3/2$ has integer Hamming weights $\le \lfloor 3/2 \rfloor = 1$ and incurs
distortion at least `peakDistortionFormula 4 2 1 = 1/2`
(attained by `adaptiveBeamStrategy 4 2 1`). -/
theorem erratum5_noninteger_peak_counterexample :
    peakDistortionFormula 4 2 (3 / 2) = 1 / 4 ∧
    peakDistortionFormula 4 2 (⌊(3 / 2 : ℝ)⌋₊ : ℝ) = 1 / 2 ∧
    peakDistortionFormula 4 2 (3 / 2) < peakDistortionFormula 4 2 (⌊(3 / 2 : ℝ)⌋₊ : ℝ) ∧
    WithinRealPeakCost (adaptiveBeamStrategy 4 2 ⌊(3 / 2 : ℝ)⌋₊) (3 / 2) ∧
    strategyDistortion (by decide : 0 < 4) (adaptiveBeamStrategy 4 2 ⌊(3 / 2 : ℝ)⌋₊) = 1 / 2 ∧
    ∀ strat : CausalStrategy 4 2, WithinRealPeakCost strat (3 / 2) →
      (1 / 2 : ℝ) ≤ strategyDistortion (by decide : 0 < 4) strat := by
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨peakDistortion_M4_L2_B3half, ?_, ?_,
    withinRealPeakCost_adaptiveBeamStrategy 4 2 (by norm_num), ?_, ?_⟩
  · rw [hfloor, Nat.cast_one]
    exact peakDistortion_M4_L2_B1
  · rw [peakDistortion_M4_L2_B3half, hfloor, Nat.cast_one, peakDistortion_M4_L2_B1]
    norm_num
  · rw [strategyDistortion_adaptiveBeamStrategy (by decide : 0 < 4), hfloor, Nat.cast_one]
    exact peakDistortion_M4_L2_B1
  · intro strat hpeak
    have hconv := converse_strategyDistortion (by decide : 0 < 4) strat (by norm_num) hpeak
    rw [hfloor, Nat.cast_one, peakDistortion_M4_L2_B1] at hconv
    exact hconv

end Papers.arxiv_2305_00544
