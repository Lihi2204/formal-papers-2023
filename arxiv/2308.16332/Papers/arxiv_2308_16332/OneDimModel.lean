module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marsha Berger, Andrew Giuliani, "A new
   provably stable weighted state redistribution algorithm", arXiv:2308.16332v2,
   https://arxiv.org/abs/2308.16332v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.StateRedistribution
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# One-Dimensional Cut-Cell Weighted State Redistribution Model

Formalization of the 1D cut-cell model problem, conservation/monotonicity analysis, pre-merging,
SSP-RK2 stability (reusing `ExplicitHeun.heunStep` and `RungeKutta.gottlieb_shu_osher_ssp`), and
neighborhood slope limiters from Berger–Giuliani (*A new provably stable weighted state
redistribution algorithm*, `main.tex`, Sections 2, 3, 3.1, and 3.2).

## Main declarations

- **Two-cell merging-right (`main.tex:93–198`)**: `mergeRightW`, `mergeRightM`, `oneSmallCellVol`,
  `mergeRightWeight`, `mergeRightFluxUpdate`, `mergeRightUpwindStep`, `mergeRight_vol_zero`,
  `mergeRight_vol_one`, `mergeRight_neighborhoodAvg_zero`, `mergeRight_neighborhoodAvg_one`,
  `mergeRight_stateRedistribute_zero`, `mergeRight_stateRedistribute_one`, `mergeRight_cons_eq`,
  `mergeRight_cons_of_wts`, `mergeRight_line160_erratum_counterexample`, `mergeRight_simple_eq`,
  `mergeRight_mem_Icc`, `mergeRight_mem_Icc_targetOne`, `mergeRight_mem_Icc_targetHalf`,
  `mergeRight_cellMerging_eq`, `mergeRight_cellMerging_mem_Icc`,
  `mergeRight_origSRD_nonmonotone_witness`, `mergeRight_alphaBeta_nonmonotone_witness`.
- **1D merging-left, threshold weights, pre-merging (`main.tex:199–250`, `341–368`)**:
  `mergeLeftW`, `mergeLeftM`, `oneDimCellVol`, `mergeLeftWeight`,
  `thresholdRedistWeight_eq_card_sub_one`, `thresholdRedistWeight_mergeLeft_eq`,
  `mergeLeftVol_zero`, `mergeLeftVol_neg_one`, `mergeLeftVol_of_ne`,
  `mergeLeft_neighborhoodAvg_zero`, `mergeLeft_neighborhoodAvg_neg_one`,
  `mergeLeft_neighborhoodAvg_of_ne`, `mergeLeft_stateRedistribute_neg_one`,
  `mergeLeft_stateRedistribute_of_ne`, `oneDimUpwindUpdate`, `mergeLeftUStep`,
  `mergeLeft_simple_eq`, `mergeLeft_direct_nonmonotone_witness`, `premergeState`,
  `printedPremerge`, `premergeState_conserves`, `premergeState_mem_Icc`,
  `premerge_erratum_counterexample`.
- **Base upwind properties and `Q`-space monotonicity (`main.tex:216–226`, `381–413`)**:
  `oneDimBaseUpwind_mem_Icc`, `oneDimCutUpwind_mem_Icc`, `oneDimCutUpwind_nonmonotone_witness`,
  `mergeLeftQStep`, `mergeLeftQStep_apply`, `mergeLeftQStep_mem_Icc`,
  `mergeLeftQStep_mem_Icc_monotoneWeights`, `mergeLeftQStep_mem_Icc_targetHalf`,
  `mergeLeftQStep_mem_Icc_origSRD`, `mergeLeftQStep_origSRD_nonmonotone_witness`,
  `mergeLeftQSeq`, `mergeLeftUSeq`, `mergeLeftUSeq_mem_Icc`,
  `mergeLeftUStep_sum_Icc_conservation`.
- **SSP-RK2 and neighborhood slope limiters (`main.tex:511–541`)**:
  `sspRk2Alpha`, `sspRk2Beta`, `heunStep_eq_rk2_midpoint`, `heunStep_eq_shuOsherStages_two`,
  `heunStep_convex_le`, `heunStep_mem_Icc`, `heunStep_tvd`, `minmod3`,
  `minmod3_eq_ite`, `weightedNeighborhoodCentroid`, `neighborhoodSlopeL1`, `neighborhoodSlopeL2`,
  `oneDimCutCellCenter`, `mergeLeft_centroid_eval`, `mergeLeft_centroid_diff_zero_neg_one`,
  `mergeLeft_centroid_diff_ge_half`, `neighborhoodSlopeL2_abs_le`,
  `neighborhoodSlopeL1_unbounded_backward_quotient`,
  `neighborhoodSlopeL1_ne_neighborhoodSlopeL2_witness`.

## Source correspondence

- `main.tex`: Section 2 (`\label{sec:simpleEx}`, lines 93–250),
  Section 3 (`\label{sec:MLA123}`, lines 341–413), Subsection 3.2 (lines 511–541).

## Formalization notes

- `main.tex:160`: `α U_0^{n+1} + U_1^{n+1} = α U_0^n + U_1^n + f_{3/2}^n - f_{-1/2}^n` omits `λ`
  and reverses the flux-difference sign relative to `main.tex:147–148`
  (`mergeRight_line160_erratum_counterexample`).
- `main.tex:344–349` (Eq. (4.1)): prints `U^0 = \widehat{Q}^{\mathrm{init}}_j`,
  omitting the outer sum over `j ∈ W_i` (`premerge_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open NumericalAnalysis NumericalAnalysis.FiniteVolume

private lemma mem_Icc_of_two_weights {c1 c2 u1 u2 lo hi : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsum : c1 + c2 = 1)
    (h1 : u1 ∈ Set.Icc lo hi) (h2 : u2 ∈ Set.Icc lo hi) :
    c1 * u1 + c2 * u2 ∈ Set.Icc lo hi := by
  have hlo1 := mul_le_mul_of_nonneg_left h1.1 hc1
  have hlo2 := mul_le_mul_of_nonneg_left h2.1 hc2
  have hhi1 := mul_le_mul_of_nonneg_left h1.2 hc1
  have hhi2 := mul_le_mul_of_nonneg_left h2.2 hc2
  have hlo : (c1 + c2) * lo = lo := by rw [hsum, one_mul]
  have hhi : (c1 + c2) * hi = hi := by rw [hsum, one_mul]
  exact ⟨by linarith, by linarith⟩

private lemma mem_Icc_of_three_weights {V c1 c2 c3 u1 u2 u3 lo hi : ℝ}
    (hV : 0 < V) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hsum : c1 + c2 + c3 = V)
    (h1 : u1 ∈ Set.Icc lo hi) (h2 : u2 ∈ Set.Icc lo hi) (h3 : u3 ∈ Set.Icc lo hi) :
    (c1 * u1 + c2 * u2 + c3 * u3) / V ∈ Set.Icc lo hi := by
  have hlo1 := mul_le_mul_of_nonneg_left h1.1 hc1
  have hlo2 := mul_le_mul_of_nonneg_left h2.1 hc2
  have hlo3 := mul_le_mul_of_nonneg_left h3.1 hc3
  have hhi1 := mul_le_mul_of_nonneg_left h1.2 hc1
  have hhi2 := mul_le_mul_of_nonneg_left h2.2 hc2
  have hhi3 := mul_le_mul_of_nonneg_left h3.2 hc3
  have hloV : V * lo = c1 * lo + c2 * lo + c3 * lo := by rw [← hsum]; ring
  have hhiV : V * hi = c1 * hi + c2 * hi + c3 * hi := by rw [← hsum]; ring
  exact ⟨(le_div_iff₀ hV).mpr (by linarith), (div_le_iff₀ hV).mpr (by linarith)⟩

/-! ### 1. Two-Cell Merging-Right Model (`main.tex:93–198`) -/

section MergingRight

/-- Update neighborhood set `W_i` for the 2-cell 1D merging-right model. -/
def mergeRightW (i : Fin 2) : Finset (Fin 2) := if i = 0 then {0} else {0, 1}
theorem mergeRightW_def (i : Fin 2) : mergeRightW i = if i = 0 then {0} else {0, 1} := rfl
@[simp, grind =] theorem mergeRightW_zero : mergeRightW 0 = {0} := rfl
@[simp, grind =] theorem mergeRightW_one : mergeRightW 1 = {0, 1} := rfl

/-- Merging neighborhood set `M_j` for the 2-cell 1D merging-right model. -/
def mergeRightM (j : Fin 2) : Finset (Fin 2) := if j = 0 then {0, 1} else {1}
theorem mergeRightM_def (j : Fin 2) : mergeRightM j = if j = 0 then {0, 1} else {1} := rfl
@[simp, grind =] theorem mergeRightM_zero : mergeRightM 0 = {0, 1} := rfl
@[simp, grind =] theorem mergeRightM_one : mergeRightM 1 = {1} := rfl

/-- Exact reciprocity between `mergeRightW` and `mergeRightM` on `Fin 2`. -/
theorem mergeRightW_mem_iff_mergeRightM_mem (i j : Fin 2) :
    j ∈ mergeRightW i ↔ i ∈ mergeRightM j := by fin_cases i <;> fin_cases j <;> decide

/-- Nondimensional cell volumes for the 2-cell 1D small-cell model: `0 ↦ α`, `1 ↦ 1`. -/
def oneSmallCellVol (α : ℝ) (i : Fin 2) : ℝ := if i = 0 then α else 1
theorem oneSmallCellVol_def (α : ℝ) (i : Fin 2) :
    oneSmallCellVol α i = if i = 0 then α else 1 := rfl
@[simp, grind =] theorem oneSmallCellVol_zero (α : ℝ) : oneSmallCellVol α 0 = α := rfl
@[simp, grind =] theorem oneSmallCellVol_one (α : ℝ) : oneSmallCellVol α 1 = 1 := rfl

/-- Weight matrix `w_{i, j}` for the 2-cell 1D merging-right model (`w_{0,1} = 0`). -/
def mergeRightWeight (w00 w10 w11 : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then if j = 0 then w00 else 0 else if j = 0 then w10 else w11
theorem mergeRightWeight_def (w00 w10 w11 : ℝ) (i j : Fin 2) :
    mergeRightWeight w00 w10 w11 i j =
      if i = 0 then if j = 0 then w00 else 0 else if j = 0 then w10 else w11 := rfl
@[simp, grind =] theorem mergeRightWeight_zero_zero (w00 w10 w11 : ℝ) :
    mergeRightWeight w00 w10 w11 0 0 = w00 := rfl
@[simp, grind =] theorem mergeRightWeight_zero_one (w00 w10 w11 : ℝ) :
    mergeRightWeight w00 w10 w11 0 1 = 0 := rfl
@[simp, grind =] theorem mergeRightWeight_one_zero (w00 w10 w11 : ℝ) :
    mergeRightWeight w00 w10 w11 1 0 = w10 := rfl
@[simp, grind =] theorem mergeRightWeight_one_one (w00 w10 w11 : ℝ) :
    mergeRightWeight w00 w10 w11 1 1 = w11 := rfl

/-- Weighted neighborhood volume `\widehat{V}_0 = w_{0,0} α + w_{1,0}` for merging right. -/
theorem mergeRight_vol_zero (w00 w10 w11 α : ℝ) :
    weightedNeighborhoodVol mergeRightM (mergeRightWeight w00 w10 w11) (oneSmallCellVol α) 0 =
      w00 * α + w10 := by
  rw [weightedNeighborhoodVol_def, mergeRightM_zero, Finset.sum_pair (by decide)]; simp

/-- Weighted neighborhood volume `\widehat{V}_1 = w_{1,1}` for merging right. -/
theorem mergeRight_vol_one (w00 w10 w11 α : ℝ) :
    weightedNeighborhoodVol mergeRightM (mergeRightWeight w00 w10 w11) (oneSmallCellVol α) 1 =
      w11 := by
  rw [weightedNeighborhoodVol_def, mergeRightM_one, Finset.sum_singleton]; simp

/-- Explicit neighborhood average `\widehat{Q}_0` for the 2-cell merging-right model. -/
theorem mergeRight_neighborhoodAvg_zero {w00 w10 w11 α : ℝ} (hV0 : w00 * α + w10 ≠ 0)
    (Uhat : Fin 2 → ℝ) :
    neighborhoodAvg mergeRightM (mergeRightWeight w00 w10 w11) (oneSmallCellVol α) Uhat 0 =
      (w00 * α * Uhat 0 + w10 * Uhat 1) / (w00 * α + w10) := by
  have hvol := mergeRight_vol_zero w00 w10 w11 α
  have hsmul := weightedNeighborhoodVol_smul_neighborhoodAvg
    (M := mergeRightM) (w := mergeRightWeight w00 w10 w11) (V := oneSmallCellVol α)
    (j := 0) (by rwa [hvol]) Uhat
  rw [hvol, mergeRightM_zero, Finset.sum_pair (by decide)] at hsmul
  simp only [mergeRightWeight_zero_zero, mergeRightWeight_one_zero,
    oneSmallCellVol_zero, oneSmallCellVol_one, smul_eq_mul, mul_one] at hsmul
  rw [eq_div_iff hV0]; linarith

/-- Explicit neighborhood average `\widehat{Q}_1 = \widehat{U}_1` when `w_{1,1} ≠ 0`. -/
theorem mergeRight_neighborhoodAvg_one {w00 w10 w11 α : ℝ} (hw11 : w11 ≠ 0)
    (Uhat : Fin 2 → ℝ) :
    neighborhoodAvg mergeRightM (mergeRightWeight w00 w10 w11) (oneSmallCellVol α) Uhat 1 =
      Uhat 1 := by
  rw [neighborhoodAvg_def, mergeRight_vol_one, mergeRightM_one, Finset.sum_singleton]
  simp only [mergeRightWeight_one_one, oneSmallCellVol_one, smul_eq_mul, mul_one]
  rw [← mul_assoc, inv_mul_cancel₀ hw11, one_mul]

/-- Explicit state redistribution on small cell `0` for the 2-cell merging-right model. -/
theorem mergeRight_stateRedistribute_zero (w00 w10 w11 : ℝ) (Q : Fin 2 → ℝ) :
    stateRedistribute mergeRightW (mergeRightWeight w00 w10 w11) Q 0 = w00 * Q 0 := by
  rw [stateRedistribute_def, mergeRightW_zero, Finset.sum_singleton]; simp

/-- Explicit state redistribution on full cell `1` for the 2-cell merging-right model. -/
theorem mergeRight_stateRedistribute_one (w00 w10 w11 : ℝ) (Q : Fin 2 → ℝ) :
    stateRedistribute mergeRightW (mergeRightWeight w00 w10 w11) Q 1 = w10 * Q 0 + w11 * Q 1 := by
  rw [stateRedistribute_def, mergeRightW_one, Finset.sum_pair (by decide)]; simp

/-- Base finite-volume flux update on the 2-cell model problem (`lam = Δt / h`). -/
noncomputable def mergeRightFluxUpdate (α lam fm fmid fp : ℝ) (U : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then U 0 - (lam / α) * (fmid - fm) else U 1 - lam * (fp - fmid)
theorem mergeRightFluxUpdate_def (α lam fm fmid fp : ℝ) (U : Fin 2 → ℝ) (i : Fin 2) :
    mergeRightFluxUpdate α lam fm fmid fp U i =
      if i = 0 then U 0 - (lam / α) * (fmid - fm) else U 1 - lam * (fp - fmid) := rfl
@[simp, grind =] theorem mergeRightFluxUpdate_zero (α lam fm fmid fp : ℝ) (U : Fin 2 → ℝ) :
    mergeRightFluxUpdate α lam fm fmid fp U 0 = U 0 - (lam / α) * (fmid - fm) := rfl
@[simp, grind =] theorem mergeRightFluxUpdate_one (α lam fm fmid fp : ℝ) (U : Fin 2 → ℝ) :
    mergeRightFluxUpdate α lam fm fmid fp U 1 = U 1 - lam * (fp - fmid) := rfl

/-- General conservation identity for the 2-cell merging-right model (`\label{eqn:cons}`). -/
theorem mergeRight_cons_eq {w00 w10 w11 α lam fm fmid fp : ℝ}
    (hα : α ≠ 0) (hV0 : w00 * α + w10 ≠ 0) (hw11 : w11 ≠ 0) (U : Fin 2 → ℝ) :
    let w := mergeRightWeight w00 w10 w11
    let Q := neighborhoodAvg mergeRightM w (oneSmallCellVol α)
      (mergeRightFluxUpdate α lam fm fmid fp U)
    let Unext := stateRedistribute mergeRightW w Q
    α * Unext 0 + Unext 1 =
      α * w00 * U 0 + (w10 + w11) * U 1 + w00 * lam * fm - (w10 + w11) * lam * fp +
        (w10 + w11 - w00) * lam * fmid := by
  dsimp only
  rw [mergeRight_stateRedistribute_zero, mergeRight_stateRedistribute_one,
    mergeRight_neighborhoodAvg_zero hV0, mergeRight_neighborhoodAvg_one hw11,
    mergeRightFluxUpdate_zero, mergeRightFluxUpdate_one]
  have hα0 : w00 * α * (U 0 - lam / α * (fmid - fm)) =
      w00 * α * U 0 - w00 * lam * (fmid - fm) := by
    calc w00 * α * (U 0 - lam / α * (fmid - fm))
        = w00 * α * U 0 - w00 * (α * (lam / α)) * (fmid - fm) := by ring
      _ = w00 * α * U 0 - w00 * lam * (fmid - fm) := by rw [mul_div_cancel₀ _ hα]
  rw [hα0]
  have hcomb : ∀ q : ℝ, α * (w00 * q) + (w10 * q + w11 * (U 1 - lam * (fp - fmid))) =
      (w00 * α + w10) * q + w11 * (U 1 - lam * (fp - fmid)) := fun _ ↦ by ring
  rw [hcomb, mul_div_cancel₀ _ hV0]; ring

/-- Exact discrete conservation for the 2-cell merging-right model (`w00 = 1, w10 + w11 = 1`). -/
theorem mergeRight_cons_of_wts {w10 w11 α lam fm fmid fp : ℝ}
    (hα : α ≠ 0) (hV0 : α + w10 ≠ 0) (hw : w10 + w11 = 1) (U : Fin 2 → ℝ) :
    let w := mergeRightWeight 1 w10 w11
    let Q := neighborhoodAvg mergeRightM w (oneSmallCellVol α)
      (mergeRightFluxUpdate α lam fm fmid fp U)
    let Unext := stateRedistribute mergeRightW w Q
    α * Unext 0 + Unext 1 = α * U 0 + U 1 + lam * (fm - fp) := by
  dsimp only
  by_cases hw11 : w11 = 0
  · subst hw11; have hw10_1 : w10 = 1 := by linarith
    have hV0' : 1 * α + w10 ≠ 0 := by simpa using hV0
    rw [mergeRight_stateRedistribute_zero, mergeRight_stateRedistribute_one,
      mergeRight_neighborhoodAvg_zero hV0', mergeRightFluxUpdate_zero, mergeRightFluxUpdate_one,
      hw10_1]
    have hα0 : 1 * α * (U 0 - lam / α * (fmid - fm)) = α * U 0 - lam * (fmid - fm) := by
      rw [one_mul, mul_sub, ← mul_assoc α (lam / α), mul_div_cancel₀ _ hα]
    rw [hα0, zero_mul, add_zero]
    have hcomb : ∀ q : ℝ, α * (1 * q) + 1 * q = (1 * α + 1) * q := fun _ ↦ by ring
    rw [hcomb, mul_div_cancel₀ _ (by simpa [hw10_1] using hV0')]; ring
  · have h := mergeRight_cons_eq (w00 := 1) (w10 := w10) (w11 := w11) hα
      (by simpa using hV0) hw11 U (lam := lam) (fm := fm) (fmid := fmid) (fp := fp)
    rw [hw] at h; linarith

/-- Erratum counterexample for `main.tex:160`: missing `λ` and reversed flux difference. -/
theorem mergeRight_line160_erratum_counterexample :
    let α : ℝ := 1 / 2
    let lam : ℝ := 1
    let w := mergeRightWeight 1 (1 / 2) (1 / 2)
    let U : Fin 2 → ℝ := fun _ ↦ 0
    let Q := neighborhoodAvg mergeRightM w (oneSmallCellVol α)
      (mergeRightFluxUpdate α lam 0 0 1 U)
    let Unext := stateRedistribute mergeRightW w Q
    α * Unext 0 + Unext 1 = α * U 0 + U 1 + lam * (0 - 1) ∧
      α * Unext 0 + Unext 1 ≠ α * U 0 + U 1 + (1 - 0) := by
  dsimp only
  have hcons := mergeRight_cons_of_wts (w10 := 1 / 2) (w11 := 1 / 2) (α := 1 / 2)
    (lam := 1) (fm := 0) (fmid := 0) (fp := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 0)
  refine ⟨hcons, ?_⟩; rw [hcons]; norm_num

/-- One-step upwind weighted SRD update for the 2-cell merging-right model. -/
noncomputable def mergeRightUpwindStep (α lam w11 um1 : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let w := mergeRightWeight 1 (1 - w11) w11
  let Uhat := mergeRightFluxUpdate α lam um1 (U 0) (U 1) U
  stateRedistribute mergeRightW w (neighborhoodAvg mergeRightM w (oneSmallCellVol α) Uhat)
theorem mergeRightUpwindStep_def (α lam w11 um1 : ℝ) (U : Fin 2 → ℝ) :
    mergeRightUpwindStep α lam w11 um1 U =
      stateRedistribute mergeRightW (mergeRightWeight 1 (1 - w11) w11)
        (neighborhoodAvg mergeRightM (mergeRightWeight 1 (1 - w11) w11) (oneSmallCellVol α)
          (mergeRightFluxUpdate α lam um1 (U 0) (U 1) U)) := rfl

/-- Closed-form 1-step upwind update formulas (`\label{eqn:simpleMergeRight}`). -/
theorem mergeRight_simple_eq {α lam w11 um1 : ℝ} (hα : α ≠ 0) (hV0 : α + 1 - w11 ≠ 0)
    (U : Fin 2 → ℝ) :
    mergeRightUpwindStep α lam w11 um1 U 0 =
      (lam * um1 + (α - lam * w11) * U 0 + (1 - lam) * (1 - w11) * U 1) / (α + 1 - w11) ∧
    mergeRightUpwindStep α lam w11 um1 U 1 =
      ((1 - w11) * lam * um1 + (1 - (1 - lam) * w11) * α * U 0 +
        (1 - lam) * (1 - w11 * (1 - α)) * U 1) / (α + 1 - w11) := by
  have hV0' : 1 * α + (1 - w11) ≠ 0 := by rw [one_mul, ← add_sub_assoc]; exact hV0
  have hU0 : α * (U 0 - lam / α * (U 0 - um1)) = α * U 0 - lam * (U 0 - um1) := by
    rw [mul_sub, ← mul_assoc α (lam / α), mul_div_cancel₀ _ hα]
  rw [mergeRightUpwindStep_def, mergeRight_stateRedistribute_zero,
    mergeRight_stateRedistribute_one, mergeRight_neighborhoodAvg_zero hV0',
    mergeRightFluxUpdate_zero, mergeRightFluxUpdate_one]
  simp only [one_mul]
  constructor
  · rw [hU0, show α + (1 - w11) = α + 1 - w11 by ring]; congr 1; ring
  · by_cases hw11 : w11 = 0
    · subst hw11
      rw [zero_mul, add_zero, hU0]
      simp only [sub_zero, one_mul, mul_zero]; ring
    · rw [mergeRight_neighborhoodAvg_one hw11, mergeRightFluxUpdate_one,
        show α + (1 - w11) = α + 1 - w11 by ring, mul_div_assoc', div_add' _ _ _ hV0, hU0]
      congr 1; ring

/-- Convex `[lo, hi]` invariant-domain monotonicity for the 2-cell merging-right scheme. -/
theorem mergeRight_mem_Icc {α lam w11 um1 lo hi : ℝ} {U : Fin 2 → ℝ}
    (hα : 0 < α) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w11) (hw1 : w11 ≤ 1)
    (hcfl : lam * w11 ≤ α) (hum1 : um1 ∈ Set.Icc lo hi) (hU0 : U 0 ∈ Set.Icc lo hi)
    (hU1 : U 1 ∈ Set.Icc lo hi) (i : Fin 2) :
    mergeRightUpwindStep α lam w11 um1 U i ∈ Set.Icc lo hi := by
  have hV0 : 0 < α + 1 - w11 := by linarith
  obtain ⟨h0, h1⟩ := mergeRight_simple_eq hα.ne' hV0.ne' U (lam := lam) (w11 := w11) (um1 := um1)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h1w : 0 ≤ 1 - w11 := sub_nonneg.mpr hw1
  fin_cases i
  · change mergeRightUpwindStep α lam w11 um1 U 0 ∈ Set.Icc lo hi; rw [h0]
    exact mem_Icc_of_three_weights hV0 hlam0 (sub_nonneg.mpr hcfl) (mul_nonneg h1lam h1w)
      (by ring) hum1 hU0 hU1
  · change mergeRightUpwindStep α lam w11 um1 U 1 ∈ Set.Icc lo hi; rw [h1]
    exact mem_Icc_of_three_weights hV0 (mul_nonneg h1w hlam0)
      (mul_nonneg (sub_nonneg.mpr (by nlinarith)) hα.le)
      (mul_nonneg h1lam (sub_nonneg.mpr (by nlinarith))) (by ring) hum1 hU0 hU1

/-- Monotonicity of 2-cell merging right up to full CFL `lam ≤ 1` (`αTarget = 1`). -/
theorem mergeRight_mem_Icc_targetOne {α lam um1 lo hi : ℝ} {U : Fin 2 → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hum1 : um1 ∈ Set.Icc lo hi) (hU0 : U 0 ∈ Set.Icc lo hi) (hU1 : U 1 ∈ Set.Icc lo hi) :
    (∀ j, thresholdRedistWeight mergeRightW (oneSmallCellVol α) 1 1 j =
        mergeRightWeight 1 (1 - α) α 1 j) ∧
      ∀ i : Fin 2, mergeRightUpwindStep α lam α um1 U i ∈ Set.Icc lo hi := by
  have hw := thresholdRedistWeight_two (W := mergeRightW) (oneSmallCellVol α) 1
    (i := (1 : Fin 2)) (j := 0) (by ext k; fin_cases k <;> simp) (by decide)
  refine ⟨fun j ↦ ?_, fun i ↦ mergeRight_mem_Icc hα0 hlam0 hlam1 hα0.le hα1
    (by nlinarith) hum1 hU0 hU1 i⟩
  fin_cases j <;> [simp [hw.1]; simp [hw.2]]

/-- Monotonicity of 2-cell merging right up to half CFL `lam ≤ 1 / 2` (`αTarget = 1 / 2`). -/
theorem mergeRight_mem_Icc_targetHalf {α lam um1 lo hi : ℝ} {U : Fin 2 → ℝ}
    (hα0 : 0 < α) (hαh : α ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlamh : lam ≤ 1 / 2)
    (hum1 : um1 ∈ Set.Icc lo hi) (hU0 : U 0 ∈ Set.Icc lo hi) (hU1 : U 1 ∈ Set.Icc lo hi) :
    (∀ j, thresholdRedistWeight mergeRightW (oneSmallCellVol α) (1 / 2) 1 j =
        mergeRightWeight 1 (1 - 2 * α) (2 * α) 1 j) ∧
      ∀ i : Fin 2, mergeRightUpwindStep α lam (2 * α) um1 U i ∈ Set.Icc lo hi := by
  have hw := thresholdRedistWeight_two (W := mergeRightW) (oneSmallCellVol α) (1 / 2)
    (i := (1 : Fin 2)) (j := 0) (by ext k; fin_cases k <;> simp) (by decide)
  refine ⟨fun j ↦ ?_, fun i ↦ mergeRight_mem_Icc hα0 hlam0 (by linarith) (by linarith)
    (by linarith) (by nlinarith) hum1 hU0 hU1 i⟩
  fin_cases j
  · change thresholdRedistWeight mergeRightW (oneSmallCellVol α) (1 / 2) 1 0 =
      mergeRightWeight 1 (1 - 2 * α) (2 * α) 1 0
    rw [hw.1, oneSmallCellVol_zero]; simp only [mergeRightWeight_one_zero]; ring
  · change thresholdRedistWeight mergeRightW (oneSmallCellVol α) (1 / 2) 1 1 =
      mergeRightWeight 1 (1 - 2 * α) (2 * α) 1 1
    rw [hw.2, oneSmallCellVol_zero]; simp only [mergeRightWeight_one_one]; ring

/-- Cell-merging specialization `w_{1,1} = 0, w_{1,0} = 1` gives `U_0^{n+1} = U_1^{n+1}`. -/
theorem mergeRight_cellMerging_eq {α lam um1 : ℝ} (hα : 0 < α) (U : Fin 2 → ℝ) :
    mergeRightUpwindStep α lam 0 um1 U 0 = mergeRightUpwindStep α lam 0 um1 U 1 := by
  obtain ⟨h0, h1⟩ := mergeRight_simple_eq hα.ne' (by linarith : α + 1 - 0 ≠ 0) U
    (lam := lam) (w11 := 0) (um1 := um1)
  rw [h0, h1]; ring

/-- Cell-merging specialization `w_{1,1} = 0` preserves `[lo, hi]` up to `lam ≤ 1`. -/
theorem mergeRight_cellMerging_mem_Icc {α lam um1 lo hi : ℝ} {U : Fin 2 → ℝ}
    (hα : 0 < α) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hum1 : um1 ∈ Set.Icc lo hi) (hU0 : U 0 ∈ Set.Icc lo hi) (hU1 : U 1 ∈ Set.Icc lo hi)
    (i : Fin 2) :
    mergeRightUpwindStep α lam 0 um1 U i ∈ Set.Icc lo hi :=
  mergeRight_mem_Icc hα hlam0 hlam1 le_rfl zero_le_one (by linarith) hum1 hU0 hU1 i

/-- Original SRD weights (`w_{1,1} = 1 / 2`) are not monotone at `lam = 1` when `α < 1 / 2`. -/
theorem mergeRight_origSRD_nonmonotone_witness :
    let U : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (0 : ℝ) ∈ Set.Icc 0 1 ∧ U 0 ∈ Set.Icc 0 1 ∧ U 1 ∈ Set.Icc 0 1 ∧
      mergeRightUpwindStep (1 / 4) 1 (1 / 2) 0 U 0 < 0 := by
  dsimp only; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [(mergeRight_simple_eq (α := 1 / 4) (lam := 1) (w11 := 1 / 2) (um1 := 0)
    (by norm_num) (by norm_num) _).1]; norm_num

/-- Generalized `αβ`-SRD weights (`w_{1,1} = 3 / 4 + α / 2`) are not monotone at `lam = 1`. -/
theorem mergeRight_alphaBeta_nonmonotone_witness :
    let α : ℝ := 1 / 4
    let U : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (0 : ℝ) ∈ Set.Icc 0 1 ∧ U 0 ∈ Set.Icc 0 1 ∧ U 1 ∈ Set.Icc 0 1 ∧
      mergeRightUpwindStep α 1 (3 / 4 + α / 2) 0 U 0 < 0 := by
  dsimp only; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [(mergeRight_simple_eq (α := 1 / 4) (lam := 1) (w11 := 3 / 4 + (1 / 4) / 2)
    (um1 := 0) (by norm_num) (by norm_num) _).1]; norm_num

end MergingRight

/-!
### 2. Merging Left on `ℤ`, Threshold Weights, and Pre-Merging (`main.tex:199–250`, `341–368`)
-/

section MergingLeftAndPremerge

/-- Update neighborhood set `W_i` on `ℤ` for one small cell `0` merging left with `-1`. -/
def mergeLeftW (i : ℤ) : Finset ℤ := if i = -1 then {-1, 0} else {i}
theorem mergeLeftW_def (i : ℤ) : mergeLeftW i = if i = -1 then {-1, 0} else {i} := rfl
@[simp, grind =] theorem mergeLeftW_neg_one : mergeLeftW (-1) = {-1, 0} := rfl
theorem mergeLeftW_of_ne {i : ℤ} (hi : i ≠ -1) : mergeLeftW i = {i} := by simp [mergeLeftW_def, hi]

/-- Merging neighborhood set `M_j` on `ℤ` for one small cell `0` merging left with `-1`. -/
def mergeLeftM (j : ℤ) : Finset ℤ := if j = 0 then {-1, 0} else {j}
theorem mergeLeftM_def (j : ℤ) : mergeLeftM j = if j = 0 then {-1, 0} else {j} := rfl
@[simp, grind =] theorem mergeLeftM_zero : mergeLeftM 0 = {-1, 0} := rfl
theorem mergeLeftM_of_ne {j : ℤ} (hj : j ≠ 0) : mergeLeftM j = {j} := by simp [mergeLeftM_def, hj]

/-- Exact reciprocity between `mergeLeftW` and `mergeLeftM` on `ℤ`. -/
theorem mergeLeftW_mem_iff_mergeLeftM_mem (i j : ℤ) :
    j ∈ mergeLeftW i ↔ i ∈ mergeLeftM j := by
  by_cases hi : i = -1 <;> by_cases hj : j = 0 <;> simp [mergeLeftW_def, mergeLeftM_def, hi, hj]
  all_goals omega

/-- Nondimensional cell volumes on `ℤ` with one cut cell `0` of volume fraction `α`. -/
def oneDimCellVol (α : ℝ) (i : ℤ) : ℝ := if i = 0 then α else 1
theorem oneDimCellVol_def (α : ℝ) (i : ℤ) : oneDimCellVol α i = if i = 0 then α else 1 := rfl
@[simp, grind =] theorem oneDimCellVol_zero (α : ℝ) : oneDimCellVol α 0 = α := rfl
theorem oneDimCellVol_of_ne {α : ℝ} {i : ℤ} (hi : i ≠ 0) : oneDimCellVol α i = 1 := by
  simp [oneDimCellVol_def, hi]

/-- Redistribution weights `w_{i, j}` on `ℤ` for left merging with parameter `w = w_{-1,-1}`. -/
def mergeLeftWeight (w : ℝ) (i j : ℤ) : ℝ :=
  if i = -1 then (if j = -1 then w else if j = 0 then 1 - w else 0) else if j = i then 1 else 0
theorem mergeLeftWeight_def (w : ℝ) (i j : ℤ) :
    mergeLeftWeight w i j =
      if i = -1 then (if j = -1 then w else if j = 0 then 1 - w else 0)
      else if j = i then 1 else 0 := rfl
@[simp, grind =] theorem mergeLeftWeight_neg_one_neg_one (w : ℝ) :
    mergeLeftWeight w (-1) (-1) = w := rfl
@[simp, grind =] theorem mergeLeftWeight_neg_one_zero (w : ℝ) :
    mergeLeftWeight w (-1) 0 = 1 - w := rfl
@[simp, grind =] theorem mergeLeftWeight_self_of_ne {w : ℝ} {i : ℤ} (hi : i ≠ -1) :
    mergeLeftWeight w i i = 1 := by simp [mergeLeftWeight_def, hi]

/-- Support vanishes outside `mergeLeftW i` for left-merging redistribution weights. -/
theorem mergeLeftWeight_of_notMem {w : ℝ} {i j : ℤ} (hj : j ∉ mergeLeftW i) :
    mergeLeftWeight w i j = 0 := by
  rw [mergeLeftWeight_def]; rw [mergeLeftW_def] at hj
  split_ifs at * <;> simp_all

/-- Unit row-sum condition `∑ j ∈ mergeLeftW i, mergeLeftWeight w i j = 1` for all `i : ℤ`. -/
theorem sum_mergeLeftWeight_eq_one (w : ℝ) (i : ℤ) :
    ∑ j ∈ mergeLeftW i, mergeLeftWeight w i j = 1 := by
  by_cases hi : i = -1
  · subst hi; rw [mergeLeftW_neg_one, Finset.sum_pair (by decide)]; simp
  · rw [mergeLeftW_of_ne hi, Finset.sum_singleton, mergeLeftWeight_self_of_ne hi]

/-- Explicit overlap-count form `(N_i - 1)⁻¹ (1 - α_j / αTarget)` (`\label{eqn:all}`). -/
theorem thresholdRedistWeight_eq_card_sub_one {ι : Type*} [DecidableEq ι]
    {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i j : ι}
    (hi : i ∈ W i) (hj : j ∈ W i) (hne : j ≠ i) :
    thresholdRedistWeight W α αTarget i j =
      (1 / (((W i).card : ℝ) - 1)) * (1 - α j / αTarget) := by
  rw [thresholdRedistWeight_of_mem_ne hj hne, Finset.card_erase_of_mem hi,
    Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]

/-- Threshold weights from `\label{eqn:all}` coincide with `mergeLeftWeight (α / αTarget)`. -/
theorem thresholdRedistWeight_mergeLeft_eq (α αTarget : ℝ) (i j : ℤ) :
    thresholdRedistWeight mergeLeftW (oneDimCellVol α) αTarget i j =
      mergeLeftWeight (α / αTarget) i j := by
  by_cases hj : j ∈ mergeLeftW i
  · by_cases hi : i = -1
    · subst hi; rw [mergeLeftW_neg_one, Finset.mem_insert, Finset.mem_singleton] at hj
      have herase : (mergeLeftW (-1)).erase (-1) = {0} := by
        rw [mergeLeftW_neg_one, Finset.erase_insert (by decide)]
      rcases hj with rfl | rfl
      · rw [thresholdRedistWeight_self (by simp [mergeLeftW_neg_one]), herase,
          Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, one_mul,
          oneDimCellVol_zero, mergeLeftWeight_neg_one_neg_one]; ring
      · rw [thresholdRedistWeight_of_mem_ne (by simp [mergeLeftW_neg_one]) (by decide), herase,
          Finset.card_singleton, Nat.cast_one, div_one, one_mul, oneDimCellVol_zero,
          mergeLeftWeight_neg_one_zero]
    · have hj_eq : j = i := by simpa [mergeLeftW_of_ne hi] using hj
      subst hj_eq
      rw [thresholdRedistWeight_singleton (oneDimCellVol α) αTarget (mergeLeftW_of_ne hi),
        mergeLeftWeight_self_of_ne hi]
  · rw [thresholdRedistWeight_of_notMem hj, mergeLeftWeight_of_notMem hj]

/-- Weighted neighborhood volume `\widehat{V}_0 = α + 1 - w` for 1D left merging. -/
theorem mergeLeftVol_zero (α w : ℝ) :
    weightedNeighborhoodVol mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) 0 = α + 1 - w := by
  rw [weightedNeighborhoodVol_def, mergeLeftM_zero, Finset.sum_pair (by decide)]
  simp [oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0)]; ring

/-- Weighted neighborhood volume `\widehat{V}_{-1} = w` for 1D left merging. -/
theorem mergeLeftVol_neg_one (α w : ℝ) :
    weightedNeighborhoodVol mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) (-1) = w := by
  rw [weightedNeighborhoodVol_def, mergeLeftM_of_ne (by decide), Finset.sum_singleton]
  simp [oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0)]

/-- Weighted neighborhood volume `\widehat{V}_j = 1` for regular cells `j ≠ 0, -1`. -/
theorem mergeLeftVol_of_ne {α w : ℝ} {j : ℤ} (hj0 : j ≠ 0) (hj1 : j ≠ -1) :
    weightedNeighborhoodVol mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) j = 1 := by
  rw [weightedNeighborhoodVol_def, mergeLeftM_of_ne hj0, Finset.sum_singleton,
    mergeLeftWeight_self_of_ne hj1, oneDimCellVol_of_ne hj0, mul_one]

/-- Explicit neighborhood average `\widehat{Q}_0` for 1D left merging. -/
theorem mergeLeft_neighborhoodAvg_zero {α w : ℝ} (hV0 : α + 1 - w ≠ 0) (U : ℤ → ℝ) :
    neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) U 0 =
      ((1 - w) * U (-1) + α * U 0) / (α + 1 - w) := by
  have hvol := mergeLeftVol_zero α w
  have hsmul := weightedNeighborhoodVol_smul_neighborhoodAvg
    (M := mergeLeftM) (w := mergeLeftWeight w) (V := oneDimCellVol α)
    (j := 0) (by rwa [hvol]) U
  rw [hvol, mergeLeftM_zero, Finset.sum_pair (by decide)] at hsmul
  simp only [mergeLeftWeight_neg_one_zero, oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0),
    mergeLeftWeight_self_of_ne (by decide : (0 : ℤ) ≠ -1), oneDimCellVol_zero,
    smul_eq_mul, mul_one, one_mul] at hsmul
  rw [eq_div_iff hV0]; linarith

/-- Explicit neighborhood average `\widehat{Q}_{-1} = U (-1)` when `w ≠ 0`. -/
theorem mergeLeft_neighborhoodAvg_neg_one {α w : ℝ} (hw : w ≠ 0) (U : ℤ → ℝ) :
    neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) U (-1) = U (-1) := by
  rw [neighborhoodAvg_def, mergeLeftVol_neg_one, mergeLeftM_of_ne (by decide),
    Finset.sum_singleton, mergeLeftWeight_neg_one_neg_one,
    oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0), smul_eq_mul, mul_one, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- Explicit neighborhood average `\widehat{Q}_j = U j` on regular cells `j ≠ 0, -1`. -/
theorem mergeLeft_neighborhoodAvg_of_ne {α w : ℝ} {j : ℤ} (hj0 : j ≠ 0) (hj1 : j ≠ -1)
    (U : ℤ → ℝ) :
    neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) U j = U j := by
  rw [neighborhoodAvg_def, mergeLeftVol_of_ne hj0 hj1, mergeLeftM_of_ne hj0,
    Finset.sum_singleton, mergeLeftWeight_self_of_ne hj1, oneDimCellVol_of_ne hj0,
    inv_one, one_smul, smul_eq_mul, mul_one, one_mul]

/-- Explicit state redistribution on neighbor cell `-1` for 1D left merging. -/
theorem mergeLeft_stateRedistribute_neg_one (w : ℝ) (Q : ℤ → ℝ) :
    stateRedistribute mergeLeftW (mergeLeftWeight w) Q (-1) = w * Q (-1) + (1 - w) * Q 0 := by
  rw [stateRedistribute_def, mergeLeftW_neg_one, Finset.sum_pair (by decide)]; simp

/-- Explicit state redistribution `Q i` on any cell `i ≠ -1` for 1D left merging. -/
theorem mergeLeft_stateRedistribute_of_ne {w : ℝ} {i : ℤ} (hi : i ≠ -1) (Q : ℤ → ℝ) :
    stateRedistribute mergeLeftW (mergeLeftWeight w) Q i = Q i := by
  rw [stateRedistribute_def, mergeLeftW_of_ne hi, Finset.sum_singleton,
    mergeLeftWeight_self_of_ne hi, one_smul]

/-- 1D upwind finite-volume update on `ℤ` with cut cell `0` of volume fraction `α` and CFL `lam`. -/
noncomputable def oneDimUpwindUpdate (α lam : ℝ) (U : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 0 then (1 - lam / α) * U 0 + (lam / α) * U (-1) else (1 - lam) * U i + lam * U (i - 1)
theorem oneDimUpwindUpdate_def (α lam : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    oneDimUpwindUpdate α lam U i =
      if i = 0 then (1 - lam / α) * U 0 + (lam / α) * U (-1)
      else (1 - lam) * U i + lam * U (i - 1) := rfl
@[simp, grind =] theorem oneDimUpwindUpdate_zero (α lam : ℝ) (U : ℤ → ℝ) :
    oneDimUpwindUpdate α lam U 0 = (1 - lam / α) * U 0 + (lam / α) * U (-1) := rfl
/-- Regular-cell formula `(1 - lam) U_i + lam U_{i-1}` for `oneDimUpwindUpdate` at `i ≠ 0`. -/
theorem oneDimUpwindUpdate_of_ne {α lam : ℝ} (U : ℤ → ℝ) {i : ℤ} (hi : i ≠ 0) :
    oneDimUpwindUpdate α lam U i = (1 - lam) * U i + lam * U (i - 1) := by
  simp [oneDimUpwindUpdate_def, hi]

/-- Direct 1-step `U`-space left-merging SRD update on `ℤ → ℝ`. -/
noncomputable def mergeLeftUStep (α lam w : ℝ) (U : ℤ → ℝ) : ℤ → ℝ :=
  stateRedistribute mergeLeftW (mergeLeftWeight w)
    (neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) (oneDimUpwindUpdate α lam U))
theorem mergeLeftUStep_def (α lam w : ℝ) (U : ℤ → ℝ) :
    mergeLeftUStep α lam w U =
      stateRedistribute mergeLeftW (mergeLeftWeight w)
        (neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
          (oneDimUpwindUpdate α lam U)) := rfl

/-- Closed-form 1-step `U`-space update formulas (`\label{eqn:simpleMergeLeft}`,
`main.tex:203–213`). -/
theorem mergeLeft_simple_eq {α lam w : ℝ} (hα : α ≠ 0) (hV0 : α + 1 - w ≠ 0) (U : ℤ → ℝ) :
    mergeLeftUStep α lam w U 0 =
      ((α - lam) * U 0 + (lam + (1 - w) * (1 - lam)) * U (-1) +
        (1 - w) * lam * U (-2)) / (α + 1 - w) ∧
    mergeLeftUStep α lam w U (-1) =
      ((α - lam) * (1 - w) * U 0 + (1 - w * (1 - α + α * lam)) * U (-1) +
        (1 - w + α * w) * lam * U (-2)) / (α + 1 - w) := by
  have hα0 : α * ((1 - lam / α) * U 0 + lam / α * U (-1)) =
      (α - lam) * U 0 + lam * U (-1) := by
    rw [mul_add, ← mul_assoc α, mul_sub, mul_one, mul_div_cancel₀ _ hα,
      ← mul_assoc α (lam / α), mul_div_cancel₀ _ hα]
  have hUhat1 : oneDimUpwindUpdate α lam U (-1) = (1 - lam) * U (-1) + lam * U (-2) := by
    rw [oneDimUpwindUpdate_of_ne U (by decide)]; norm_num
  have hQ0 : neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
      (oneDimUpwindUpdate α lam U) 0 =
      ((α - lam) * U 0 + (lam + (1 - w) * (1 - lam)) * U (-1) +
        (1 - w) * lam * U (-2)) / (α + 1 - w) := by
    rw [mergeLeft_neighborhoodAvg_zero hV0, oneDimUpwindUpdate_zero, hUhat1, hα0]; congr 1; ring
  constructor
  · rw [mergeLeftUStep_def, mergeLeft_stateRedistribute_of_ne (by decide), hQ0]
  · rw [mergeLeftUStep_def, mergeLeft_stateRedistribute_neg_one, hQ0]
    by_cases hw : w = 0
    · subst hw; rw [zero_mul, zero_add, sub_zero, one_mul]; congr 1; ring
    · rw [mergeLeft_neighborhoodAvg_neg_one hw, hUhat1,
        ← mul_div_cancel₀ (w * ((1 - lam) * U (-1) + lam * U (-2))) hV0,
        mul_div_assoc', mul_div_assoc', ← add_div]
      congr 1; ring

/-- Direct `U`-space non-monotonicity witness (`main.tex:214`). -/
theorem mergeLeft_direct_nonmonotone_witness :
    let U : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 0
    (∀ j, U j ∈ Set.Icc 0 1) ∧ mergeLeftUStep (1 / 5) (9 / 10) (1 / 5) U 0 < 0 := by
  dsimp only; refine ⟨fun j ↦ by split_ifs <;> norm_num, ?_⟩
  rw [(mergeLeft_simple_eq (α := 1 / 5) (lam := 9 / 10) (w := 1 / 5)
    (by norm_num) (by norm_num) _).1]; norm_num

/-- True pre-merging operator `SRD(U^{\mathrm{init}})` (`main.tex:219`). -/
noncomputable def premergeState {ι : Type*} (W M : ι → Finset ι) (w : ι → ι → ℝ)
    (V Uinit : ι → ℝ) : ι → ℝ := stateRedistribute W w (neighborhoodAvg M w V Uinit)
theorem premergeState_def {ι : Type*} (W M : ι → Finset ι) (w : ι → ι → ℝ) (V Uinit : ι → ℝ) :
    premergeState W M w V Uinit = stateRedistribute W w (neighborhoodAvg M w V Uinit) := rfl

/-- Printed RHS of `\label{eqn:premergeDef}` (`main.tex:344–349`), omitting outer redistribution. -/
noncomputable def printedPremerge {ι : Type*} (M : ι → Finset ι) (w : ι → ι → ℝ)
    (V Uinit : ι → ℝ) : ι → ℝ := neighborhoodAvg M w V Uinit
theorem printedPremerge_def {ι : Type*} (M : ι → Finset ι) (w : ι → ι → ℝ) (V Uinit : ι → ℝ) :
    printedPremerge M w V Uinit = neighborhoodAvg M w V Uinit := rfl

/-- Exact discrete mass conservation of the true pre-merging operator `premergeState`. -/
theorem premergeState_conserves {ι : Type*} [Fintype ι] {W M : ι → Finset ι} {w : ι → ι → ℝ}
    {V : ι → ℝ} (hrec : ∀ i j, j ∈ W i ↔ i ∈ M j) (hsum : ∀ i, ∑ j ∈ W i, w i j = 1)
    (hV : ∀ j, weightedNeighborhoodVol M w V j ≠ 0) (Uinit : ι → ℝ) :
    ∑ i : ι, V i * premergeState W M w V Uinit i = ∑ m : ι, V m * Uinit m := by
  rw [premergeState_def]; exact sum_mul_stateRedistribute_neighborhoodAvg hrec hsum hV Uinit

/-- Convex `[lo, hi]` invariant-domain preservation for the true pre-merging operator. -/
theorem premergeState_mem_Icc {ι : Type*} {W M : ι → Finset ι} {w : ι → ι → ℝ}
    {V Uinit : ι → ℝ} {i : ι} {lo hi : ℝ}
    (hw_W : ∀ j ∈ W i, 0 ≤ w i j) (hsum : ∑ j ∈ W i, w i j = 1)
    (hw_M : ∀ j ∈ W i, ∀ m ∈ M j, 0 ≤ w m j) (hV : ∀ j ∈ W i, ∀ m ∈ M j, 0 ≤ V m)
    (hpos : ∀ j ∈ W i, 0 < weightedNeighborhoodVol M w V j)
    (hU : ∀ j ∈ W i, ∀ m ∈ M j, Uinit m ∈ Set.Icc lo hi) :
    premergeState W M w V Uinit i ∈ Set.Icc lo hi := by
  rw [premergeState_def]; exact stateRedistribute_neighborhoodAvg_mem_Icc hw_W hsum hw_M hV hpos hU

/-- Erratum counterexample for `\label{eqn:premergeDef}` (`main.tex:344–349`). -/
theorem premerge_erratum_counterexample :
    let α : ℝ := 1 / 4
    let w := mergeLeftWeight α
    let V := oneDimCellVol α
    let Uinit : ℤ → ℝ := fun i ↦ if i = -1 then 1 else 0
    printedPremerge mergeLeftM w V Uinit (-1) ≠
        premergeState mergeLeftW mergeLeftM w V Uinit (-1) ∧
      (∑ i ∈ Finset.Icc (-1 : ℤ) 0, V i * printedPremerge mergeLeftM w V Uinit i) ≠
        (∑ i ∈ Finset.Icc (-1 : ℤ) 0, V i * Uinit i) ∧
      (∑ i ∈ Finset.Icc (-1 : ℤ) 0, V i * premergeState mergeLeftW mergeLeftM w V Uinit i) =
        (∑ i ∈ Finset.Icc (-1 : ℤ) 0, V i * Uinit i) := by
  dsimp only
  set α : ℝ := 1 / 4; set w := mergeLeftWeight α; set V := oneDimCellVol α
  set Uinit : ℤ → ℝ := fun i ↦ if i = -1 then 1 else 0
  have hQneg1 : neighborhoodAvg mergeLeftM w V Uinit (-1) = 1 := by
    rw [mergeLeft_neighborhoodAvg_neg_one (by norm_num : α ≠ 0)]; simp [Uinit]
  have hQ0 : neighborhoodAvg mergeLeftM w V Uinit 0 = 3 / 4 := by
    rw [mergeLeft_neighborhoodAvg_zero (by norm_num : α + 1 - α ≠ 0)]; simp [Uinit, α]; norm_num
  have hPneg1 : premergeState mergeLeftW mergeLeftM w V Uinit (-1) = 13 / 16 := by
    rw [premergeState_def, mergeLeft_stateRedistribute_neg_one, hQneg1, hQ0]; norm_num [α]
  have hP0 : premergeState mergeLeftW mergeLeftM w V Uinit 0 = 3 / 4 := by
    rw [premergeState_def, mergeLeft_stateRedistribute_of_ne (by decide), hQ0]
  have hsum_eq : ∀ f : ℤ → ℝ, ∑ i ∈ Finset.Icc (-1 : ℤ) 0, f i = f (-1) + f 0 := fun f ↦ by
    rw [show (Finset.Icc (-1 : ℤ) 0 : Finset ℤ) = {-1, 0} by decide, Finset.sum_pair (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [printedPremerge_def, hQneg1, hPneg1]; norm_num
  · rw [hsum_eq, hsum_eq, printedPremerge_def, hQneg1, hQ0]; simp [V, α]
  · rw [hsum_eq, hsum_eq, hPneg1, hP0]
    simp [V, α, oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0)]; norm_num

end MergingLeftAndPremerge

/-!
### 3. Base Upwind Properties and `Q`-Space Monotonicity (`main.tex:216–226`, `381–413`)
-/

section BaseUpwindAndQSpace

/-- Property 1 (`main.tex:399–405`) in 1D: uniform base upwind (`α = 1`) preserves `[lo, hi]`. -/
theorem oneDimBaseUpwind_mem_Icc {lam lo hi : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {U : ℤ → ℝ} (hU : ∀ k, U k ∈ Set.Icc lo hi) (j : ℤ) :
    oneDimUpwindUpdate 1 lam U j ∈ Set.Icc lo hi := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  by_cases hj : j = 0
  · subst hj; rw [oneDimUpwindUpdate_zero, div_one]
    exact mem_Icc_of_two_weights h1lam hlam0 (by ring) (hU 0) (hU (-1))
  · rw [oneDimUpwindUpdate_of_ne U hj]
    exact mem_Icc_of_two_weights h1lam hlam0 (by ring) (hU j) (hU (j - 1))

/-- Property 2 (`main.tex:182–186, 381`) in 1D: an unmerged cut cell (`α ∈ (0, 1]`) preserves
`[lo, hi]` for `0 ≤ lam ≤ α` (hence `lam ≤ 1 / 2` suffices when `1 / 2 ≤ α ≤ 1`). -/
theorem oneDimCutUpwind_mem_Icc {α lam lo hi : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ α) {U : ℤ → ℝ} (hU : ∀ k, U k ∈ Set.Icc lo hi) (j : ℤ) :
    oneDimUpwindUpdate α lam U j ∈ Set.Icc lo hi := by
  by_cases hj : j = 0
  · subst hj; rw [oneDimUpwindUpdate_zero]
    exact mem_Icc_of_two_weights (sub_nonneg.mpr ((div_le_one hα0).mpr hlam_le))
      (div_nonneg hlam0 hα0.le) (by ring) (hU 0) (hU (-1))
  · rw [oneDimUpwindUpdate_of_ne U hj]
    exact mem_Icc_of_two_weights (by linarith) hlam0 (by ring) (hU j) (hU (j - 1))

/-- Sharpness witness for Property 2 in 1D: an unmerged cut cell is not monotone when `α < lam`. -/
theorem oneDimCutUpwind_nonmonotone_witness {α lam : ℝ} (hα : 0 < α) (hlam : α < lam) :
    let U : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 0
    (∀ j, U j ∈ Set.Icc 0 1) ∧ oneDimUpwindUpdate α lam U 0 < 0 := by
  dsimp only; refine ⟨fun j ↦ by split_ifs <;> norm_num, ?_⟩
  rw [oneDimUpwindUpdate_zero]
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 0 by decide, mul_zero, add_zero, mul_one, sub_neg]
  exact (one_lt_div hα).mpr hlam

/-- `Q`-space left-merging SRD update operator `\widehat{Q}^{n-1} ↦ \widehat{Q}^n` on `ℤ → ℝ`. -/
noncomputable def mergeLeftQStep (α lam w : ℝ) (Q : ℤ → ℝ) : ℤ → ℝ :=
  neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
    (oneDimUpwindUpdate α lam (stateRedistribute mergeLeftW (mergeLeftWeight w) Q))
theorem mergeLeftQStep_def (α lam w : ℝ) (Q : ℤ → ℝ) :
    mergeLeftQStep α lam w Q =
      neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
        (oneDimUpwindUpdate α lam (stateRedistribute mergeLeftW (mergeLeftWeight w) Q)) := rfl

/-- Exact closed-form evaluation of `mergeLeftQStep` across all index regions on `ℤ`. -/
theorem mergeLeftQStep_apply {α lam w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0) (hV0 : α + 1 - w ≠ 0)
    (Q : ℤ → ℝ) (j : ℤ) :
    mergeLeftQStep α lam w Q j =
      if j = -1 then lam * Q (-2) + (1 - lam) * w * Q (-1) + (1 - lam) * (1 - w) * Q 0
      else if j = 0 then
        ((1 - w) * lam * Q (-2) + (w - w ^ 2 + w ^ 2 * lam) * Q (-1) +
          ((1 - w) ^ 2 * (1 - lam) + α - w * lam) * Q 0) / (α + 1 - w)
      else (1 - lam) * Q j + lam * Q (j - 1) := by
  have hU_neg1 := mergeLeft_stateRedistribute_neg_one w Q
  have hU_ne : ∀ {k : ℤ}, k ≠ -1 →
      stateRedistribute mergeLeftW (mergeLeftWeight w) Q k = Q k := fun hk ↦
    mergeLeft_stateRedistribute_of_ne hk Q
  by_cases hj1 : j = -1
  · subst hj1; simp only [↓reduceIte, mergeLeftQStep_def]
    rw [mergeLeft_neighborhoodAvg_neg_one hw, oneDimUpwindUpdate_of_ne _ (by decide),
      hU_neg1, hU_ne (by decide : (-1 - 1 : ℤ) ≠ -1)]; norm_num; ring
  · by_cases hj0 : j = 0
    · subst hj0; simp only [hj1, ↓reduceIte, mergeLeftQStep_def]
      rw [mergeLeft_neighborhoodAvg_zero hV0, oneDimUpwindUpdate_zero,
        oneDimUpwindUpdate_of_ne _ (by decide), hU_neg1,
        hU_ne (by decide : (0 : ℤ) ≠ -1), hU_ne (by decide : (-1 - 1 : ℤ) ≠ -1)]
      have hα0 : α * ((1 - lam / α) * Q 0 + lam / α * (w * Q (-1) + (1 - w) * Q 0)) =
          (α - lam) * Q 0 + lam * (w * Q (-1) + (1 - w) * Q 0) := by
        rw [mul_add, ← mul_assoc α, mul_sub, mul_one, mul_div_cancel₀ _ hα,
          ← mul_assoc α (lam / α), mul_div_cancel₀ _ hα]
      rw [hα0]; congr 1; norm_num; ring
    · simp only [hj1, hj0, ↓reduceIte, mergeLeftQStep_def]
      rw [mergeLeft_neighborhoodAvg_of_ne hj0 hj1, oneDimUpwindUpdate_of_ne _ hj0, hU_ne hj1,
        hU_ne (fun h ↦ hj0 (by omega))]

/-- Exact quadratic-in-`w` convex `[lo, hi]` invariant-domain theorem for `mergeLeftQStep`. -/
theorem mergeLeftQStep_mem_Icc {α lam w lo hi : ℝ} {Q : ℤ → ℝ}
    (hα : 0 < α) (hw0 : 0 < w) (hw1 : w ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hquad : 0 ≤ (1 - w) ^ 2 * (1 - lam) + α - w * lam)
    (hQ : ∀ k, Q k ∈ Set.Icc lo hi) (j : ℤ) :
    mergeLeftQStep α lam w Q j ∈ Set.Icc lo hi := by
  have hV0 : 0 < α + 1 - w := by linarith
  rw [mergeLeftQStep_apply hα.ne' hw0.ne' hV0.ne' Q j]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  split_ifs
  · simpa using mem_Icc_of_three_weights (V := 1) one_pos hlam0 (mul_nonneg h1lam hw0.le)
      (mul_nonneg h1lam h1w) (by ring) (hQ (-2)) (hQ (-1)) (hQ 0)
  · have hc2 : 0 ≤ w - w ^ 2 + w ^ 2 * lam := by
      rw [show w - w ^ 2 + w ^ 2 * lam = w * (1 - w) + w ^ 2 * lam by ring]
      exact add_nonneg (mul_nonneg hw0.le h1w) (mul_nonneg (sq_nonneg w) hlam0)
    exact mem_Icc_of_three_weights hV0 (mul_nonneg h1w hlam0) hc2 hquad (by ring)
      (hQ (-2)) (hQ (-1)) (hQ 0)
  · exact mem_Icc_of_two_weights h1lam hlam0 (by ring) (hQ j) (hQ (j - 1))

/-- Monotone-weight specialization (`0 < w ≤ α`) of `mergeLeftQStep_mem_Icc` for `0 ≤ lam ≤ 1`. -/
theorem mergeLeftQStep_mem_Icc_monotoneWeights {α lam w lo hi : ℝ} {Q : ℤ → ℝ}
    (hα : 0 < α) (hw0 : 0 < w) (hw_le_α : w ≤ α) (hw1 : w ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hQ : ∀ k, Q k ∈ Set.Icc lo hi) (j : ℤ) :
    mergeLeftQStep α lam w Q j ∈ Set.Icc lo hi :=
  mergeLeftQStep_mem_Icc hα hw0 hw1 hlam0 hlam1
    (by have h1 : 0 ≤ (1 - w) ^ 2 * (1 - lam) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlam1)
        have h2 : w * lam ≤ α := by nlinarith
        linarith) hQ j

/-- Half-target specialization (`w = 2 α`, `α ∈ (0, 1 / 2]`) under `0 ≤ lam ≤ 1 / 2`. -/
theorem mergeLeftQStep_mem_Icc_targetHalf {α lam lo hi : ℝ} {Q : ℤ → ℝ}
    (hα0 : 0 < α) (hαh : α ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlamh : lam ≤ 1 / 2)
    (hQ : ∀ k, Q k ∈ Set.Icc lo hi) (j : ℤ) :
    mergeLeftQStep α lam (2 * α) Q j ∈ Set.Icc lo hi :=
  mergeLeftQStep_mem_Icc hα0 (by linarith) (by linarith) hlam0 (by linarith)
    (by have h1 : 0 ≤ (1 - 2 * α) ^ 2 * (1 - lam) := mul_nonneg (sq_nonneg _) (by linarith)
        have h2 : 2 * α * lam ≤ α := by nlinarith
        linarith) hQ j

/-- Original SRD weights (`w = 1 / 2`) in `Q`-space are monotone for `0 ≤ lam ≤ 1 / 3`. -/
theorem mergeLeftQStep_mem_Icc_origSRD {α lam lo hi : ℝ} {Q : ℤ → ℝ}
    (hα : 0 < α) (hlam0 : 0 ≤ lam) (hlam_third : lam ≤ 1 / 3)
    (hQ : ∀ k, Q k ∈ Set.Icc lo hi) (j : ℤ) :
    mergeLeftQStep α lam (1 / 2) Q j ∈ Set.Icc lo hi :=
  mergeLeftQStep_mem_Icc hα (by norm_num) (by norm_num) hlam0 (by linarith) (by linarith) hQ j

/-- Sharpness witness for original SRD (`w = 1 / 2`) in `Q`-space (`main.tex:246–248`). -/
theorem mergeLeftQStep_origSRD_nonmonotone_witness :
    let α : ℝ := 1 / 5
    let lam : ℝ := 9 / 10
    let w : ℝ := 1 / 2
    let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    let Q0 := neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit
    (∀ j, Q0 j ∈ Set.Icc 0 1) ∧ mergeLeftQStep α lam w Q0 0 = -9 / 98 ∧
      mergeLeftQStep α lam w Q0 0 < 0 := by
  dsimp only
  let α : ℝ := 1 / 5; let lam : ℝ := 9 / 10; let w : ℝ := 1 / 2
  let Uinit : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
  let Q0 := neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit
  have hQneg2 : Q0 (-2) = 0 := by
    dsimp only [Q0]; rw [mergeLeft_neighborhoodAvg_of_ne (by decide) (by decide)]; simp [Uinit]
  have hQneg1 : Q0 (-1) = 0 := by
    dsimp only [Q0]; rw [mergeLeft_neighborhoodAvg_neg_one (by norm_num : w ≠ 0)]; simp [Uinit]
  have hQ0 : Q0 0 = 2 / 7 := by
    dsimp only [Q0]; rw [mergeLeft_neighborhoodAvg_zero (by norm_num : α + 1 - w ≠ 0)]
    simp [Uinit, α, w]; norm_num
  have hmem : ∀ j, Q0 j ∈ Set.Icc 0 1 := fun j ↦ by
    refine neighborhoodAvg_mem_Icc (fun m _ ↦ ?_) (fun m _ ↦ ?_) ?_ (fun m _ ↦ ?_)
    · rw [mergeLeftWeight_def]; split_ifs <;> norm_num [w]
    · rw [oneDimCellVol_def]; split_ifs <;> norm_num [α]
    · by_cases hj0 : j = 0
      · subst hj0; rw [mergeLeftVol_zero]; norm_num [α, w]
      · by_cases hj1 : j = -1
        · subst hj1; rw [mergeLeftVol_neg_one]; norm_num [w]
        · rw [mergeLeftVol_of_ne hj0 hj1]; norm_num
    · simp only [Uinit]; split_ifs <;> norm_num
  have hval : mergeLeftQStep α lam w Q0 0 = -9 / 98 := by
    rw [mergeLeftQStep_apply (by norm_num : α ≠ 0) (by norm_num : w ≠ 0)
      (by norm_num : α + 1 - w ≠ 0)]
    simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte, hQneg2, hQneg1, hQ0]
    norm_num [α, lam, w]
  exact ⟨hmem, hval, by linarith⟩

/-- Pre-merged `Q`-space trajectory `Q^n` starting from `Q^0 = neighborhoodAvg ... Uinit`. -/
noncomputable def mergeLeftQSeq (α lam w : ℝ) (Uinit : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit
  | n + 1 => mergeLeftQStep α lam w (mergeLeftQSeq α lam w Uinit n)
/-- Definitional unfolding of `mergeLeftQSeq`. -/
theorem mergeLeftQSeq_def (α lam w : ℝ) (Uinit : ℤ → ℝ) (n : ℕ) :
    mergeLeftQSeq α lam w Uinit n = match n with
      | 0 => neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit
      | k + 1 => mergeLeftQStep α lam w (mergeLeftQSeq α lam w Uinit k) := by
  cases n <;> rfl
@[simp, grind =] theorem mergeLeftQSeq_zero (α lam w : ℝ) (Uinit : ℤ → ℝ) :
    mergeLeftQSeq α lam w Uinit 0 =
      neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit := rfl
@[simp, grind =] theorem mergeLeftQSeq_succ (α lam w : ℝ) (Uinit : ℤ → ℝ) (n : ℕ) :
    mergeLeftQSeq α lam w Uinit (n + 1) =
      mergeLeftQStep α lam w (mergeLeftQSeq α lam w Uinit n) := rfl

/-- Post-processed `U`-space trajectory `U^n = stateRedistribute ... Q^n`. -/
noncomputable def mergeLeftUSeq (α lam w : ℝ) (Uinit : ℤ → ℝ) (n : ℕ) : ℤ → ℝ :=
  stateRedistribute mergeLeftW (mergeLeftWeight w) (mergeLeftQSeq α lam w Uinit n)
theorem mergeLeftUSeq_def (α lam w : ℝ) (Uinit : ℤ → ℝ) (n : ℕ) :
    mergeLeftUSeq α lam w Uinit n =
      stateRedistribute mergeLeftW (mergeLeftWeight w) (mergeLeftQSeq α lam w Uinit n) := rfl
/-- Initial step `n = 0` of `mergeLeftUSeq` equals `premergeState`. -/
theorem mergeLeftUSeq_zero (α lam w : ℝ) (Uinit : ℤ → ℝ) :
    mergeLeftUSeq α lam w Uinit 0 =
      premergeState mergeLeftW mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uinit := rfl
/-- Inductive step of `mergeLeftUSeq` applies `mergeLeftUStep`. -/
theorem mergeLeftUSeq_succ (α lam w : ℝ) (Uinit : ℤ → ℝ) (n : ℕ) :
    mergeLeftUSeq α lam w Uinit (n + 1) =
      mergeLeftUStep α lam w (mergeLeftUSeq α lam w Uinit n) := rfl

/-- Convex `[lo, hi]` invariant-domain preservation for the entire `Q^n` and `U^n` trajectories. -/
theorem mergeLeftUSeq_mem_Icc {α lam w lo hi : ℝ}
    (hα : 0 < α) (hw0 : 0 < w) (hw_le_α : w ≤ α) (hw1 : w ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {Uinit : ℤ → ℝ} (hU : ∀ j, Uinit j ∈ Set.Icc lo hi) :
    ∀ (n : ℕ) (j : ℤ),
      mergeLeftQSeq α lam w Uinit n j ∈ Set.Icc lo hi ∧
        mergeLeftUSeq α lam w Uinit n j ∈ Set.Icc lo hi := by
  have hV0 : 0 < α + 1 - w := by linarith
  have hQ0 : ∀ j, mergeLeftQSeq α lam w Uinit 0 j ∈ Set.Icc lo hi := fun j ↦ by
    rw [mergeLeftQSeq_zero]
    by_cases hj0 : j = 0
    · subst hj0; rw [mergeLeft_neighborhoodAvg_zero hV0.ne']
      simpa using mem_Icc_of_three_weights hV0 (sub_nonneg.mpr hw1) hα.le le_rfl (by ring)
        (hU (-1)) (hU 0) (hU 0)
    · by_cases hj1 : j = -1
      · subst hj1; rw [mergeLeft_neighborhoodAvg_neg_one hw0.ne']; exact hU (-1)
      · rw [mergeLeft_neighborhoodAvg_of_ne hj0 hj1]; exact hU j
  have hQ_step : ∀ n : ℕ, ∀ j : ℤ, mergeLeftQSeq α lam w Uinit n j ∈ Set.Icc lo hi := by
    intro n; induction n with
    | zero => exact hQ0
    | succ n ih =>
      intro j; rw [mergeLeftQSeq_succ]
      exact mergeLeftQStep_mem_Icc_monotoneWeights hα hw0 hw_le_α hw1 hlam0 hlam1 ih j
  intro n j; refine ⟨hQ_step n j, ?_⟩; rw [mergeLeftUSeq_def]
  by_cases hj1 : j = -1
  · subst hj1; rw [mergeLeft_stateRedistribute_neg_one]
    exact mem_Icc_of_two_weights hw0.le (sub_nonneg.mpr hw1) (by ring)
      (hQ_step n (-1)) (hQ_step n 0)
  · rw [mergeLeft_stateRedistribute_of_ne hj1]; exact hQ_step n j

/-- Exact discrete mass conservation of `mergeLeftUStep` on `[-N, N]` with `1 ≤ N`. -/
theorem mergeLeftUStep_sum_Icc_conservation {α lam w : ℝ} (hα : α ≠ 0) (hV0 : α + 1 - w ≠ 0)
    {N : ℤ} (hN : 1 ≤ N) (U : ℤ → ℝ) :
    (∑ j ∈ Finset.Icc (-N) N, oneDimCellVol α j * mergeLeftUStep α lam w U j) =
      (∑ j ∈ Finset.Icc (-N) N, oneDimCellVol α j * U j) + lam * (U (-N - 1) - U N) := by
  let Uhat := oneDimUpwindUpdate α lam U
  let Q := neighborhoodAvg mergeLeftM (mergeLeftWeight w) (oneDimCellVol α) Uhat
  have hQ0 : (α + 1 - w) * Q 0 = (1 - w) * Uhat (-1) + α * Uhat 0 := by
    dsimp only [Q]; rw [mergeLeft_neighborhoodAvg_zero hV0, mul_div_cancel₀ _ hV0]
  have hpair_eq : oneDimCellVol α (-1) * mergeLeftUStep α lam w U (-1) +
      oneDimCellVol α 0 * mergeLeftUStep α lam w U 0 =
      oneDimCellVol α (-1) * Uhat (-1) + oneDimCellVol α 0 * Uhat 0 := by
    rw [mergeLeftUStep_def, mergeLeft_stateRedistribute_neg_one,
      mergeLeft_stateRedistribute_of_ne (by decide),
      oneDimCellVol_of_ne (by decide : (-1 : ℤ) ≠ 0), oneDimCellVol_zero, one_mul]
    have hwQ : w * Q (-1) = w * Uhat (-1) := by
      by_cases hw : w = 0
      · simp [hw]
      · dsimp only [Q]; rw [mergeLeft_neighborhoodAvg_neg_one hw]
    linarith [hwQ, hQ0]
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-N) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem1 : (-1 : ℤ) ∈ (Finset.Icc (-N) N).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum_unext : ∑ j ∈ Finset.Icc (-N) N, oneDimCellVol α j * mergeLeftUStep α lam w U j =
      ∑ j ∈ Finset.Icc (-N) N, oneDimCellVol α j * Uhat j := by
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem1]
    have hrest : ∑ j ∈ ((Finset.Icc (-N) N).erase 0).erase (-1),
        oneDimCellVol α j * mergeLeftUStep α lam w U j =
        ∑ j ∈ ((Finset.Icc (-N) N).erase 0).erase (-1), oneDimCellVol α j * Uhat j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [mergeLeftUStep_def, mergeLeft_stateRedistribute_of_ne hj.1]
        exact congrArg (oneDimCellVol α j * ·) (mergeLeft_neighborhoodAvg_of_ne hj.2.1 hj.1 Uhat)
    rw [hrest]; linarith [hpair_eq]
  have hterm : ∀ j : ℤ, oneDimCellVol α j * Uhat j =
      oneDimCellVol α j * U j - (lam * U j - lam * U (j - 1)) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; dsimp only [Uhat]; rw [oneDimCellVol_zero, oneDimUpwindUpdate_zero]
      rw [mul_add, ← mul_assoc α, mul_sub, mul_one, mul_div_cancel₀ _ hα,
        ← mul_assoc α (lam / α), mul_div_cancel₀ _ hα, show (0 - 1 : ℤ) = -1 by norm_num]; ring
    · dsimp only [Uhat]; rw [oneDimCellVol_of_ne hj, oneDimUpwindUpdate_of_ne U hj, one_mul]; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N - (-N) = k := ⟨(N - (-N)).toNat, by omega⟩
  have hIcc : ∀ (a : ℤ) (m : ℕ),
      ∑ j ∈ Finset.Icc a (a + m), (lam * U j - lam * U (j - 1)) =
        lam * U (a + m) - lam * U (a - 1) := fun a m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hS : Finset.Icc a (a + (m + 1 : ℕ)) =
          insert (a + (m + 1 : ℕ)) (Finset.Icc a (a + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hS, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih,
        show (a + (m + 1 : ℕ) : ℤ) - 1 = a + m by omega]; ring
  have hN_eq : N = -N + k := by omega
  have hS_eq : Finset.Icc (-N) N = Finset.Icc (-N) (-N + k) := by rw [← hN_eq]
  have htele : ∑ j ∈ Finset.Icc (-N) N, (lam * U j - lam * U (j - 1)) =
      lam * U N - lam * U (-N - 1) := by rw [hS_eq, hIcc (-N) k, ← hN_eq]
  rw [hsum_unext]; simp_rw [hterm]; rw [Finset.sum_sub_distrib, htele]; ring

end BaseUpwindAndQSpace

/-! ### 4. Second-Order SSP-RK2 and Neighborhood Slope Limiters (`main.tex:511–541`) -/

section SSPRK2AndSlopeLimiters

section SSPRK2

/-- Shu–Osher convex-combination weights `α_{ik}` of the 2-stage SSP-RK2 (Heun) method
(`\label{eqn:rk2}`, `main.tex:518–524`). -/
noncomputable def sspRk2Alpha (i k : ℕ) : ℝ :=
  if i = 1 ∧ k = 0 then 1
  else if i = 2 ∧ k = 0 then 1 / 2
  else if i = 2 ∧ k = 1 then 1 / 2
  else 0

/-- Definitional unfolding of `sspRk2Alpha`. -/
theorem sspRk2Alpha_def (i k : ℕ) :
    sspRk2Alpha i k =
      if i = 1 ∧ k = 0 then 1
      else if i = 2 ∧ k = 0 then 1 / 2
      else if i = 2 ∧ k = 1 then 1 / 2
      else 0 := rfl

/-- Evaluation of `sspRk2Alpha` at `i = 1, k = 0`. -/
@[simp, grind =]
theorem sspRk2Alpha_one_zero : sspRk2Alpha 1 0 = 1 := by simp [sspRk2Alpha_def]

/-- Evaluation of `sspRk2Alpha` at `i = 2, k = 0`. -/
@[simp, grind =]
theorem sspRk2Alpha_two_zero : sspRk2Alpha 2 0 = 1 / 2 := by simp [sspRk2Alpha_def]

/-- Evaluation of `sspRk2Alpha` at `i = 2, k = 1`. -/
@[simp, grind =]
theorem sspRk2Alpha_two_one : sspRk2Alpha 2 1 = 1 / 2 := by simp [sspRk2Alpha_def]

/-- Shu–Osher forward-Euler coefficients `β_{ik}` of the 2-stage SSP-RK2 (Heun) method
(`\label{eqn:rk2}`, `main.tex:518–524`). -/
noncomputable def sspRk2Beta (i k : ℕ) : ℝ :=
  if i = 1 ∧ k = 0 then 1
  else if i = 2 ∧ k = 1 then 1 / 2
  else 0

/-- Definitional unfolding of `sspRk2Beta`. -/
theorem sspRk2Beta_def (i k : ℕ) :
    sspRk2Beta i k =
      if i = 1 ∧ k = 0 then 1
      else if i = 2 ∧ k = 1 then 1 / 2
      else 0 := rfl

/-- Evaluation of `sspRk2Beta` at `i = 1, k = 0`. -/
@[simp, grind =]
theorem sspRk2Beta_one_zero : sspRk2Beta 1 0 = 1 := by simp [sspRk2Beta_def]

/-- Evaluation of `sspRk2Beta` at `i = 2, k = 0`. -/
@[simp, grind =]
theorem sspRk2Beta_two_zero : sspRk2Beta 2 0 = 0 := by simp [sspRk2Beta_def]

/-- Evaluation of `sspRk2Beta` at `i = 2, k = 1`. -/
@[simp, grind =]
theorem sspRk2Beta_two_one : sspRk2Beta 2 1 = 1 / 2 := by simp [sspRk2Beta_def]

private lemma sspRk2_coeff_props (i k : ℕ) :
    0 ≤ sspRk2Alpha i k ∧ 0 ≤ sspRk2Beta i k ∧ sspRk2Beta i k ≤ sspRk2Alpha i k := by
  rw [sspRk2Alpha_def, sspRk2Beta_def]
  split_ifs <;> norm_num

private lemma sspRk2Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    (∑ k : Fin i, sspRk2Alpha i k) = 1 := by
  interval_cases i
  · simp
  · rw [Fin.sum_univ_two]; norm_num

/-- Algebraic equivalence between the Layer 3 explicit Heun step `heunStep L dt u` and the
2-stage SSP-RK2 convex-combination form `u^{n+1} = (1/2) u^n + (1/2) u^2` (`\label{eqn:rk2}`,
`main.tex:518–524`) over any real module `[AddCommMonoid E] [Module ℝ E]`. -/
theorem heunStep_eq_rk2_midpoint {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) :
    heunStep L dt u =
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • ((u + dt • L u) + dt • L (u + dt • L u)) := by
  rw [heunStep_apply, smul_add (1 / 2 : ℝ) (u + dt • L u), smul_add (1 / 2 : ℝ) u (dt • L u),
    smul_smul, smul_smul, show (1 / 2 : ℝ) * dt = dt / 2 by ring,
    ← add_assoc ((1 / 2 : ℝ) • u), ← add_assoc ((1 / 2 : ℝ) • u),
    ← add_smul (1 / 2 : ℝ) (1 / 2 : ℝ) u, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    one_smul, add_assoc u, ← smul_add (dt / 2)]

/-- Identification of `heunStep L dt u` with stage `2` of Layer 3's Shu–Osher recursion
`shuOsherStages sspRk2Alpha sspRk2Beta` (`\label{eqn:rk2}`, `main.tex:518–524`). -/
theorem heunStep_eq_shuOsherStages_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u : V) :
    heunStep L dt u = shuOsherStages sspRk2Alpha sspRk2Beta L dt u 2 := by
  have h1 : shuOsherStages sspRk2Alpha sspRk2Beta L dt u 1 = u + dt • L u := by
    rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one]
    simp [one_smul, mul_one]
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero, h1, sspRk2Alpha_two_zero, sspRk2Beta_two_zero,
    sspRk2Alpha_two_one, sspRk2Beta_two_one, mul_zero, zero_smul, add_zero, heunStep_apply]
  module

/-- Strong stability preservation for `heunStep` on any convex functional `J : V → ℝ`, derived
directly from Layer 3's `gottlieb_shu_osher_ssp` (`main.tex:517–524`). -/
theorem heunStep_convex_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {dt dtFE : ℝ} (u : V)
    (hJ : ConvexOn ℝ Set.univ J) (hdt : dt ∈ Set.Icc 0 dtFE)
    (hFE : ∀ τ ∈ Set.Icc 0 dtFE, ∀ v : V, J (forwardEulerStep L τ v) ≤ J v) :
    J (heunStep L dt u) ≤ J u := by
  rw [heunStep_eq_shuOsherStages_two]
  exact gottlieb_shu_osher_ssp u hJ hFE
    (fun i _ _ k ↦ (sspRk2_coeff_props i k).1)
    (fun _ hi1 hi2 ↦ sspRk2Alpha_sum_eq_one hi1 hi2)
    (fun i _ _ k ↦ (sspRk2_coeff_props i k).2.1) hdt.1
    (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hdt.2 (sspRk2_coeff_props i k).2.1).trans
      (mul_le_mul_of_nonneg_left (sspRk2_coeff_props i k).2.2 (hdt.1.trans hdt.2)))
    2 le_rfl

/-- Convex `[lo, hi]` invariant-domain preservation for `heunStep` on any index type `ι → ℝ`. -/
theorem heunStep_mem_Icc {ι : Type*} {L : (ι → ℝ) → (ι → ℝ)} {dt dtFE lo hi : ℝ}
    {u : ι → ℝ} (hdt : dt ∈ Set.Icc 0 dtFE)
    (hFE : ∀ τ ∈ Set.Icc 0 dtFE, ∀ v : ι → ℝ,
      (∀ j, v j ∈ Set.Icc lo hi) → ∀ j, forwardEulerStep L τ v j ∈ Set.Icc lo hi)
    (hu : ∀ j, u j ∈ Set.Icc lo hi) (j : ι) :
    heunStep L dt u j ∈ Set.Icc lo hi := by
  let u1 := forwardEulerStep L dt u
  let u2 := forwardEulerStep L dt u1
  have hu2 : ∀ k, u2 k ∈ Set.Icc lo hi := hFE dt hdt u1 (hFE dt hdt u hu)
  rw [heunStep_eq_rk2_midpoint]
  simpa only [u1, u2, forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    mem_Icc_of_two_weights (by norm_num) (by norm_num) (by norm_num) (hu j) (hu2 j)

/-- Total variation diminishing (TVD) property for `heunStep` on `ℤ → ℝ` (`\label{eqn:rk2}`,
`main.tex:517–524`). -/
theorem heunStep_tvd {L : (ℤ → ℝ) → (ℤ → ℝ)} {dt dtFE : ℝ} {u : ℤ → ℝ}
    (hdt : dt ∈ Set.Icc 0 dtFE)
    (hFE : ∀ τ ∈ Set.Icc 0 dtFE, ∀ v : ℤ → ℝ, HasBoundedDiscreteTV v →
      HasBoundedDiscreteTV (forwardEulerStep L τ v) ∧
        discreteTotalVariation (forwardEulerStep L τ v) ≤ discreteTotalVariation v)
    (hTV : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (heunStep L dt u) ∧
      discreteTotalVariation (heunStep L dt u) ≤ discreteTotalVariation u := by
  let u1 := forwardEulerStep L dt u
  let u2 := forwardEulerStep L dt u1
  obtain ⟨hb1, hle1⟩ := hFE dt hdt u hTV
  obtain ⟨hb2, hle2⟩ := hFE dt hdt u1 hb1
  have hsum1 : Summable (fun j ↦ |u (j + 1) - u j|) :=
    (hasBoundedDiscreteTV_iff (u := u)).mp hTV
  have hsum2 : Summable (fun j ↦ |u2 (j + 1) - u2 j|) :=
    (hasBoundedDiscreteTV_iff (u := u2)).mp hb2
  let B : ℤ → ℝ := fun j ↦ (1 / 2 : ℝ) * |u (j + 1) - u j| + (1 / 2 : ℝ) * |u2 (j + 1) - u2 j|
  have hB_sum : Summable B := (hsum1.mul_left (1 / 2)).add (hsum2.mul_left (1 / 2))
  have hrk : heunStep L dt u = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u2 := by
    ext j; exact congrFun (heunStep_eq_rk2_midpoint L dt u) j
  have hle : ∀ j, |heunStep L dt u (j + 1) - heunStep L dt u j| ≤ B j := fun j ↦ by
    rw [hrk]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (1 / 2 * u (j + 1) + 1 / 2 * u2 (j + 1)) - (1 / 2 * u j + 1 / 2 * u2 j) =
      (1 / 2) * (u (j + 1) - u j) + (1 / 2) * (u2 (j + 1) - u2 j) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      [rw [abs_mul, abs_of_nonneg (by norm_num)]; rw [abs_mul, abs_of_nonneg (by norm_num)]]
  have h_sum : Summable (fun j ↦ |heunStep L dt u (j + 1) - heunStep L dt u j|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hB_sum
  refine ⟨(hasBoundedDiscreteTV_iff (u := heunStep L dt u)).mpr h_sum, ?_⟩
  rw [discreteTotalVariation_def]
  have hB_tsum : ∑' j, B j =
      (1 / 2 : ℝ) * discreteTotalVariation u + (1 / 2 : ℝ) * discreteTotalVariation u2 := by
    dsimp only [B]
    rw [(hsum1.mul_left (1 / 2)).tsum_add (hsum2.mul_left (1 / 2)), tsum_mul_left, tsum_mul_left,
      discreteTotalVariation_def, discreteTotalVariation_def]
  have h_tsum := (h_sum.tsum_le_tsum hle hB_sum).trans_eq hB_tsum; linarith

end SSPRK2

/-- Three-argument `minmod` slope limiter built directly from `SlopeLimiter.minmod`. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ := minmod (minmod a b) c
theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod (minmod a b) c := rfl

/-- Piecewise sign-agreement characterization of three-argument `minmod3`. -/
theorem minmod3_eq_ite (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by
  rw [minmod3_def, minmod_def]
  by_cases hpos : 0 < a ∧ 0 < b ∧ 0 < c
  · have hm : minmod a b = min a b := by
      have h1 : 0 < a ∧ 0 < b := ⟨hpos.1, hpos.2.1⟩
      rw [minmod_def]; simp only [h1, and_self, ↓reduceIte]
    have h2 : 0 < min a b ∧ 0 < c := ⟨lt_min hpos.1 hpos.2.1, hpos.2.2⟩
    rw [hm]; simp only [h2, hpos, and_self, ↓reduceIte, min_assoc]
  · by_cases hneg : a < 0 ∧ b < 0 ∧ c < 0
    · have h1 : ¬ (0 < a ∧ 0 < b) := fun h ↦ by linarith [h.1, hneg.1]
      have h2 : a < 0 ∧ b < 0 := ⟨hneg.1, hneg.2.1⟩
      have hm : minmod a b = max a b := by
        rw [minmod_def]; simp only [h1, h2, and_self, ↓reduceIte]
      have h3 : ¬ (0 < max a b ∧ 0 < c) := fun h ↦ by linarith [h.2, hneg.2.2]
      have h4 : max a b < 0 ∧ c < 0 := ⟨max_lt hneg.1 hneg.2.1, hneg.2.2⟩
      rw [hm]; simp only [h3, h4, hpos, hneg, and_self, ↓reduceIte, max_assoc]
    · simp only [hpos, hneg, ↓reduceIte]
      by_cases h1 : 0 < a ∧ 0 < b
      · have hm : minmod a b = min a b := by rw [minmod_def]; simp only [h1, and_self, ↓reduceIte]
        have h2 : ¬ (0 < min a b ∧ 0 < c) := fun h ↦ hpos ⟨h1.1, h1.2, h.2⟩
        have h3 : ¬ (min a b < 0 ∧ c < 0) := fun h ↦ by linarith [lt_min h1.1 h1.2, h.1]
        rw [hm]; simp only [h2, h3, ↓reduceIte]
      · by_cases h2 : a < 0 ∧ b < 0
        · have hm : minmod a b = max a b := by
            rw [minmod_def]; simp only [h1, h2, and_self, ↓reduceIte]
          have h3 : ¬ (0 < max a b ∧ 0 < c) := fun h ↦ by linarith [max_lt h2.1 h2.2, h.1]
          have h4 : ¬ (max a b < 0 ∧ c < 0) := fun h ↦ hneg ⟨h2.1, h2.2, h.2⟩
          rw [hm]; simp only [h3, h4, ↓reduceIte]
        · have hm : minmod a b = 0 := by rw [minmod_def]; simp only [h1, h2, ↓reduceIte]
          rw [hm]; simp only [lt_irrefl, false_and, ↓reduceIte]

@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_def, minmod_self, minmod_self]
/-- Magnitude bound `|minmod3 a b c| ≤ |c|` by the third argument. -/
theorem abs_minmod3_le_third (a b c : ℝ) : |minmod3 a b c| ≤ |c| := by
  rw [minmod3_def]; exact abs_minmod_le_right (minmod a b) c
/-- Magnitude bound `|minmod3 a b c| ≤ |a|` by the first argument. -/
theorem abs_minmod3_le_first (a b c : ℝ) : |minmod3 a b c| ≤ |a| := by
  rw [minmod3_def]; exact (abs_minmod_le_left (minmod a b) c).trans (abs_minmod_le_left a b)
/-- Magnitude bound `|minmod3 a b c| ≤ |b|` by the second argument. -/
theorem abs_minmod3_le_second (a b c : ℝ) : |minmod3 a b c| ≤ |b| := by
  rw [minmod3_def]; exact (abs_minmod_le_left (minmod a b) c).trans (abs_minmod_le_right a b)

/-- Weighted neighborhood centroid `\hat{x}_j` (`main.tex:535`) via `neighborhoodAvg`. -/
noncomputable def weightedNeighborhoodCentroid {ι : Type*} (M : ι → Finset ι)
    (w : ι → ι → ℝ) (V x : ι → ℝ) (j : ι) : ℝ := neighborhoodAvg M w V x j
theorem weightedNeighborhoodCentroid_def {ι : Type*} (M : ι → Finset ι) (w : ι → ι → ℝ)
    (V x : ι → ℝ) (j : ι) :
    weightedNeighborhoodCentroid M w V x j = neighborhoodAvg M w V x j := rfl

/-- First candidate neighborhood slope limiter on cell `0` (`\label{eq:l1}`, `main.tex:532`). -/
noncomputable def neighborhoodSlopeL1 (Q xhat : ℤ → ℝ) : ℝ :=
  minmod3 ((Q 1 - Q 0) / (xhat 1 - xhat 0))
    ((Q 1 - Q (-1)) / (xhat 1 - xhat (-1))) ((Q 0 - Q (-1)) / (xhat 0 - xhat (-1)))
theorem neighborhoodSlopeL1_def (Q xhat : ℤ → ℝ) :
    neighborhoodSlopeL1 Q xhat = minmod3 ((Q 1 - Q 0) / (xhat 1 - xhat 0))
      ((Q 1 - Q (-1)) / (xhat 1 - xhat (-1))) ((Q 0 - Q (-1)) / (xhat 0 - xhat (-1))) := rfl

/-- Second candidate neighborhood slope limiter on cell `0` (`\label{eq:l2}`, `main.tex:533`). -/
noncomputable def neighborhoodSlopeL2 (Q xhat : ℤ → ℝ) : ℝ :=
  minmod3 ((Q 1 - Q 0) / (xhat 1 - xhat 0))
    ((Q 1 - Q (-1)) / (xhat 1 - xhat (-1))) ((Q 0 - Q (-2)) / (xhat 0 - xhat (-2)))
theorem neighborhoodSlopeL2_def (Q xhat : ℤ → ℝ) :
    neighborhoodSlopeL2 Q xhat = minmod3 ((Q 1 - Q 0) / (xhat 1 - xhat 0))
      ((Q 1 - Q (-1)) / (xhat 1 - xhat (-1))) ((Q 0 - Q (-2)) / (xhat 0 - xhat (-2))) := rfl

/-- Physical cell centers `x_i` of the 1D cut-cell mesh with cut cell `0` on `[0, α h]`. -/
noncomputable def oneDimCutCellCenter (α h : ℝ) (i : ℤ) : ℝ :=
  if i < 0 then ((i : ℝ) + 1 / 2) * h else if i = 0 then (α / 2) * h
  else ((i : ℝ) - 1 / 2 + α) * h
theorem oneDimCutCellCenter_def (α h : ℝ) (i : ℤ) :
    oneDimCutCellCenter α h i =
      if i < 0 then ((i : ℝ) + 1 / 2) * h else if i = 0 then (α / 2) * h
      else ((i : ℝ) - 1 / 2 + α) * h := rfl
@[simp, grind =] theorem oneDimCutCellCenter_neg_two (α h : ℝ) :
    oneDimCutCellCenter α h (-2) = -(3 / 2) * h := by
  rw [oneDimCutCellCenter_def]; simp only [show (-2 : ℤ) < 0 by decide, ↓reduceIte]; push_cast; ring
@[simp, grind =] theorem oneDimCutCellCenter_neg_one (α h : ℝ) :
    oneDimCutCellCenter α h (-1) = -(1 / 2) * h := by
  rw [oneDimCutCellCenter_def]; simp only [show (-1 : ℤ) < 0 by decide, ↓reduceIte]; push_cast; ring
@[simp, grind =] theorem oneDimCutCellCenter_zero (α h : ℝ) :
    oneDimCutCellCenter α h 0 = (α / 2) * h := by
  rw [oneDimCutCellCenter_def]; simp only [show ¬ ((0 : ℤ) < 0) by decide, ↓reduceIte]
@[simp, grind =] theorem oneDimCutCellCenter_one (α h : ℝ) :
    oneDimCutCellCenter α h 1 = (α + 1 / 2) * h := by
  rw [oneDimCutCellCenter_def]
  simp only [show ¬ ((1 : ℤ) < 0) by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  push_cast; ring

/-- Exact evaluation of weighted neighborhood centroids `\hat{x}_{-2}, \hat{x}_{-1}, \hat{x}_0,
\hat{x}_1` on the 1D left-merging mesh. -/
theorem mergeLeft_centroid_eval {α w h : ℝ} (hw : w ≠ 0) (hV0 : α + 1 - w ≠ 0) :
    let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
      (oneDimCutCellCenter α h)
    xhat (-2) = -(3 / 2) * h ∧ xhat (-1) = -(1 / 2) * h ∧
      xhat 0 = ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h ∧
      xhat 1 = (α + 1 / 2) * h := by
  dsimp only; simp only [weightedNeighborhoodCentroid_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mergeLeft_neighborhoodAvg_of_ne (by decide) (by decide), oneDimCutCellCenter_neg_two]
  · rw [mergeLeft_neighborhoodAvg_neg_one hw, oneDimCutCellCenter_neg_one]
  · rw [mergeLeft_neighborhoodAvg_zero hV0, oneDimCutCellCenter_neg_one, oneDimCutCellCenter_zero]
    field_simp [hV0]; ring
  · rw [mergeLeft_neighborhoodAvg_of_ne (by decide) (by decide), oneDimCutCellCenter_one]

/-- Exact centroid separation `\hat{x}_0 - \hat{x}_{-1} = \mathcal{O}(α h)` and violation of
the `h / 2` separation criterion (`main.tex:538`) for `0 < α < 1 / 2` and `0 < w ≤ 1 / 2`. -/
theorem mergeLeft_centroid_diff_zero_neg_one {α w h : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2)
    (hw0 : 0 < w) (hw_le : w ≤ 1 / 2) (hh : 0 < h) :
    let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
      (oneDimCutCellCenter α h)
    xhat 0 - xhat (-1) = (α * (1 + α) / (2 * (α + 1 - w))) * h ∧
      0 < xhat 0 - xhat (-1) ∧ |xhat 0 - xhat (-1)| < h / 2 := by
  have hV0 : 0 < α + 1 - w := by linarith
  obtain ⟨_, hx_m1, hx_0, _⟩ := mergeLeft_centroid_eval hw0.ne' hV0.ne' (h := h)
  dsimp only
  have hdiff : ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h - -(1 / 2) * h =
      (α * (1 + α) / (2 * (α + 1 - w))) * h := by field_simp [hV0.ne']; ring
  rw [hx_0, hx_m1, hdiff]
  have hpos : 0 < (α * (1 + α) / (2 * (α + 1 - w))) * h :=
    mul_pos (div_pos (mul_pos hα0 (by linarith)) (by linarith)) hh
  refine ⟨rfl, hpos, ?_⟩
  rw [abs_of_pos hpos, show h / 2 = (1 / 2 : ℝ) * h by ring]
  refine mul_lt_mul_of_pos_right ?_ hh
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (α + 1 - w))]; nlinarith

/-- Uniform `> h / 2` centroid separation for `\label{eq:l2}` (`main.tex:533, 538`). -/
theorem mergeLeft_centroid_diff_ge_half {α w h : ℝ} (hα : 0 < α) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) :
    let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
      (oneDimCutCellCenter α h)
    h < xhat 0 - xhat (-2) ∧ h / 2 < xhat 0 - xhat (-2) ∧
      h / 2 < xhat 1 - xhat 0 ∧ h < xhat 1 - xhat (-1) := by
  have hV0 : 0 < α + 1 - w := by linarith
  obtain ⟨hx_m2, hx_m1, hx_0, hx_1⟩ := mergeLeft_centroid_eval hw0.ne' hV0.ne' (h := h)
  dsimp only; rw [hx_m2, hx_m1, hx_0, hx_1]
  have h0_lo : -(1 / 2) * h < ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h := by
    rw [← sub_pos, show ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h - -(1 / 2) * h =
      (α * (1 + α) / (2 * (α + 1 - w))) * h by field_simp [hV0.ne']; ring]
    exact mul_pos (div_pos (mul_pos hα (by linarith)) (by linarith)) hh
  have h0_hi : ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h ≤ (α / 2) * h := by
    rw [← sub_nonneg, show (α / 2) * h - ((α ^ 2 - (1 - w)) / (2 * (α + 1 - w))) * h =
      ((1 - w) * (1 + α) / (2 * (α + 1 - w))) * h by field_simp [hV0.ne']; ring]
    exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (by linarith)) (by linarith))
      hh.le
  have h_1_0 : (1 / 2 : ℝ) * h < (α + 1 / 2) * h - (α / 2) * h := by
    rw [show (α + 1 / 2) * h - (α / 2) * h = (1 / 2 + α / 2) * h by ring]
    nlinarith [mul_pos hα hh]
  have h_1_m1 : h < (α + 1 / 2) * h - -(1 / 2) * h := by
    rw [show (α + 1 / 2) * h - -(1 / 2) * h = (1 + α) * h by ring]; nlinarith [mul_pos hα hh]
  exact ⟨by linarith, by linarith, by linarith, h_1_m1⟩

/-- Uniform bound `|neighborhoodSlopeL2 Q xhat| ≤ |Q 0 - Q (-2)| / h` independent of `α > 0`. -/
theorem neighborhoodSlopeL2_abs_le {α w h : ℝ} (hα : 0 < α) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 < h) (Q : ℤ → ℝ) :
    let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
      (oneDimCutCellCenter α h)
    |neighborhoodSlopeL2 Q xhat| ≤ |Q 0 - Q (-2)| / h := by
  dsimp only
  set xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight w) (oneDimCellVol α)
    (oneDimCutCellCenter α h)
  have hsep := (mergeLeft_centroid_diff_ge_half hα hw0 hw1 hh).1
  rw [neighborhoodSlopeL2_def]
  refine (abs_minmod3_le_third _ _ _).trans ?_
  rw [abs_div, abs_of_pos (hh.trans hsep)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hh hsep.le

/-- Unboundedness of the backward difference quotient in `\label{eq:l1}` as `α → 0`. -/
theorem neighborhoodSlopeL1_unbounded_backward_quotient {B : ℝ} (hB : 0 < B) :
    ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight α) (oneDimCellVol α)
        (oneDimCutCellCenter α 1)
      let Q : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else 1
      B < (Q 0 - Q (-1)) / (xhat 0 - xhat (-1)) := by
  let α : ℝ := min (1 / 4) (1 / (2 * B))
  have hα0 : 0 < α := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hαh : α < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hαB : α ≤ 1 / (2 * B) := min_le_right _ _
  refine ⟨α, ⟨hα0, hαh⟩, ?_⟩; dsimp only
  obtain ⟨hdiff, hpos, _⟩ := mergeLeft_centroid_diff_zero_neg_one hα0 hαh hα0
    (hαh.le.trans (by norm_num)) one_pos
  rw [hdiff, show (α + 1 - α : ℝ) = 1 by ring, mul_one, mul_one]
  simp only [show ¬ ((0 : ℤ) ≤ -1) by decide, ↓reduceIte,
    show (-1 : ℤ) ≤ -1 by decide, sub_zero]
  rw [lt_div_iff₀ (by simpa [hdiff] using hpos)]
  have h1 : α * (1 + α) < 2 * α := by nlinarith
  have h2 : B * (α * (1 + α) / 2) < B * α := by nlinarith
  have h3 : B * α ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hαB hB.le
    rw [mul_one_div, show B / (2 * B) = 1 / 2 by field_simp [hB.ne']] at this; exact this
  linarith

/-- Separation witness between `\label{eq:l1}` and `\label{eq:l2}` (`main.tex:532–533`). -/
theorem neighborhoodSlopeL1_ne_neighborhoodSlopeL2_witness :
    let α : ℝ := 1 / 4
    let xhat := weightedNeighborhoodCentroid mergeLeftM (mergeLeftWeight α) (oneDimCellVol α)
      (oneDimCutCellCenter α 1)
    let Q : ℤ → ℝ := fun j ↦
      if j = -2 then 1 else if j = -1 then 0 else if j = 0 then 1 / 2 else 1
    neighborhoodSlopeL2 Q xhat = 0 ∧ 0 < neighborhoodSlopeL1 Q xhat := by
  intro α xhat Q
  have hx := mergeLeft_centroid_eval (α := α) (w := α) (h := 1)
    (by norm_num [α]) (by norm_num [α])
  change xhat (-2) = -(3 / 2) * 1 ∧ xhat (-1) = -(1 / 2) * 1 ∧
    xhat 0 = ((α ^ 2 - (1 - α)) / (2 * (α + 1 - α))) * 1 ∧ xhat 1 = (α + 1 / 2) * 1 at hx
  rw [neighborhoodSlopeL2_def, neighborhoodSlopeL1_def, minmod3_eq_ite, minmod3_eq_ite,
    hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  simp only [Q, α]; norm_num

end SSPRK2AndSlopeLimiters

end Papers.arxiv_2308_16332
