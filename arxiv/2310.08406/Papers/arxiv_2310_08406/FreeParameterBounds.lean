module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.ColliderModels
public import Papers.arxiv_2310_08406.RrefSystem

/-!
# Free-Parameter Feasibility Bounds and Dawid Operator Expressions

This module formalizes the coherence bounds on the RREF free parameters `z true n.succ`
(`lem:free-param-bounds`, `lem:free-param-bounds-delta`), the full reconstruction equivalence
between `FreeParamValid` and `IsCompatibleCond`, the boundary threshold implications
(`lem:bounds-conditions`, `lem:inidiv-bounds-conditions`), the joint Dawid bounds bridge
(`lem:joint-bounds`), and the free-parameter rewritings of every summand in $\Gamma$ and $\Delta$
(`lem:max-operator-expressions`) for `arXiv:2310.08406v1`.

## Main declarations

- `FreeParamSumBounds`, `FreeParamIndivBounds`, `FreeParamValid`, `condOfFreeParam`
- `isRrefSolution_condOfFreeParam`, `freeParamValid_of_isCompatibleCond`,
  `isCompatibleCond_condOfFreeParam`
- `freeParam_sumBounds_implications` (`lem:bounds-conditions`),
  `freeParam_indivBounds_implications` (`lem:inidiv-bounds-conditions`)
- `joint_dawid_bounds` (`lem:joint-bounds`)
- `gamma_y0_eq_freeParam`, `gamma_succ_eq_freeParam`, `delta_y0_eq_freeParam`,
  `delta_succ_eq_freeParam` (`lem:max-operator-expressions`)

## Source correspondence

- `Appendix/appendix_main.tex`: Lemmas `\label{lem:free-param-bounds}` (L180--207),
  `\label{lem:bounds-conditions}` (L212--233), `\label{lem:inidiv-bounds-conditions}` (L234--236),
  `\label{lem:joint-bounds}` (L241--260), `\label{lem:max-operator-expressions}` (L263--292), and
  `\label{lem:free-param-bounds-delta}` (L1468--1495).

## Formalization Notes

None for the formalized statements; in the original TeX statements of
`\label{lem:inidiv-bounds-conditions}` (L235) and `\label{lem:max-operator-expressions}` (L276),
isolated occurrences of $p^E_{11}$ are typographical slips for general $p^E_{1i}$ (proved here
for all indices).
-/

namespace Papers.arxiv_2310_08406

public section

section FeasibilityBounds

/-- Weighted-sum feasibility bounds (`eq:sum-bounds`, `lem:free-param-bounds-delta`) for free
parameters `w n = z true n.succ`. -/
def FreeParamSumBounds (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 pE0 : ℝ)
    (w : Fin N → ℝ) : Prop :=
  max ((pT11 * qx - pE0 * py 0) / qx) (pT11 - py 0) ≤ ∑ n : Fin N, py n.succ * w n ∧
    ∑ n : Fin N, py n.succ * w n ≤ min (((1 - qx) * py 0 + pT11 * qx - pE0 * py 0) / qx) pT11

/-- Definitional characterization of `FreeParamSumBounds`. -/
lemma freeParamSumBounds_iff (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 pE0 : ℝ)
    (w : Fin N → ℝ) :
    FreeParamSumBounds N qx py pT11 pE0 w ↔
      max ((pT11 * qx - pE0 * py 0) / qx) (pT11 - py 0) ≤ ∑ n : Fin N, py n.succ * w n ∧
        ∑ n : Fin N, py n.succ * w n ≤
          min (((1 - qx) * py 0 + pT11 * qx - pE0 * py 0) / qx) pT11 :=
  .rfl

/-- Individual feasibility bounds (`eq:individual-bounds`, `lem:free-param-bounds-delta`) for a
single free parameter `wn = z true n.succ`. -/
def FreeParamIndivBounds (qx pEn wn : ℝ) : Prop :=
  max 0 ((pEn - (1 - qx)) / qx) ≤ wn ∧ wn ≤ min 1 (pEn / qx)

/-- Definitional characterization of `FreeParamIndivBounds`. -/
lemma freeParamIndivBounds_iff (qx pEn wn : ℝ) :
    FreeParamIndivBounds qx pEn wn ↔
      max 0 ((pEn - (1 - qx)) / qx) ≤ wn ∧ wn ≤ min 1 (pEn / qx) :=
  .rfl

/-- Joint feasibility predicate for free parameters `w : Fin N → ℝ`: both the weighted sum bounds
and every individual interval bound hold. -/
def FreeParamValid (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) : Prop :=
  FreeParamSumBounds N qx py pT11 (pE 0) w ∧
    ∀ n : Fin N, FreeParamIndivBounds qx (pE n.succ) (w n)

/-- Definitional characterization of `FreeParamValid`. -/
lemma freeParamValid_iff (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) :
    FreeParamValid N qx py pT11 pE w ↔
      FreeParamSumBounds N qx py pT11 (pE 0) w ∧
        ∀ n : Fin N, FreeParamIndivBounds qx (pE n.succ) (w n) :=
  .rfl

/-- Constructive reconstruction of conditional probabilities `z(b, i)` from free parameters
`w : Fin N → ℝ` via the RREF formulas of `IsRrefSolution`. -/
noncomputable def condOfFreeParam (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) : Bool → Fin (N + 1) → ℝ
  | true, i => Fin.cases (pT11 / py 0 - ∑ n : Fin N, (py n.succ / py 0) * w n) w i
  | false, i =>
    Fin.cases
      ((qx / (1 - qx)) * ∑ n : Fin N, (py n.succ / py 0) * w n +
        (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0))
      (fun n ↦ pE n.succ / (1 - qx) - (qx / (1 - qx)) * w n) i

/-- Evaluation of `condOfFreeParam` at `(true, 0)`. -/
@[simp] lemma condOfFreeParam_true_zero (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) :
    condOfFreeParam N qx py pT11 pE w true 0 =
      pT11 / py 0 - ∑ n : Fin N, (py n.succ / py 0) * w n := by rfl

/-- Evaluation of `condOfFreeParam` at `(true, n.succ)`. -/
@[simp] lemma condOfFreeParam_true_succ (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) (n : Fin N) :
    condOfFreeParam N qx py pT11 pE w true n.succ = w n := by rfl

/-- Evaluation of `condOfFreeParam` at `(false, 0)`. -/
@[simp] lemma condOfFreeParam_false_zero (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) :
    condOfFreeParam N qx py pT11 pE w false 0 =
      (qx / (1 - qx)) * ∑ n : Fin N, (py n.succ / py 0) * w n +
        (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0) := by rfl

/-- Evaluation of `condOfFreeParam` at `(false, n.succ)`. -/
@[simp] lemma condOfFreeParam_false_succ (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) (n : Fin N) :
    condOfFreeParam N qx py pT11 pE w false n.succ =
      pE n.succ / (1 - qx) - (qx / (1 - qx)) * w n := by rfl

/-- `condOfFreeParam` always satisfies `IsRrefSolution`. -/
lemma isRrefSolution_condOfFreeParam (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ) (pT11 : ℝ)
    (pE : Fin (N + 1) → ℝ) (w : Fin N → ℝ) :
    IsRrefSolution N qx py pT11 pE (condOfFreeParam N qx py pT11 pE w) := by
  rw [isRrefSolution_iff]
  exact ⟨by simp, by simp, fun n ↦ by simp⟩

/-- Any RREF solution equals `condOfFreeParam` evaluated at its free parameters `z true ·.succ`. -/
lemma eq_condOfFreeParam_of_isRrefSolution {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hr : IsRrefSolution N qx py pT11 pE z) :
    z = condOfFreeParam N qx py pT11 pE (fun n ↦ z true n.succ) := by
  rw [isRrefSolution_iff] at hr
  rcases hr with ⟨hz00, hz10, hz0n⟩
  funext b i
  cases b
  · refine Fin.cases ?_ ?_ i
    · rw [condOfFreeParam_false_zero]; exact hz00
    · intro n; rw [condOfFreeParam_false_succ]; exact hz0n n
  · refine Fin.cases ?_ ?_ i
    · rw [condOfFreeParam_true_zero]; exact hz10
    · intro n; rw [condOfFreeParam_true_succ]

private lemma sum_py_div_py0_eq {N : ℕ} (py : Fin (N + 1) → ℝ) (w : Fin N → ℝ) :
    ∑ n : Fin N, (py n.succ / py 0) * w n = (∑ n : Fin N, py n.succ * w n) / py 0 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Lemmas (`lem:free-param-bounds`, `lem:free-param-bounds-delta`)** (necessity): any
compatible conditional distribution `z` obeys `FreeParamValid` on its free parameters
`fun n ↦ z true n.succ`. -/
theorem freeParamValid_of_isCompatibleCond {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    FreeParamValid N qx py pT11 pE (fun n ↦ z true n.succ) := by
  have hcompat := compatibility_identity hz
  rw [isCompatibleCond_iff] at hz
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hsys : IsRrefSolution N qx py pT11 pE z :=
    (marginal_system_iff_isRrefSolution (ne_of_gt h1qx) (ne_of_gt hpy0) hcompat z).mp hz.2
  rcases hz with ⟨hz01, _, _, _⟩
  rw [isRrefSolution_iff] at hsys
  rcases hsys with ⟨hz00, hz10, hz0n⟩
  rw [freeParamValid_iff, freeParamSumBounds_iff]
  have hdiv : ∑ n : Fin N, (py n.succ / py 0) * z true n.succ =
      (∑ n : Fin N, py n.succ * z true n.succ) / py 0 :=
    sum_py_div_py0_eq py _
  refine ⟨⟨?_, ?_⟩, fun n ↦ ?_⟩
  · refine max_le ?_ ?_
    · have hz00_ge : 0 ≤ z false 0 := (hz01 false 0).1
      rw [hz00, hdiv] at hz00_ge
      have hm := mul_nonneg (mul_nonneg h1qx.le hpy0.le) hz00_ge
      have hsimp : (1 - qx) * py 0 * ((qx / (1 - qx)) *
          ((∑ n : Fin N, py n.succ * z true n.succ) / py 0) +
          (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)) =
          qx * (∑ n : Fin N, py n.succ * z true n.succ) + (pE 0 * py 0 - pT11 * qx) := by
        field_simp [ne_of_gt h1qx, ne_of_gt hpy0]
      rw [hsimp] at hm
      rw [div_le_iff₀ hq0]
      linarith
    · have hz10_le : z true 0 ≤ 1 := (hz01 true 0).2
      rw [hz10, hdiv] at hz10_le
      have hm := mul_le_mul_of_nonneg_left hz10_le hpy0.le
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hpy0), mul_div_cancel₀ _ (ne_of_gt hpy0)] at hm
      linarith
  · refine le_min ?_ ?_
    · have hz00_le : z false 0 ≤ 1 := (hz01 false 0).2
      rw [hz00, hdiv] at hz00_le
      have hm := mul_le_mul_of_nonneg_left hz00_le (mul_nonneg h1qx.le hpy0.le)
      have hsimp : (1 - qx) * py 0 * ((qx / (1 - qx)) *
          ((∑ n : Fin N, py n.succ * z true n.succ) / py 0) +
          (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)) =
          qx * (∑ n : Fin N, py n.succ * z true n.succ) + (pE 0 * py 0 - pT11 * qx) := by
        field_simp [ne_of_gt h1qx, ne_of_gt hpy0]
      rw [hsimp, mul_one] at hm
      rw [le_div_iff₀ hq0]
      linarith
    · have hz10_ge : 0 ≤ z true 0 := (hz01 true 0).1
      rw [hz10, hdiv] at hz10_ge
      have hm := mul_nonneg hpy0.le hz10_ge
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hpy0), mul_div_cancel₀ _ (ne_of_gt hpy0)] at hm
      linarith
  · rw [freeParamIndivBounds_iff]
    refine ⟨max_le (hz01 true n.succ).1 ?_, le_min (hz01 true n.succ).2 ?_⟩
    · have hz_le : z false n.succ ≤ 1 := (hz01 false n.succ).2
      rw [hz0n n] at hz_le
      have hm := mul_le_mul_of_nonneg_left hz_le h1qx.le
      have hsimp : (1 - qx) * (pE n.succ / (1 - qx) - (qx / (1 - qx)) * z true n.succ) =
          pE n.succ - qx * z true n.succ := by
        field_simp [ne_of_gt h1qx]
      rw [hsimp, mul_one] at hm
      rw [div_le_iff₀ hq0]
      linarith
    · have hz_ge : 0 ≤ z false n.succ := (hz01 false n.succ).1
      rw [hz0n n] at hz_ge
      have hm := mul_nonneg h1qx.le hz_ge
      have hsimp : (1 - qx) * (pE n.succ / (1 - qx) - (qx / (1 - qx)) * z true n.succ) =
          pE n.succ - qx * z true n.succ := by
        field_simp [ne_of_gt h1qx]
      rw [hsimp] at hm
      rw [le_div_iff₀ hq0]
      linarith

/-- **Lemmas (`lem:free-param-bounds`, `lem:free-param-bounds-delta`)** (sufficiency): any free
parameter vector `w : Fin N → ℝ` satisfying `FreeParamValid` reconstructs a coherent compatible
distribution via `condOfFreeParam`. -/
theorem isCompatibleCond_condOfFreeParam {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {w : Fin N → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hw : FreeParamValid N qx py pT11 pE w) :
    IsCompatibleCond N qx py pT10 pT11 pE (condOfFreeParam N qx py pT11 pE w) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
  have hsys := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
    (ne_of_gt hpy0) hcompat (condOfFreeParam N qx py pT11 pE w)).mpr hr
  rw [freeParamValid_iff, freeParamSumBounds_iff] at hw
  rcases hw with ⟨⟨hsum_lo, hsum_hi⟩, hindiv⟩
  have hdiv : ∑ n : Fin N, (py n.succ / py 0) * w n = (∑ n : Fin N, py n.succ * w n) / py 0 :=
    sum_py_div_py0_eq py w
  rw [isCompatibleCond_iff]
  refine ⟨fun b i ↦ ?_, hsys⟩
  cases b
  · refine Fin.cases ?_ ?_ i
    · rw [condOfFreeParam_false_zero, hdiv]
      have hl := (div_le_iff₀ hq0).mp ((le_max_left _ _).trans hsum_lo)
      have hu := (le_div_iff₀ hq0).mp (hsum_hi.trans (min_le_left _ _))
      have hident : (1 - qx) * py 0 * ((qx / (1 - qx)) *
          ((∑ n : Fin N, py n.succ * w n) / py 0) +
          (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)) =
          qx * (∑ n : Fin N, py n.succ * w n) + (pE 0 * py 0 - pT11 * qx) := by
        field_simp [ne_of_gt h1qx, ne_of_gt hpy0]
      have hprod : 0 < (1 - qx) * py 0 := mul_pos h1qx hpy0
      constructor
      · rw [← mul_nonneg_iff_of_pos_left hprod, hident]; linarith
      · rw [← mul_le_mul_iff_left₀ hprod, one_mul, mul_comm _ ((1 - qx) * py 0), hident]
        linarith
    · intro n
      rw [condOfFreeParam_false_succ]
      have hn := hindiv n
      rw [freeParamIndivBounds_iff] at hn
      have hl := (div_le_iff₀ hq0).mp ((le_max_right _ _).trans hn.1)
      have hu := (le_div_iff₀ hq0).mp (hn.2.trans (min_le_right _ _))
      have hident : (1 - qx) * (pE n.succ / (1 - qx) - (qx / (1 - qx)) * w n) =
          pE n.succ - qx * w n := by
        field_simp [ne_of_gt h1qx]
      constructor
      · rw [← mul_nonneg_iff_of_pos_left h1qx, hident]; linarith
      · rw [← mul_le_mul_iff_left₀ h1qx, one_mul, mul_comm _ (1 - qx), hident]; linarith
  · refine Fin.cases ?_ ?_ i
    · rw [condOfFreeParam_true_zero, hdiv]
      have hl : pT11 - py 0 ≤ ∑ n : Fin N, py n.succ * w n :=
        (le_max_right _ _).trans hsum_lo
      have hu : ∑ n : Fin N, py n.succ * w n ≤ pT11 := hsum_hi.trans (min_le_right _ _)
      have hident : py 0 * (pT11 / py 0 - (∑ n : Fin N, py n.succ * w n) / py 0) =
          pT11 - ∑ n : Fin N, py n.succ * w n := by
        rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hpy0), mul_div_cancel₀ _ (ne_of_gt hpy0)]
      constructor
      · rw [← mul_nonneg_iff_of_pos_left hpy0, hident]; linarith
      · rw [← mul_le_mul_iff_left₀ hpy0, one_mul, mul_comm _ (py 0), hident]; linarith
    · intro n
      rw [condOfFreeParam_true_succ]
      have hn := hindiv n
      rw [freeParamIndivBounds_iff] at hn
      exact ⟨(le_max_left _ _).trans hn.1, hn.2.trans (min_le_left _ _)⟩

end FeasibilityBounds

section ThresholdLemmas

/-- **Lemma (`lem:bounds-conditions`)**: exact strict and non-strict comparisons governing which
branch attains the maximum/minimum in `FreeParamSumBounds` (generalized to arbitrary `qx > 0`). -/
theorem freeParam_sumBounds_implications {qx py0 pT11 pE0 : ℝ} (hq0 : 0 < qx) (hpy0 : 0 < py0) :
    (pE0 < qx ↔ (pT11 * qx - pE0 * py0) / qx > pT11 - py0) ∧
      (qx ≤ pE0 ↔ (pT11 * qx - pE0 * py0) / qx ≤ pT11 - py0) ∧
      (pE0 < 1 - qx ↔ pT11 < ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx) ∧
      (1 - qx ≤ pE0 ↔ ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx ≤ pT11) := by
  have hc1 : (pT11 * qx - pE0 * py0) / qx > pT11 - py0 ↔ pE0 < qx := by
    rw [gt_iff_lt, lt_div_iff₀ hq0]
    have hdiff : pT11 * qx - pE0 * py0 - (pT11 - py0) * qx = py0 * (qx - pE0) := by ring
    constructor
    · intro h
      have hp : 0 < py0 * (qx - pE0) := by linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left hpy0).mp hp)
    · intro h
      have hp : 0 < py0 * (qx - pE0) := mul_pos hpy0 (sub_pos.mpr h)
      linarith
  have hc2 : (pT11 * qx - pE0 * py0) / qx ≤ pT11 - py0 ↔ qx ≤ pE0 := by
    rw [← not_lt, ← gt_iff_lt, hc1, not_lt]
  have hc3 : pT11 < ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx ↔ pE0 < 1 - qx := by
    rw [lt_div_iff₀ hq0]
    have hdiff : (1 - qx) * py0 + pT11 * qx - pE0 * py0 - pT11 * qx = py0 * ((1 - qx) - pE0) := by
      ring
    constructor
    · intro h
      have hp : 0 < py0 * ((1 - qx) - pE0) := by linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left hpy0).mp hp)
    · intro h
      have hp : 0 < py0 * ((1 - qx) - pE0) := mul_pos hpy0 (sub_pos.mpr h)
      linarith
  have hc4 : ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx ≤ pT11 ↔ 1 - qx ≤ pE0 := by
    rw [← not_lt, hc3, not_lt]
  exact ⟨hc1.symm, hc2.symm, hc3.symm, hc4.symm⟩

/-- **Lemma (`lem:inidiv-bounds-conditions`)**: sign/bound implications for the individual free
parameter endpoints `(pE i - (1 - qx)) / qx` and `pE i / qx` (for arbitrary index `i` and
`qx > 0`). -/
theorem freeParam_indivBounds_implications {qx pEi : ℝ} (hq0 : 0 < qx) :
    (1 - qx ≤ pEi ↔ 0 ≤ (pEi - (1 - qx)) / qx) ∧
      (1 - qx < pEi ↔ 0 < (pEi - (1 - qx)) / qx) ∧
      (pEi ≤ qx ↔ pEi / qx ≤ 1) ∧
      (pEi < qx ↔ pEi / qx < 1) := by
  exact ⟨⟨fun h ↦ div_nonneg (sub_nonneg.mpr h) hq0.le,
      fun h ↦ sub_nonneg.mp (by
        have hmul := mul_nonneg h hq0.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hq0)] at hmul)⟩,
    ⟨fun h ↦ div_pos (sub_pos.mpr h) hq0,
      fun h ↦ sub_pos.mp ((div_pos_iff.mp h).elim (fun a ↦ a.1) (fun a ↦ by linarith))⟩,
    div_le_one hq0 |>.symm,
    div_lt_one hq0 |>.symm⟩

/-- **Lemma (`lem:joint-bounds`)**: joint Dawid--Musio--Murtas bounds on `PNS` for a collider SCM
`S : ColliderSCM N Ω 𝒰` (direct wrapper around `ColliderSCM.dawid_bounds`). -/
theorem joint_dawid_bounds {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒰 : Fin 3 → Type*}
    [∀ v, MeasurableSpace (𝒰 v)] (S : ColliderSCM N Ω 𝒰) :
    deltaOfCond N S.pY S.zCond ≤ S.pns ∧
      S.pns ≤ S.pT true - gammaOfCond N S.pY S.zCond :=
  S.dawid_bounds

end ThresholdLemmas

section MaxOperatorExpressions

/-- **Lemma (`lem:max-operator-expressions`, `eq:max-operator-free-parameter-0`)**:
free-parameter expression for the $Y = 0$ defect term in $\Gamma(z)$. -/
theorem gamma_y0_eq_freeParam {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy0 : py 0 ≠ 0) (hz : IsRrefSolution N qx py pT11 pE z) :
    z true 0 - (1 - z false 0) =
      (pE 0 - (1 - qx)) / (1 - qx) +
        ((∑ n : Fin N, py n.succ * z true n.succ - pT11) / py 0) * (qx / (1 - qx) - 1) := by
  rw [isRrefSolution_iff] at hz
  rcases hz with ⟨hz00, hz10, _⟩
  rw [hz00, hz10, sum_py_div_py0_eq py]
  field_simp [hq1, hpy0]
  ring

/-- **Lemma (`lem:max-operator-expressions`, `eq:max-operator-free-parameter-i`)**:
free-parameter expression for the $Y = n + 1$ defect term in $\Gamma(z)$ (general index `n`). -/
theorem gamma_succ_eq_freeParam {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hz : IsRrefSolution N qx py pT11 pE z) (n : Fin N) :
    z true n.succ - (1 - z false n.succ) =
      z true n.succ * (1 - qx / (1 - qx)) + (pE n.succ - (1 - qx)) / (1 - qx) := by
  rw [isRrefSolution_iff] at hz
  rw [hz.2.2 n]
  field_simp [hq1]
  ring

/-- **Lemma (`lem:max-operator-expressions`)**: free-parameter expression for the $Y = 0$ term in
$\Delta(z)$. -/
theorem delta_y0_eq_freeParam {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy0 : py 0 ≠ 0) (hz : IsRrefSolution N qx py pT11 pE z) :
    z true 0 - z false 0 =
      (pT11 - pE 0 * py 0 - ∑ n : Fin N, py n.succ * z true n.succ) / ((1 - qx) * py 0) := by
  rw [isRrefSolution_iff] at hz
  rcases hz with ⟨hz00, hz10, _⟩
  rw [hz00, hz10, sum_py_div_py0_eq py]
  field_simp [hq1, hpy0]
  ring

/-- **Lemma (`lem:max-operator-expressions`)**: free-parameter expression for the $Y = n + 1$ term
in $\Delta(z)$. -/
theorem delta_succ_eq_freeParam {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hz : IsRrefSolution N qx py pT11 pE z) (n : Fin N) :
    z true n.succ - z false n.succ = (z true n.succ - pE n.succ) / (1 - qx) := by
  rw [isRrefSolution_iff] at hz
  rw [hz.2.2 n]
  field_simp [hq1]
  ring

end MaxOperatorExpressions

section PhiThetaTerms

/-- Upper-bound penalty term $\Phi_i(q_x, p_{y_i}, p^E_{1i})$ from Theorems 1--3 and 6. -/
noncomputable def phiTerm (qx pyi pEi : ℝ) : ℝ :=
  if max (1 - qx) qx ≤ pEi then
    pyi * (pEi - max (1 - qx) qx) / min (1 - qx) qx
  else 0

/-- Definitional unfolding of `phiTerm`. -/
lemma phiTerm_def (qx pyi pEi : ℝ) :
    phiTerm qx pyi pEi =
      if max (1 - qx) qx ≤ pEi then
        pyi * (pEi - max (1 - qx) qx) / min (1 - qx) qx
      else 0 := by
  rfl

/-- Equivalence of `phiTerm` with positive-part form
$p_{y_i} \max(0, p^E_{1i} - \max(1 - q_x, q_x)) / \min(1 - q_x, q_x)$. -/
lemma phiTerm_eq_max (qx pyi pEi : ℝ) :
    phiTerm qx pyi pEi = pyi * max 0 (pEi - max (1 - qx) qx) / min (1 - qx) qx := by
  rw [phiTerm_def]
  by_cases h : max (1 - qx) qx ≤ pEi
  · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, zero_div]

/-- Nonnegativity of `phiTerm` when $q_x \in (0, 1)$ and $p_{y_i} \ge 0$. -/
lemma phiTerm_nonneg {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : 0 ≤ pyi) :
    0 ≤ phiTerm qx pyi pEi := by
  rw [phiTerm_eq_max]
  exact div_nonneg (mul_nonneg hpy (le_max_left 0 _)) (le_min (sub_pos.mpr hq1).le hq0.le)

/-- `phiTerm` vanishes whenever $p^E_{1i} \le \max(1 - q_x, q_x)$. -/
lemma phiTerm_eq_zero_of_le {qx pyi pEi : ℝ} (h : pEi ≤ max (1 - qx) qx) :
    phiTerm qx pyi pEi = 0 := by
  rw [phiTerm_eq_max, max_eq_left (sub_nonpos.mpr h), mul_zero, zero_div]

/-- Lower-tail upper-bound penalty term $\Theta_i(q_x, p_{y_i}, p^E_{1i})$ from Theorems 1--3 and 6.
-/
noncomputable def thetaTerm (qx pyi pEi : ℝ) : ℝ :=
  if pEi ≤ min (1 - qx) qx then
    pyi * (min (1 - qx) qx - pEi) / min (1 - qx) qx
  else 0

/-- Definitional unfolding of `thetaTerm`. -/
lemma thetaTerm_def (qx pyi pEi : ℝ) :
    thetaTerm qx pyi pEi =
      if pEi ≤ min (1 - qx) qx then
        pyi * (min (1 - qx) qx - pEi) / min (1 - qx) qx
      else 0 := by
  rfl

/-- Equivalence of `thetaTerm` with positive-part form
$p_{y_i} \max(0, \min(1 - q_x, q_x) - p^E_{1i}) / \min(1 - q_x, q_x)$. -/
lemma thetaTerm_eq_max (qx pyi pEi : ℝ) :
    thetaTerm qx pyi pEi = pyi * max 0 (min (1 - qx) qx - pEi) / min (1 - qx) qx := by
  rw [thetaTerm_def]
  by_cases h : pEi ≤ min (1 - qx) qx
  · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, zero_div]

/-- Nonnegativity of `thetaTerm` when $q_x \in (0, 1)$ and $p_{y_i} \ge 0$. -/
lemma thetaTerm_nonneg {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : 0 ≤ pyi) :
    0 ≤ thetaTerm qx pyi pEi := by
  rw [thetaTerm_eq_max]
  exact div_nonneg (mul_nonneg hpy (le_max_left 0 _)) (le_min (sub_pos.mpr hq1).le hq0.le)

/-- `thetaTerm` vanishes whenever $\min(1 - q_x, q_x) \le p^E_{1i}$. -/
lemma thetaTerm_eq_zero_of_le {qx pyi pEi : ℝ} (h : min (1 - qx) qx ≤ pEi) :
    thetaTerm qx pyi pEi = 0 := by
  rw [thetaTerm_eq_max, max_eq_left (sub_nonpos.mpr h), mul_zero, zero_div]

end PhiThetaTerms

end

end Papers.arxiv_2310_08406
