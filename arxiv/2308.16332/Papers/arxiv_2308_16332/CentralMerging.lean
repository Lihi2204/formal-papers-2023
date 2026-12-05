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

public import Papers.arxiv_2308_16332.PlanarNormalMerging

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Central Merging State Redistribution Monotonicity (Properties 4–5)

Formalization of Properties 4–5 (2×2 and 3×3 central merging on a 45° ramp, `main.tex:455–491`,
`SM2.1`–`SM2.2` in `supplementary_materials.pdf` pp. 3–5, `2D_6_main.tex`, `2D_7_main.tex`,
`2D_8.tex`, `2D_9.tex`) of Berger–Giuliani, *A new provably stable weighted state redistribution
algorithm* (`arXiv:2308.16332`), plus the general singleton-neighborhood monotonicity
helper `srd_singleton_mem_Icc`.

## Main declarations and source correspondence

- **Property 4 — 2×2 Central Merging on `Fin 9` (`SM2.1`, `\label{eqn:weights_central}`)**:
  `central2x2M` (`_def`, `_apply`), `central2x2W` (`_def`, `_apply`),
  `central2x2Inflow` (`_def`, `_apply`), `centralAlpha45` (`_def`, `_apply`),
  `centralLam45` (`_def`, `_apply`), `central2x2ZeroCoeff` (`_def`, `_apply`),
  `central2x2W_mem_iff_central2x2M_mem`, `central2x2_self_mem_W`,
  `central2x2W_eq_thresholdRedistWeight`, `erratum3_2x2_weights_counterexample`,
  `central2x2_neighborhoodAvg_zero_eq` (`(SM2.2)`), `central2x2_SM23_eq` (`(SM2.3)`),
  `central2x2ZeroCoeff_nonneg`, `srd_singleton_mem_Icc`, `central2x2_threshold_mem_Icc`,
  `central2x2_threshold_conservation`.
- **Property 5 — 3×3 Central Merging on `Fin 11` (`SM2.2`, `(SM2.4)`)**:
  `central3x3M` (`_def`, `_apply`), `central3x3W` (`_def`, `_apply`),
  `central3x3Inflow` (`_def`, `_apply`), `central3x3Alpha` (`_def`, `_apply`),
  `central3x3Lam` (`_def`, `_apply`), `central3x3ZeroCoeff` (`_def`, `_apply`),
  `central3x3W_mem_iff_central3x3M_mem`, `central3x3_self_mem_W`,
  `central3x3_neighborhoodAvg_zero_eq` (`(SM2.4)`), `central3x3_restAvg_four_eq`,
  `central3x3_Q9_coeff_eq`, `central3x3_no_symmetric_monotone_weights`,
  `central3x3_nonsymmetric_neg_of_pos`, `central3x3_threshold_neg_witness`.

## Formalization notes

- **Note 3 (`main.tex:480`)**: Prints `w_{2,2} = w_{1,1} = 1/2 - α_0`, whereas Eq. (4.6) with
  `N_1 = N_2 = 3` and `w_{1,0} = w_{1,4} = 1/2 - α_0` gives `w_{2,2} = w_{1,1} = 2 α_0`. Misprinted
  weights fail unit row sums, constant reproduction, and conservation for every `α_0 ≠ 1/6`.
- **`supplementary_materials.pdf` (`SM2.1`, `SM2.2`, `main.tex:459`)**: `(SM2.1)` swaps indices in
  `\lambda_{0,1}, \lambda_{2,0}`; `(SM2.2)` denotes `restNeighborhoodAvg` by `\widetilde{Q}_i`;
  `main.tex:459` prints `N_0 = 3` for 3×3 central merging whereas `(SM2.4)` sets `W_0 = \{0\}`;
  Fig. SM1 assigns `C_9` to both `[0,1]×[1,2]` (`9 : Fin 11`) and `[-4,-3]×[-2,-1]` (`10 : Fin 11`);
  SM5 duplicates lines 62–70.
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open NumericalAnalysis.FiniteVolume

/-! ### 1. Property 4: 2×2 Central Merging on `Fin 9` (`SM2.1`, `eqn:weights_central`) -/

section Central2x2

/-- Merging neighborhoods `M_j` on `Fin 9` for 2×2 central merging (cell `3` is an isolated dummy
cell so indices `0..8` match Fig. SM1 verbatim). -/
def central2x2M (j : Fin 9) : Finset (Fin 9) :=
  if j = 0 then {0, 1, 2, 5} else if j = 4 then {1, 4} else if j = 6 then {2, 6} else {j}

/-- Definitional unfolding of `central2x2M`. -/
theorem central2x2M_def (j : Fin 9) : central2x2M j =
    if j = 0 then {0, 1, 2, 5} else if j = 4 then {1, 4}
    else if j = 6 then {2, 6} else {j} := rfl

@[simp, grind =] theorem central2x2M_apply (j : Fin 9) : central2x2M j =
    if j = 0 then {0, 1, 2, 5} else if j = 4 then {1, 4}
    else if j = 6 then {2, 6} else {j} := rfl

/-- Update sets `W_i` on `Fin 9` for 2×2 central merging. -/
def central2x2W (i : Fin 9) : Finset (Fin 9) :=
  if i = 1 then {0, 1, 4} else if i = 2 then {0, 2, 6} else if i = 5 then {0, 5} else {i}

/-- Definitional unfolding of `central2x2W`. -/
theorem central2x2W_def (i : Fin 9) : central2x2W i =
    if i = 1 then {0, 1, 4} else if i = 2 then {0, 2, 6}
    else if i = 5 then {0, 5} else {i} := rfl

@[simp, grind =] theorem central2x2W_apply (i : Fin 9) : central2x2W i =
    if i = 1 then {0, 1, 4} else if i = 2 then {0, 2, 6}
    else if i = 5 then {0, 5} else {i} := rfl

/-- Exact reciprocity `j ∈ central2x2W i ↔ i ∈ central2x2M j` on `Fin 9`. -/
theorem central2x2W_mem_iff_central2x2M_mem (i j : Fin 9) :
    j ∈ central2x2W i ↔ i ∈ central2x2M j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Reflexivity `i ∈ central2x2W i` on `Fin 9`. -/
theorem central2x2_self_mem_W (i : Fin 9) : i ∈ central2x2W i := by
  fin_cases i <;> decide

/-- Inflow neighbor sets on `Fin 9` for 2×2 central merging with velocity `[1, 1]`. -/
def central2x2Inflow (i : Fin 9) : Finset (Fin 9) :=
  if i = 0 then {2} else if i = 1 then {0, 5}
  else if i = 2 then {6, 7} else if i = 5 then {2, 8} else ∅

/-- Definitional unfolding of `central2x2Inflow`. -/
theorem central2x2Inflow_def (i : Fin 9) : central2x2Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5}
    else if i = 2 then {6, 7} else if i = 5 then {2, 8} else ∅ := rfl

@[simp, grind =] theorem central2x2Inflow_apply (i : Fin 9) : central2x2Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5}
    else if i = 2 then {6, 7} else if i = 5 then {2, 8} else ∅ := rfl

/-- Volume fractions `α_i` on `Fin 9` for the 45° ramp (`(SM2.1)`). -/
noncomputable def centralAlpha45 (l : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 ∨ i = 4 ∨ i = 6 then l ^ 2 / 2
  else if i = 1 ∨ i = 2 then 1 - (1 - l) ^ 2 / 2 else 1

/-- Definitional unfolding of `centralAlpha45`. -/
theorem centralAlpha45_def (l : ℝ) (i : Fin 9) : centralAlpha45 l i =
    if i = 0 ∨ i = 4 ∨ i = 6 then l ^ 2 / 2
    else if i = 1 ∨ i = 2 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

@[simp, grind =] theorem centralAlpha45_apply (l : ℝ) (i : Fin 9) : centralAlpha45 l i =
    if i = 0 ∨ i = 4 ∨ i = 6 then l ^ 2 / 2
    else if i = 1 ∨ i = 2 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

/-- Inflow CFL numbers `λ_{i, k}` on `Fin 9` with `dt / h = cfl / 2` for velocity `[1, 1]`. -/
noncomputable def centralLam45 (l cfl : ℝ) (i k : Fin 9) : ℝ :=
  if i = 0 then (if k = 2 then cfl / 2 * l else 0)
  else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
  else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
  else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
  else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0) else 0

/-- Definitional unfolding of `centralLam45`. -/
theorem centralLam45_def (l cfl : ℝ) (i k : Fin 9) :
    centralLam45 l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
      else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0) else 0 := rfl

@[simp, grind =] theorem centralLam45_apply (l cfl : ℝ) (i k : Fin 9) :
    centralLam45 l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
      else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0) else 0 := rfl

/-- Exact identification of `thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2)`
with `(4.2)` (`\label{eqn:weights_central}`), proving `w_{1,1} = w_{2,2} = 2 * α_0` and
`∑ j ∈ central2x2W i, w i j = 1` for all `i : Fin 9`. -/
theorem central2x2W_eq_thresholdRedistWeight (l : ℝ) :
    let w := thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2)
    let α0 := centralAlpha45 l 0
    w 0 0 = 1 ∧ w 1 0 = 1 / 2 - α0 ∧ w 1 4 = 1 / 2 - α0 ∧ w 1 1 = 2 * α0 ∧
      w 2 0 = 1 / 2 - α0 ∧ w 2 6 = 1 / 2 - α0 ∧ w 2 2 = 2 * α0 ∧
      w 5 0 = 1 - 2 * α0 ∧ w 5 5 = 2 * α0 ∧
      (∀ i j, j ∉ central2x2W i → w i j = 0) ∧
      (∀ i, ∑ j ∈ central2x2W i, w i j = 1) := by
  dsimp only
  have h1 := thresholdRedistWeight_three (centralAlpha45 l) (1 / 2)
    (by decide : central2x2W 1 = {1, 0, 4}) (by decide) (by decide) (by decide)
  have h2 := thresholdRedistWeight_three (centralAlpha45 l) (1 / 2)
    (by decide : central2x2W 2 = {2, 0, 6}) (by decide) (by decide) (by decide)
  have h5 := thresholdRedistWeight_two (centralAlpha45 l) (1 / 2)
    (by decide : central2x2W 5 = {5, 0}) (by decide)
  have ha0 : centralAlpha45 l 0 = l ^ 2 / 2 := by simp [centralAlpha45_apply]
  have ha4 : centralAlpha45 l 4 = l ^ 2 / 2 := by simp [centralAlpha45_apply]
  have ha6 : centralAlpha45 l 6 = l ^ 2 / 2 := by simp [centralAlpha45_apply]
  refine ⟨thresholdRedistWeight_singleton (centralAlpha45 l) (1 / 2)
      (by decide : central2x2W 0 = {0}),
    by linarith [h1.1, ha0], by linarith [h1.2.1, ha0, ha4], by linarith [h1.2.2, ha0, ha4],
    by linarith [h2.1, ha0], by linarith [h2.2.1, ha0, ha6], by linarith [h2.2.2, ha0, ha6],
    by linarith [h5.1, ha0], by linarith [h5.2, ha0],
    fun _ _ hj ↦ thresholdRedistWeight_of_notMem hj,
    fun i ↦ sum_thresholdRedistWeight_eq_one (centralAlpha45 l) (1 / 2) (central2x2_self_mem_W i)⟩

private noncomputable def central2x2ErrW (a : ℝ) (i j : Fin 9) : ℝ :=
  if i = 1 then (if j ∈ central2x2W 1 then 1 / 2 - a else 0)
  else if i = 2 then (if j ∈ central2x2W 2 then 1 / 2 - a else 0)
  else if i = 5 then (if j = 0 then 1 - 2 * a else if j = 5 then 2 * a else 0)
  else if j = i then 1 else 0

private lemma erratum3_2x2_sum_diff_lt {a l : ℝ} (hl0 : 0 < l)
    (ha : a = l ^ 2 / 2) (hlt : a < 1 / 2) :
    ∑ i : Fin 9, centralAlpha45 l i *
        stateRedistribute central2x2W (central2x2ErrW a)
          (neighborhoodAvg central2x2M (central2x2ErrW a) (centralAlpha45 l) (fun _ ↦ 1)) i -
        ∑ m : Fin 9, centralAlpha45 l m * (1 : ℝ) =
      (1 / 2 - 3 * a) * (centralAlpha45 l 1 + centralAlpha45 l 2) := by
  have ha_nn : 0 ≤ a := by rw [ha]; positivity
  have hα_pos : ∀ m : Fin 9, 0 < centralAlpha45 l m := fun m ↦ by
    simp only [centralAlpha45_apply]; split_ifs <;> nlinarith
  have hV_nonneg : ∀ j m : Fin 9, m ∈ central2x2M j → 0 ≤ central2x2ErrW a m j := by
    intro j m _; fin_cases m <;> simp [central2x2ErrW] <;> split_ifs <;> linarith
  have hV_nz : ∀ j : Fin 9,
      weightedNeighborhoodVol central2x2M (central2x2ErrW a) (centralAlpha45 l) j ≠ 0 := fun j ↦
    (weightedNeighborhoodVol_pos (hV_nonneg j) (fun m _ ↦ (hα_pos m).le) (m₀ := j)
      (by revert j; decide) (by
        rcases (by revert j; decide : j = 1 ∨ j = 2 ∨ j = 5 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 5)) with
          rfl | rfl | rfl | ⟨h1, h2, h5⟩
        · simp only [central2x2ErrW, ↓reduceIte, show (1 : Fin 9) ∈ central2x2W 1 from by decide]
          linarith
        · simp only [central2x2ErrW, ↓reduceIte, Fin.reduceEq,
            show (2 : Fin 9) ∈ central2x2W 2 from by decide]; linarith
        · simp only [central2x2ErrW, ↓reduceIte, Fin.reduceEq]
          exact mul_pos (by norm_num) (ha_nn.lt_of_ne' (by rw [ha]; positivity))
        · simp only [central2x2ErrW, h1, h2, h5, ↓reduceIte]; norm_num)
      (hα_pos j)).ne'
  rw [funext fun j ↦ neighborhoodAvg_const (hV_nz j) (1 : ℝ)]
  have hst : ∀ i : Fin 9,
      stateRedistribute central2x2W (central2x2ErrW a) (fun _ ↦ (1 : ℝ)) i =
        if i = 1 ∨ i = 2 then 3 / 2 - 3 * a else 1 := fun i ↦ by
    rw [stateRedistribute_def]
    rcases (by revert i; decide : i = 1 ∨ i = 2 ∨ i = 5 ∨ central2x2W i = {i}) with
      rfl | rfl | rfl | hi
    · rw [show central2x2W 1 = {0, 1, 4} from by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [central2x2ErrW]; ring
    · rw [show central2x2W 2 = {0, 2, 6} from by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [central2x2ErrW]; ring
    · rw [show central2x2W 5 = {0, 5} from by decide, Finset.sum_pair (by decide)]
      simp [central2x2ErrW]
    · have hne : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 5 := by revert i hi; decide
      rw [hi, Finset.sum_singleton]; simp [central2x2ErrW, hne.1, hne.2.1, hne.2.2]
  simp_rw [hst]; rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]; simp; ring

private lemma erratum3_2x2_sum_diff_eq {a l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (heq : a = 1 / 2) :
    ∑ i : Fin 9, centralAlpha45 l i *
        stateRedistribute central2x2W (central2x2ErrW a)
          (neighborhoodAvg central2x2M (central2x2ErrW a) (centralAlpha45 l) (fun _ ↦ 1)) i -
        ∑ m : Fin 9, centralAlpha45 l m * (1 : ℝ) =
      -(centralAlpha45 l 1 + centralAlpha45 l 2) := by
  subst heq
  have hα_pos : ∀ m : Fin 9, 0 < centralAlpha45 l m := fun m ↦ by
    simp only [centralAlpha45_apply]; split_ifs <;> nlinarith
  have hV_nonneg : ∀ j m : Fin 9, m ∈ central2x2M j → 0 ≤ central2x2ErrW (1 / 2) m j := by
    intro j m _; fin_cases m <;> simp [central2x2ErrW] <;> split_ifs <;> norm_num
  have hnavg_other : ∀ j : Fin 9, j ≠ 1 → j ≠ 2 → neighborhoodAvg central2x2M
      (central2x2ErrW (1 / 2)) (centralAlpha45 l) (fun _ ↦ (1 : ℝ)) j = 1 := fun j _ _ ↦
    neighborhoodAvg_const (weightedNeighborhoodVol_pos (hV_nonneg j) (fun m _ ↦ (hα_pos m).le)
      (m₀ := j) (by revert j; decide) (by fin_cases j <;> simp_all [central2x2ErrW])
      (hα_pos j)).ne' (1 : ℝ)
  have hst_other : ∀ i : Fin 9,
      stateRedistribute central2x2W (central2x2ErrW (1 / 2)) (neighborhoodAvg central2x2M
        (central2x2ErrW (1 / 2)) (centralAlpha45 l) (fun _ ↦ (1 : ℝ))) i =
      if i = 1 ∨ i = 2 then 0 else 1 := fun i ↦ by
    rw [stateRedistribute_def]
    rcases (by revert i; decide : i = 1 ∨ i = 2 ∨ i = 5 ∨ central2x2W i = {i}) with
      rfl | rfl | rfl | hi
    · simp [central2x2ErrW]
    · simp [central2x2ErrW]
    · rw [show central2x2W 5 = {0, 5} from by decide, Finset.sum_pair (by decide),
        hnavg_other 0 (by decide) (by decide), hnavg_other 5 (by decide) (by decide)]
      simp [central2x2ErrW]
    · have hne : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 5 := by revert i hi; decide
      rw [hi, Finset.sum_singleton]
      simp only [central2x2ErrW, hne.1, hne.2.1, hne.2.2, ↓reduceIte, smul_eq_mul, one_mul]
      exact hnavg_other i hne.1 hne.2.1
  simp_rw [hst_other]; rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]; simp

/-- **Erratum 3 (`main.tex:480`)**: the misprinted diagonal weights `w_{1,1} = w_{2,2} = 1/2 - α₀`
(with `w_{1,0} = w_{1,4} = w_{2,0} = w_{2,6} = 1/2 - α₀`) have row sum `3/2 - 3 α₀`, which fails
unit row sum, constant reproduction, and discrete conservation for every `α₀ ≠ 1/6` (witnessed
concretely at `l = 1/2`, `α₀ = 1/8`). -/
theorem erratum3_2x2_weights_counterexample {α0 : ℝ} (hα : α0 ≠ 1 / 6) :
    let wErr : Fin 9 → Fin 9 → ℝ := fun i j ↦
      if i = 1 then (if j ∈ central2x2W 1 then 1 / 2 - α0 else 0)
      else if i = 2 then (if j ∈ central2x2W 2 then 1 / 2 - α0 else 0)
      else if i = 5 then (if j = 0 then 1 - 2 * α0 else if j = 5 then 2 * α0 else 0)
      else if j = i then 1 else 0
    ∑ j ∈ central2x2W 1, wErr 1 j = 3 / 2 - 3 * α0 ∧ ∑ j ∈ central2x2W 1, wErr 1 j ≠ 1 ∧
      stateRedistribute central2x2W wErr (fun _ ↦ (1 : ℝ)) 1 ≠ 1 ∧
      (∀ l : ℝ, 0 < l → l ≤ 1 → α0 = l ^ 2 / 2 →
        ∑ i : Fin 9, centralAlpha45 l i *
          stateRedistribute central2x2W wErr
            (neighborhoodAvg central2x2M wErr (centralAlpha45 l) (fun _ ↦ 1)) i ≠
        ∑ m : Fin 9, centralAlpha45 l m * (1 : ℝ)) ∧
      (let l : ℝ := 1 / 2
       let α := centralAlpha45 l
       let wBad : Fin 9 → Fin 9 → ℝ := fun i j ↦
         if i = 1 then (if j ∈ central2x2W 1 then 1 / 2 - α 0 else 0)
         else if i = 2 then (if j ∈ central2x2W 2 then 1 / 2 - α 0 else 0)
         else if i = 5 then (if j = 0 then 1 - 2 * α 0 else if j = 5 then 2 * α 0 else 0)
         else if j = i then 1 else 0
       ∑ i : Fin 9, α i * stateRedistribute central2x2W wBad
           (neighborhoodAvg central2x2M wBad α (fun _ ↦ 1)) i -
         ∑ m : Fin 9, α m * (1 : ℝ) = 7 / 32) := by
  dsimp only
  have hrow1_eq : ∑ j ∈ central2x2W 1,
      (if j ∈ central2x2W 1 then 1 / 2 - α0 else 0) = 3 / 2 - 3 * α0 := by
    rw [show central2x2W 1 = {0, 1, 4} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp; ring
  have hrow1_ne : ∑ j ∈ central2x2W 1,
      (if j ∈ central2x2W 1 then 1 / 2 - α0 else 0) ≠ 1 := fun heq ↦ hα (by linarith)
  have hconst_ne : stateRedistribute central2x2W (central2x2ErrW α0) (fun _ ↦ (1 : ℝ)) 1 ≠ 1 := by
    rw [stateRedistribute_def]; simpa [central2x2ErrW, smul_eq_mul, mul_one] using hrow1_ne
  refine ⟨hrow1_eq, hrow1_ne, hconst_ne, fun l hl0 hl1 ha heq ↦ ?_, ?_⟩
  · have h12 : 0 < centralAlpha45 l 1 + centralAlpha45 l 2 := by
      simp only [centralAlpha45_apply]; norm_num; nlinarith
    change ∑ i : Fin 9, centralAlpha45 l i * stateRedistribute central2x2W (central2x2ErrW α0)
      (neighborhoodAvg central2x2M (central2x2ErrW α0) (centralAlpha45 l) (fun _ ↦ 1)) i =
      ∑ m : Fin 9, centralAlpha45 l m * (1 : ℝ) at heq
    rcases lt_or_eq_of_le (by rw [ha]; nlinarith : α0 ≤ 1 / 2) with hlt | hhalf
    · have hdiff := erratum3_2x2_sum_diff_lt hl0 ha hlt; exact hα (by nlinarith)
    · have hdiff := erratum3_2x2_sum_diff_eq hl0 hl1 hhalf; linarith
  · have hdiff := erratum3_2x2_sum_diff_lt (a := centralAlpha45 (1 / 2) 0) (l := 1 / 2)
      (by norm_num) rfl (by simp [centralAlpha45_apply]; norm_num)
    change ∑ i : Fin 9, centralAlpha45 (1 / 2) i *
      stateRedistribute central2x2W (central2x2ErrW (centralAlpha45 (1 / 2) 0))
        (neighborhoodAvg central2x2M (central2x2ErrW (centralAlpha45 (1 / 2) 0))
          (centralAlpha45 (1 / 2)) (fun _ ↦ 1)) i -
      ∑ m : Fin 9, centralAlpha45 (1 / 2) m * (1 : ℝ) = 7 / 32
    rw [hdiff]; simp [centralAlpha45_apply]; norm_num

/-- Central `Q 0` multiplier in `(SM2.2)` for 2×2 central merging. -/
def central2x2ZeroCoeff (α0 α1 α2 α5 lam02 lam10 lam15 lam26 lam27 lam52 lam58
    w10 w20 w50 : ℝ) : ℝ :=
  (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
    w50 ^ 2 * (α5 - (lam52 + lam58)) + w20 * lam02 + w10 * lam10 +
    w10 * w50 * lam15 + w50 * w20 * lam52

/-- Definitional unfolding of `central2x2ZeroCoeff`. -/
theorem central2x2ZeroCoeff_def (α0 α1 α2 α5 lam02 lam10 lam15 lam26 lam27 lam52 lam58
    w10 w20 w50 : ℝ) :
    central2x2ZeroCoeff α0 α1 α2 α5 lam02 lam10 lam15 lam26 lam27 lam52 lam58 w10 w20 w50 =
      (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
        w50 ^ 2 * (α5 - (lam52 + lam58)) + w20 * lam02 + w10 * lam10 +
        w10 * w50 * lam15 + w50 * w20 * lam52 := rfl

@[simp, grind =]
theorem central2x2ZeroCoeff_apply (α0 α1 α2 α5 lam02 lam10 lam15 lam26 lam27 lam52 lam58
    w10 w20 w50 : ℝ) :
    central2x2ZeroCoeff α0 α1 α2 α5 lam02 lam10 lam15 lam26 lam27 lam52 lam58 w10 w20 w50 =
      (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
        w50 ^ 2 * (α5 - (lam52 + lam58)) + w20 * lam02 + w10 * lam10 +
        w10 * w50 * lam15 + w50 * w20 * lam52 := rfl

/-- Exact `(SM2.2)` update identity for neighborhood `0` in 2×2 central merging over an arbitrary
real module `[AddCommMonoid E] [Module ℝ E]`. -/
theorem central2x2_neighborhoodAvg_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 9 → Finset (Fin 9)} {w : Fin 9 → Fin 9 → ℝ} {α : Fin 9 → ℝ}
    {lam : Fin 9 → Fin 9 → ℝ} {Q U_hat : Fin 9 → E}
    (hV0 : weightedNeighborhoodVol central2x2M w α 0 ≠ 0)
    (hα : ∀ i ∈ central2x2M 0, α i ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (h06 : 0 ∉ W 6) (h07 : 0 ∉ W 7) (h08 : 0 ∉ W 8)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0)
    (hU_hat : ∀ i ∈ central2x2M 0, U_hat i = srdInflowStep central2x2Inflow lam α W w Q i) :
    weightedNeighborhoodVol central2x2M w α 0 • neighborhoodAvg central2x2M w α U_hat 0 =
      central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (lam 0 2) (lam 1 0) (lam 1 5)
        (lam 2 6) (lam 2 7) (lam 5 2) (lam 5 8) (w 1 0) (w 2 0) (w 5 0) • Q 0 +
      ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) • restNeighborhoodAvg W w Q 0 1 +
      (lam 0 2 * (1 - w 2 0) + (w 2 0 - w 2 0 ^ 2) * (α 2 - (lam 2 6 + lam 2 7)) +
        w 5 0 * lam 5 2 * (1 - w 2 0)) • restNeighborhoodAvg W w Q 0 2 +
      (w 1 0 * lam 1 5 * (1 - w 5 0) +
        (w 5 0 - w 5 0 ^ 2) * (α 5 - (lam 5 2 + lam 5 8))) • restNeighborhoodAvg W w Q 0 5 +
      (w 2 0 * lam 2 6) • stateRedistribute W w Q 6 +
      (w 2 0 * lam 2 7) • stateRedistribute W w Q 7 +
      (w 5 0 * lam 5 8) • stateRedistribute W w Q 8 := by
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV0 hα hw_nn hsum hsupp0
    (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have hw00 : w 0 0 = 1 := by simpa [hW0] using hsum 0
  have hM0_R (f : Fin 9 → ℝ) : ∑ i ∈ central2x2M 0, f i = f 0 + (f 1 + (f 2 + f 5)) := by
    rw [show central2x2M 0 = {0, 1, 2, 5} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hM0_E (f : Fin 9 → E) : ∑ i ∈ central2x2M 0, f i = f 0 + (f 1 + (f 2 + f 5)) := by
    rw [show central2x2M 0 = {0, 1, 2, 5} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [heq, hM0_R, hM0_E, hM0_E]
  simp only [↓reduceIte, Fin.reduceEq, Finset.sum_singleton, Fin.isValue,
    Finset.sum_pair (by decide : (0 : Fin 9) ≠ 5), Finset.sum_pair (by decide : (6 : Fin 9) ≠ 7),
    Finset.sum_pair (by decide : (2 : Fin 9) ≠ 8), hw00, hsupp0 6 h06, hsupp0 7 h07,
    hsupp0 8 h08, restNeighborhoodAvg_of_notMem h06 (hsupp0 6 h06) Q,
    restNeighborhoodAvg_of_notMem h07 (hsupp0 7 h07) Q,
    restNeighborhoodAvg_of_notMem h08 (hsupp0 8 h08) Q, central2x2ZeroCoeff_apply]
  module

/-- Exact `(SM2.3)` algebraic simplification and SM4 line 53 polynomial + SOS factorization at
`cfl = 1` for 2×2 central merging. -/
theorem central2x2_SM23_eq (l w10 w50 : ℝ) :
    let α := centralAlpha45 l
    let lam := centralLam45 l 1
    let c := central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (lam 0 2) (lam 1 0) (lam 1 5)
      (lam 2 6) (lam 2 7) (lam 5 2) (lam 5 8) w10 w10 w50
    let w := thresholdRedistWeight central2x2W α (1 / 2)
    let cTh := central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (lam 0 2) (lam 1 0) (lam 1 5)
      (lam 2 6) (lam 2 7) (lam 5 2) (lam 5 8) (w 1 0) (w 2 0) (w 5 0)
    c = (l - l ^ 2) * w10 ^ 2 + w10 * (l + w50) + (l ^ 2 - l) / 2 ∧
      cTh = 1 / 2 + l / 4 - 3 * l ^ 2 / 4 - l ^ 3 + l ^ 4 + l ^ 5 / 4 - l ^ 6 / 4 ∧
      4 * cTh = (1 - l) * (2 * (1 - l ^ 3) + l * (3 - 2 * l ^ 2) + l ^ 5) := by
  dsimp only; have hwt := central2x2W_eq_thresholdRedistWeight l
  refine ⟨by simp [central2x2ZeroCoeff_apply, centralAlpha45_apply, centralLam45_apply]; ring,
    by rw [hwt.2.1, hwt.2.2.2.2.1, hwt.2.2.2.2.2.2.2.1]
       simp [central2x2ZeroCoeff_apply, centralAlpha45_apply, centralLam45_apply]; ring,
    by rw [hwt.2.1, hwt.2.2.2.2.1, hwt.2.2.2.2.2.2.2.1]
       simp [central2x2ZeroCoeff_apply, centralAlpha45_apply, centralLam45_apply]; ring⟩

/-- Nonnegativity of `central2x2ZeroCoeff` for ALL `l ∈ [0, 1]` and ALL `cfl ∈ [0, 1]` under
threshold weights (`Property 4`). -/
theorem central2x2ZeroCoeff_nonneg {l cfl : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) :
    let α := centralAlpha45 l
    let lam := centralLam45 l cfl
    let w := thresholdRedistWeight central2x2W α (1 / 2)
    0 ≤ central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (lam 0 2) (lam 1 0) (lam 1 5)
      (lam 2 6) (lam 2 7) (lam 5 2) (lam 5 8) (w 1 0) (w 2 0) (w 5 0) := by
  dsimp only; set α := centralAlpha45 l; set w := thresholdRedistWeight central2x2W α (1 / 2)
  set f : ℝ → ℝ := fun c ↦
    central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (centralLam45 l c 0 2) (centralLam45 l c 1 0)
      (centralLam45 l c 1 5) (centralLam45 l c 2 6) (centralLam45 l c 2 7)
      (centralLam45 l c 5 2) (centralLam45 l c 5 8) (w 1 0) (w 2 0) (w 5 0)
  have haff : f cfl = (1 - cfl) * f 0 + cfl * f 1 := by
    simp [f, central2x2ZeroCoeff_apply, centralLam45_apply]; ring
  have hf0 : 0 ≤ f 0 := by
    simp only [f, central2x2ZeroCoeff_apply, centralLam45_apply, α, centralAlpha45_apply]; norm_num
    have h1l : (1 - l) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (w 1 0), sq_nonneg (w 2 0), sq_nonneg (w 5 0), sq_nonneg l]
  have hf1 : 0 ≤ f 1 := by
    have hl3 : l ^ 3 ≤ 1 := pow_le_one₀ hl0 hl1
    have hmul : 0 ≤ (1 - l) * (2 * (1 - l ^ 3) + l * (3 - 2 * l ^ 2) + l ^ 5) :=
      mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith)
        (mul_nonneg hl0 (by nlinarith))) (pow_nonneg hl0 5))
    have hf1_eq : 4 * f 1 = (1 - l) * (2 * (1 - l ^ 3) + l * (3 - 2 * l ^ 2) + l ^ 5) := by
      dsimp only [f, w, α] at *; rw [← (central2x2_SM23_eq l (w 1 0) (w 5 0)).2.2]
    linarith
  change 0 ≤ f cfl; rw [haff]
  exact add_nonneg (mul_nonneg (by linarith) hf0) (mul_nonneg hcfl0 hf1)

private lemma central2x2_threshold_props {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    let α := centralAlpha45 l
    let w := thresholdRedistWeight central2x2W α (1 / 2)
    (∀ m, 0 < α m) ∧
      (∀ m, ∀ k ∈ central2x2W m, 0 ≤ w m k) ∧
      (∀ m, ∑ k ∈ central2x2W m, w m k = 1) ∧
      (∀ m k, k ∉ central2x2W m → w m k = 0) ∧
      (∀ j, 0 < weightedNeighborhoodVol central2x2M w α j) := by
  dsimp only; set α := centralAlpha45 l; set w := thresholdRedistWeight central2x2W α (1 / 2)
  have hα_pos : ∀ m : Fin 9, 0 < α m := fun m ↦ by
    simp only [α, centralAlpha45_apply]; split_ifs <;> nlinarith
  have hbnd : ∀ m r : Fin 9, r ∈ (central2x2W m).erase m → 0 ≤ α r ∧ α r ≤ 1 / 2 := fun m r _ ↦ by
    rcases (by revert m r; decide : r = 0 ∨ r = 4 ∨ r = 6) with rfl | rfl | rfl <;>
      exact ⟨(hα_pos _).le, by simp [α, centralAlpha45_apply]; nlinarith⟩
  have hw_nn : ∀ m, ∀ k ∈ central2x2W m, 0 ≤ w m k := fun m k _ ↦
    thresholdRedistWeight_nonneg (central2x2_self_mem_W m) (by norm_num) (hbnd m) k
  have hwt := central2x2W_eq_thresholdRedistWeight l
  have hw_diag_pos : ∀ j : Fin 9, 0 < w j j := fun j ↦ by
    rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5 ∨ central2x2W j = {j}) with
      rfl | rfl | rfl | rfl | hj <;> dsimp only [w]
    · change 0 < thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2) 0 0
      rw [hwt.1]; norm_num
    · change 0 < thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2) 1 1
      rw [hwt.2.2.2.1]; exact mul_pos (by norm_num) (hα_pos 0)
    · change 0 < thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2) 2 2
      rw [hwt.2.2.2.2.2.2.1]; exact mul_pos (by norm_num) (hα_pos 0)
    · change 0 < thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2) 5 5
      rw [hwt.2.2.2.2.2.2.2.2.1]; exact mul_pos (by norm_num) (hα_pos 0)
    · rw [thresholdRedistWeight_singleton α (1 / 2) hj]; norm_num
  exact ⟨hα_pos, hw_nn,
    fun m ↦ sum_thresholdRedistWeight_eq_one α (1 / 2) (central2x2_self_mem_W m),
    fun _ _ hk ↦ thresholdRedistWeight_of_notMem hk, fun j ↦ weightedNeighborhoodVol_pos
      (fun m hm ↦ hw_nn m j ((central2x2W_mem_iff_central2x2M_mem m j).mpr hm))
      (fun m _ ↦ (hα_pos m).le)
      ((central2x2W_mem_iff_central2x2M_mem j j).mp (central2x2_self_mem_W j))
      (hw_diag_pos j) (hα_pos j)⟩

/-- Monotonicity of `neighborhoodAvg` on a singleton neighborhood `M j = {j}` whose inflows
do not redistribute back into `j`. -/
theorem srd_singleton_mem_Icc {ι : Type*} {W M inflow : ι → Finset ι}
    {w : ι → ι → ℝ} {α : ι → ℝ} {lam : ι → ι → ℝ} {Q U_hat : ι → ℝ} {j : ι} {lo hi : ℝ}
    (hMj : M j = {j}) (hV : 0 < weightedNeighborhoodVol M w α j) (hα : α j ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hwjj : 0 ≤ w j j) (hwjj_le : w j j ≤ 1) (hsupp : ∀ m, j ∉ W m → w m j = 0)
    (hnot_in : ∀ k ∈ inflow j, j ∉ W k) (hlam_nn : ∀ k ∈ inflow j, 0 ≤ lam j k)
    (hcfl : ∑ k ∈ inflow j, lam j k ≤ α j)
    (hU_hat : ∀ i ∈ M j, U_hat i = srdInflowStep inflow lam α W w Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w α U_hat j ∈ Set.Icc lo hi := by
  classical
  refine srd_general_update_mem_Icc hV (fun i hi ↦ ?_) hw_nn hsum hsupp hU_hat ?_ ?_ ?_ hQ
  · rw [hMj, Finset.mem_singleton] at hi; rw [hi]; exact hα
  · have hzero : ∑ k ∈ inflow j, w k j * lam j k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hsupp k (hnot_in k hk), zero_mul]
    rw [hMj, Finset.sum_singleton, hzero, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcfl)
  · intro i hi; rw [hMj, Finset.mem_singleton] at hi; subst hi
    exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hcfl)
  · intro i hi k hk; rw [hMj, Finset.mem_singleton] at hi; subst hi
    rw [hsupp k (hnot_in k hk), sub_zero, mul_one]; exact mul_nonneg hwjj (hlam_nn k hk)

/-- Full `Set.Icc lo hi` monotonicity (`Property 4`) for ALL four neighborhoods `Q 0, Q 1, Q 2, Q 5`
and `stateRedistribute central2x2W w Q_next` on cells `{0, 1, 2, 5}`. -/
theorem central2x2_threshold_mem_Icc {l cfl lo hi : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) {Q U_hat : Fin 9 → ℝ}
    (hU_hat : ∀ i ∈ central2x2M 0, U_hat i = srdInflowStep central2x2Inflow
      (centralLam45 l cfl) (centralAlpha45 l) central2x2W
      (thresholdRedistWeight central2x2W (centralAlpha45 l) (1 / 2)) Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    let α := centralAlpha45 l
    let w := thresholdRedistWeight central2x2W α (1 / 2)
    let Q_next := neighborhoodAvg central2x2M w α U_hat
    Q_next 0 ∈ Set.Icc lo hi ∧ Q_next 1 ∈ Set.Icc lo hi ∧
      Q_next 2 ∈ Set.Icc lo hi ∧ Q_next 5 ∈ Set.Icc lo hi ∧
      stateRedistribute central2x2W w Q_next 0 ∈ Set.Icc lo hi ∧
      stateRedistribute central2x2W w Q_next 5 ∈ Set.Icc lo hi ∧
      (Q_next 4 ∈ Set.Icc lo hi → stateRedistribute central2x2W w Q_next 1 ∈ Set.Icc lo hi) ∧
      (Q_next 6 ∈ Set.Icc lo hi → stateRedistribute central2x2W w Q_next 2 ∈ Set.Icc lo hi) := by
  dsimp only; set α := centralAlpha45 l; set lam := centralLam45 l cfl
  set w := thresholdRedistWeight central2x2W α (1 / 2)
  set Q_next := neighborhoodAvg central2x2M w α U_hat
  have hp := central2x2_threshold_props hl0 hl1
  have hw00 : w 0 0 = 1 := (central2x2W_eq_thresholdRedistWeight l).1
  have hsub : ∀ i ∈ ({1, 2, 5} : Finset (Fin 9)), ∑ k ∈ central2x2Inflow i, lam i k ≤ α i := by
    intro i hi
    rcases (by revert i hi; decide : i = 1 ∨ i = 2 ∨ i = 5) with rfl | rfl | rfl
    · rw [show central2x2Inflow 1 = {0, 5} from by decide, Finset.sum_pair (by decide)]
      simp only [lam, centralLam45_apply, α, centralAlpha45_apply]; norm_num; nlinarith
    · rw [show central2x2Inflow 2 = {6, 7} from by decide, Finset.sum_pair (by decide)]
      simp only [lam, centralLam45_apply, α, centralAlpha45_apply]; norm_num; nlinarith
    · rw [show central2x2Inflow 5 = {2, 8} from by decide, Finset.sum_pair (by decide)]
      simp only [lam, centralLam45_apply, α, centralAlpha45_apply]; norm_num; linarith
  have hw_le : ∀ m k, w m k ≤ 1 := fun m k ↦
    thresholdRedistWeight_le_one (central2x2_self_mem_W m) (by norm_num) (fun r _ ↦ by
      rcases (by revert m r; decide : r = 0 ∨ r = 4 ∨ r = 6) with rfl | rfl | rfl <;>
        exact ⟨(hp.1 _).le, by simp [α, centralAlpha45_apply]; nlinarith⟩) k
  have hlam_nn : ∀ i k, 0 ≤ lam i k := fun i k ↦ by
    simp only [lam, centralLam45_apply]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by linarith) hl0.le | linarith
  have hQ0 : Q_next 0 ∈ Set.Icc lo hi := by
    refine srd_general_update_mem_Icc (hp.2.2.2.2 0) (fun i _ ↦ (hp.1 i).ne') hp.2.1 hp.2.2.1
      (fun m hm ↦ hp.2.2.2.1 m 0 hm) hU_hat ?_ ?_ ?_ hQ
    · rw [show central2x2M 0 = {0, 1, 2, 5} from by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [show central2x2Inflow 0 = {2} from by decide,
        show central2x2Inflow 1 = {0, 5} from by decide,
        show central2x2Inflow 2 = {6, 7} from by decide,
        show central2x2Inflow 5 = {2, 8} from by decide, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 9) ≠ 5),
        Finset.sum_pair (by decide : (6 : Fin 9) ≠ 7),
        Finset.sum_pair (by decide : (2 : Fin 9) ≠ 8)]
      have hw60 : w 6 0 = 0 := hp.2.2.2.1 6 0 (by decide)
      have hw70 : w 7 0 = 0 := hp.2.2.2.1 7 0 (by decide)
      have hw80 : w 8 0 = 0 := hp.2.2.2.1 8 0 (by decide)
      rw [hw00, hw60, hw70, hw80]
      have hc := central2x2ZeroCoeff_nonneg hl0.le hl1 hcfl0 hcfl1; dsimp only at hc
      rw [show (1 ^ 2 * (α 0 - lam 0 2) + 1 * (w 2 0 * lam 0 2)) +
          ((w 1 0 ^ 2 * (α 1 - (lam 1 0 + lam 1 5)) + w 1 0 * (1 * lam 1 0 + w 5 0 * lam 1 5)) +
            ((w 2 0 ^ 2 * (α 2 - (lam 2 6 + lam 2 7)) + w 2 0 * (0 * lam 2 6 + 0 * lam 2 7)) +
              (w 5 0 ^ 2 * (α 5 - (lam 5 2 + lam 5 8)) +
                w 5 0 * (w 2 0 * lam 5 2 + 0 * lam 5 8)))) =
          central2x2ZeroCoeff (α 0) (α 1) (α 2) (α 5) (lam 0 2) (lam 1 0) (lam 1 5)
            (lam 2 6) (lam 2 7) (lam 5 2) (lam 5 8) (w 1 0) (w 2 0) (w 5 0) from by
        rw [central2x2ZeroCoeff_apply]; ring]
      exact hc
    · intro i hi
      rcases (by revert i hi; decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5) with rfl | rfl | rfl | rfl
      · rw [hw00]; norm_num
      · exact mul_nonneg (by have := hp.2.1 1 0 (by decide); have := hw_le 1 0; nlinarith)
          (sub_nonneg.mpr (hsub 1 (by decide)))
      · exact mul_nonneg (by have := hp.2.1 2 0 (by decide); have := hw_le 2 0; nlinarith)
          (sub_nonneg.mpr (hsub 2 (by decide)))
      · exact mul_nonneg (by have := hp.2.1 5 0 (by decide); have := hw_le 5 0; nlinarith)
          (sub_nonneg.mpr (hsub 5 (by decide)))
    · intro i hi k _
      exact mul_nonneg (hp.2.1 i 0 ((central2x2W_mem_iff_central2x2M_mem i 0).mpr hi))
        (mul_nonneg (hlam_nn i k) (sub_nonneg.mpr (hw_le k 0)))
  have hsing : ∀ {j : Fin 9}, central2x2M j = {j} → j ∈ central2x2M 0 →
      (∀ k ∈ central2x2Inflow j, j ∉ central2x2W k) → Q_next j ∈ Set.Icc lo hi :=
    fun {j} hMj hj0 hni ↦ srd_singleton_mem_Icc hMj (hp.2.2.2.2 j) (hp.1 j).ne' hp.2.1 hp.2.2.1
      (hp.2.1 j j (central2x2_self_mem_W j)) (hw_le j j) (fun m hm ↦ hp.2.2.2.1 m j hm) hni
      (fun k _ ↦ hlam_nn j k) (hsub j (by revert j hj0; decide))
      (fun i hi ↦ hU_hat i (by rw [hMj, Finset.mem_singleton] at hi; rwa [hi])) hQ
  have hQ1 : Q_next 1 ∈ Set.Icc lo hi := hsing (by decide) (by decide) fun k hk ↦ by
    rcases (by revert k hk; decide : k = 0 ∨ k = 5) with rfl | rfl <;> decide
  have hQ2 : Q_next 2 ∈ Set.Icc lo hi := hsing (by decide) (by decide) fun k hk ↦ by
    rcases (by revert k hk; decide : k = 6 ∨ k = 7) with rfl | rfl <;> decide
  have hQ5 : Q_next 5 ∈ Set.Icc lo hi := hsing (by decide) (by decide) fun k hk ↦ by
    rcases (by revert k hk; decide : k = 2 ∨ k = 8) with rfl | rfl <;> decide
  have hst : ∀ i : Fin 9, (∀ j ∈ central2x2W i, Q_next j ∈ Set.Icc lo hi) →
      stateRedistribute central2x2W w Q_next i ∈ Set.Icc lo hi := fun i hi ↦
    stateRedistribute_mem_Icc (hp.2.1 i) (hp.2.2.1 i) hi
  refine ⟨hQ0, hQ1, hQ2, hQ5,
    hst 0 (fun j hj ↦ by
      rw [show central2x2W 0 = {0} from by decide, Finset.mem_singleton] at hj; rwa [hj]),
    hst 5 (fun j hj ↦ by
      rcases (by revert j hj; decide : j = 0 ∨ j = 5) with rfl | rfl <;> assumption),
    fun hQ4 ↦ hst 1 (fun j hj ↦ by
      rcases (by revert j hj; decide : j = 0 ∨ j = 1 ∨ j = 4) with rfl | rfl | rfl <;> assumption),
    fun hQ6 ↦ hst 2 (fun j hj ↦ by
      rcases (by revert j hj; decide : j = 0 ∨ j = 2 ∨ j = 6) with rfl | rfl | rfl <;> assumption)⟩

/-- Exact discrete conservation on `Fin 9` for 2×2 central merging with threshold weights. -/
theorem central2x2_threshold_conservation {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (U : Fin 9 → E) :
    let α := centralAlpha45 l
    let w := thresholdRedistWeight central2x2W α (1 / 2)
    ∑ i : Fin 9, α i • stateRedistribute central2x2W w (neighborhoodAvg central2x2M w α U) i =
      ∑ m : Fin 9, α m • U m := by
  have hp := central2x2_threshold_props hl0 hl1
  exact sum_smul_stateRedistribute_neighborhoodAvg central2x2W_mem_iff_central2x2M_mem
    hp.2.2.1 (fun j ↦ (hp.2.2.2.2 j).ne') U

end Central2x2

/-! ### 2. Property 5: 3×3 Central Merging on `Fin 11` (`SM2.2`) -/

section Central3x3

/-- Merging neighborhoods `M_j` on `Fin 11` for 3×3 central merging (`9` represents `C_9^{TR}` at
`[0,1]×[1,2]` in `W_4`; `10` represents `C_9^{BL}` at `[-4,-3]×[-2,-1]` in `inflow_6`). -/
def central3x3M (j : Fin 11) : Finset (Fin 11) :=
  if j = 0 then {0, 1, 2, 4, 5, 6} else if j = 9 then {4, 9} else {j}

/-- Definitional unfolding of `central3x3M`. -/
theorem central3x3M_def (j : Fin 11) : central3x3M j =
    if j = 0 then {0, 1, 2, 4, 5, 6} else if j = 9 then {4, 9} else {j} := rfl

@[simp, grind =] theorem central3x3M_apply (j : Fin 11) : central3x3M j =
    if j = 0 then {0, 1, 2, 4, 5, 6} else if j = 9 then {4, 9} else {j} := rfl

/-- Update sets `W_i` on `Fin 11` for 3×3 central merging (`W_4 = {0, 4, 9}`). -/
def central3x3W (i : Fin 11) : Finset (Fin 11) :=
  if i = 1 then {0, 1} else if i = 2 then {0, 2} else if i = 4 then {0, 4, 9}
  else if i = 5 then {0, 5} else if i = 6 then {0, 6} else {i}

/-- Definitional unfolding of `central3x3W`. -/
theorem central3x3W_def (i : Fin 11) : central3x3W i =
    if i = 1 then {0, 1} else if i = 2 then {0, 2} else if i = 4 then {0, 4, 9}
    else if i = 5 then {0, 5} else if i = 6 then {0, 6} else {i} := rfl

@[simp, grind =] theorem central3x3W_apply (i : Fin 11) : central3x3W i =
    if i = 1 then {0, 1} else if i = 2 then {0, 2} else if i = 4 then {0, 4, 9}
    else if i = 5 then {0, 5} else if i = 6 then {0, 6} else {i} := rfl

/-- Exact reciprocity `j ∈ central3x3W i ↔ i ∈ central3x3M j` on `Fin 11`. -/
theorem central3x3W_mem_iff_central3x3M_mem (i j : Fin 11) :
    j ∈ central3x3W i ↔ i ∈ central3x3M j := by
  revert i j; decide

/-- Reflexivity `i ∈ central3x3W i` on `Fin 11`. -/
theorem central3x3_self_mem_W (i : Fin 11) : i ∈ central3x3W i := by
  revert i; decide

/-- Inflow neighbor sets on `Fin 11` for 3×3 central merging with velocity `[1, 1]`. -/
def central3x3Inflow (i : Fin 11) : Finset (Fin 11) :=
  if i = 0 then {2} else if i = 1 then {0, 5} else if i = 2 then {6, 7}
  else if i = 4 then {1} else if i = 5 then {2, 8} else if i = 6 then {10} else ∅

/-- Definitional unfolding of `central3x3Inflow`. -/
theorem central3x3Inflow_def (i : Fin 11) : central3x3Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5} else if i = 2 then {6, 7}
    else if i = 4 then {1} else if i = 5 then {2, 8} else if i = 6 then {10} else ∅ := rfl

@[simp, grind =] theorem central3x3Inflow_apply (i : Fin 11) : central3x3Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5} else if i = 2 then {6, 7}
    else if i = 4 then {1} else if i = 5 then {2, 8} else if i = 6 then {10} else ∅ := rfl

/-- Volume fractions `α_i` on `Fin 11` for the 45° ramp (`SM2.2`). -/
noncomputable def central3x3Alpha (l : ℝ) (i : Fin 11) : ℝ :=
  if i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9 then l ^ 2 / 2
  else if i = 1 ∨ i = 2 ∨ i = 10 then 1 - (1 - l) ^ 2 / 2 else 1

/-- Definitional unfolding of `central3x3Alpha`. -/
theorem central3x3Alpha_def (l : ℝ) (i : Fin 11) : central3x3Alpha l i =
    if i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9 then l ^ 2 / 2
    else if i = 1 ∨ i = 2 ∨ i = 10 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

@[simp, grind =] theorem central3x3Alpha_apply (l : ℝ) (i : Fin 11) : central3x3Alpha l i =
    if i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9 then l ^ 2 / 2
    else if i = 1 ∨ i = 2 ∨ i = 10 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

/-- Inflow CFL numbers `λ_{i, k}` on `Fin 11` with `dt / h = cfl / 2` for velocity `[1, 1]`. -/
noncomputable def central3x3Lam (l cfl : ℝ) (i k : Fin 11) : ℝ :=
  if i = 0 then (if k = 2 then cfl / 2 * l else 0)
  else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
  else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
  else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
  else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0)
  else if i = 6 then (if k = 10 then cfl / 2 * l else 0) else 0

/-- Definitional unfolding of `central3x3Lam`. -/
theorem central3x3Lam_def (l cfl : ℝ) (i k : Fin 11) :
    central3x3Lam l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
      else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0)
      else if i = 6 then (if k = 10 then cfl / 2 * l else 0) else 0 := rfl

@[simp, grind =] theorem central3x3Lam_apply (l cfl : ℝ) (i k : Fin 11) :
    central3x3Lam l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 2 then (if k = 6 then cfl / 2 * l else if k = 7 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0)
      else if i = 5 then (if k = 2 ∨ k = 8 then cfl / 2 else 0)
      else if i = 6 then (if k = 10 then cfl / 2 * l else 0) else 0 := rfl

/-- Central `Q 0` multiplier in `(SM2.4)` for 3×3 central merging. -/
def central3x3ZeroCoeff (α0 α1 α2 α4 α5 α6 lam02 lam10 lam15 lam26 lam27 lam41
    lam52 lam58 lam610 w10 w20 w40 w50 w60 : ℝ) : ℝ :=
  (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
    w40 ^ 2 * (α4 - lam41) + w50 ^ 2 * (α5 - (lam52 + lam58)) +
    w60 ^ 2 * (α6 - lam610) + lam10 * w10 + lam15 * w50 * w10 + lam41 * w40 * w10 +
    lam02 * w20 + lam26 * w20 * w60 + lam52 * w20 * w50

/-- Definitional unfolding of `central3x3ZeroCoeff`. -/
theorem central3x3ZeroCoeff_def (α0 α1 α2 α4 α5 α6 lam02 lam10 lam15 lam26 lam27 lam41
    lam52 lam58 lam610 w10 w20 w40 w50 w60 : ℝ) :
    central3x3ZeroCoeff α0 α1 α2 α4 α5 α6 lam02 lam10 lam15 lam26 lam27 lam41 lam52 lam58
        lam610 w10 w20 w40 w50 w60 =
      (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
        w40 ^ 2 * (α4 - lam41) + w50 ^ 2 * (α5 - (lam52 + lam58)) +
        w60 ^ 2 * (α6 - lam610) + lam10 * w10 + lam15 * w50 * w10 + lam41 * w40 * w10 +
        lam02 * w20 + lam26 * w20 * w60 + lam52 * w20 * w50 := rfl

@[simp, grind =]
theorem central3x3ZeroCoeff_apply (α0 α1 α2 α4 α5 α6 lam02 lam10 lam15 lam26 lam27 lam41
    lam52 lam58 lam610 w10 w20 w40 w50 w60 : ℝ) :
    central3x3ZeroCoeff α0 α1 α2 α4 α5 α6 lam02 lam10 lam15 lam26 lam27 lam41 lam52 lam58
        lam610 w10 w20 w40 w50 w60 =
      (α0 - lam02) + w10 ^ 2 * (α1 - (lam10 + lam15)) + w20 ^ 2 * (α2 - (lam26 + lam27)) +
        w40 ^ 2 * (α4 - lam41) + w50 ^ 2 * (α5 - (lam52 + lam58)) +
        w60 ^ 2 * (α6 - lam610) + lam10 * w10 + lam15 * w50 * w10 + lam41 * w40 * w10 +
        lam02 * w20 + lam26 * w20 * w60 + lam52 * w20 * w50 := rfl

/-- Exact `(SM2.4)` update identity for neighborhood `0` in 3×3 central merging over an arbitrary
real module `[AddCommMonoid E] [Module ℝ E]`. -/
theorem central3x3_neighborhoodAvg_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 11 → Finset (Fin 11)} {w : Fin 11 → Fin 11 → ℝ} {α : Fin 11 → ℝ}
    {lam : Fin 11 → Fin 11 → ℝ} {Q U_hat : Fin 11 → E}
    (hV0 : weightedNeighborhoodVol central3x3M w α 0 ≠ 0)
    (hα : ∀ i ∈ central3x3M 0, α i ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (h07 : 0 ∉ W 7) (h08 : 0 ∉ W 8) (h010 : 0 ∉ W 10)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0)
    (hU_hat : ∀ i ∈ central3x3M 0, U_hat i = srdInflowStep central3x3Inflow lam α W w Q i) :
    weightedNeighborhoodVol central3x3M w α 0 • neighborhoodAvg central3x3M w α U_hat 0 =
      central3x3ZeroCoeff (α 0) (α 1) (α 2) (α 4) (α 5) (α 6) (lam 0 2) (lam 1 0) (lam 1 5)
        (lam 2 6) (lam 2 7) (lam 4 1) (lam 5 2) (lam 5 8) (lam 6 10)
        (w 1 0) (w 2 0) (w 4 0) (w 5 0) (w 6 0) • Q 0 +
      ((w 4 0 - w 4 0 ^ 2) * (α 4 - lam 4 1)) • restNeighborhoodAvg W w Q 0 4 +
      ((w 5 0 - w 5 0 ^ 2) * (α 5 - (lam 5 2 + lam 5 8)) +
        lam 1 5 * w 1 0 * (1 - w 5 0)) • restNeighborhoodAvg W w Q 0 5 +
      ((w 6 0 - w 6 0 ^ 2) * (α 6 - lam 6 10) +
        lam 2 6 * w 2 0 * (1 - w 6 0)) • restNeighborhoodAvg W w Q 0 6 +
      ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5)) +
        lam 4 1 * w 4 0 * (1 - w 1 0)) • restNeighborhoodAvg W w Q 0 1 +
      ((w 2 0 - w 2 0 ^ 2) * (α 2 - (lam 2 6 + lam 2 7)) +
        lam 5 2 * w 5 0 * (1 - w 2 0) - lam 0 2 * w 2 0 + lam 0 2) • restNeighborhoodAvg W w Q 0 2 +
      (lam 2 7 * w 2 0) • stateRedistribute W w Q 7 +
      (lam 5 8 * w 5 0) • stateRedistribute W w Q 8 +
      (lam 6 10 * w 6 0) • stateRedistribute W w Q 10 := by
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV0 hα hw_nn hsum hsupp0
    (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have hw00 : w 0 0 = 1 := by simpa [hW0] using hsum 0
  have hM0_R (f : Fin 11 → ℝ) :
      ∑ i ∈ central3x3M 0, f i = f 0 + (f 1 + (f 2 + (f 4 + (f 5 + f 6)))) := by
    rw [show central3x3M 0 = {0, 1, 2, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hM0_E (f : Fin 11 → E) :
      ∑ i ∈ central3x3M 0, f i = f 0 + (f 1 + (f 2 + (f 4 + (f 5 + f 6)))) := by
    rw [show central3x3M 0 = {0, 1, 2, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [heq, hM0_R, hM0_E, hM0_E]
  simp only [↓reduceIte, Fin.reduceEq, Finset.sum_singleton, Fin.isValue,
    Finset.sum_pair (by decide : (0 : Fin 11) ≠ 5), Finset.sum_pair (by decide : (6 : Fin 11) ≠ 7),
    Finset.sum_pair (by decide : (2 : Fin 11) ≠ 8), hw00, hsupp0 7 h07, hsupp0 8 h08,
    hsupp0 10 h010, restNeighborhoodAvg_of_notMem h07 (hsupp0 7 h07) Q,
    restNeighborhoodAvg_of_notMem h08 (hsupp0 8 h08) Q,
    restNeighborhoodAvg_of_notMem h010 (hsupp0 10 h010) Q, central3x3ZeroCoeff_apply]
  module

/-- Exact SM5 `(A.2)` expansion of `restNeighborhoodAvg central3x3W w Q 0 4` over
`W_4 = {0, 4, 9}`. -/
theorem central3x3_restAvg_four_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : Fin 11 → Fin 11 → ℝ} {Q : Fin 11 → E}
    (hw_nn : ∀ l ∈ central3x3W 4, 0 ≤ w 4 l) (hsum : ∑ l ∈ central3x3W 4, w 4 l = 1) :
    (1 - w 4 0) • restNeighborhoodAvg central3x3W w Q 0 4 = w 4 4 • Q 4 + w 4 9 • Q 9 ∧
      (w 4 0 ≠ 1 → restNeighborhoodAvg central3x3W w Q 0 4 =
        (1 / (1 - w 4 0)) • (w 4 4 • Q 4 + w 4 9 • Q 9)) := by
  have h1 : (1 - w 4 0) • restNeighborhoodAvg central3x3W w Q 0 4 = w 4 4 • Q 4 + w 4 9 • Q 9 := by
    rw [smul_restNeighborhoodAvg hw_nn hsum (by decide : (0 : Fin 11) ∈ central3x3W 4) Q,
      restStateRedistribute_def, show (central3x3W 4).erase 0 = {4, 9} from by decide,
      Finset.sum_pair (by decide)]
  refine ⟨h1, fun hw40 ↦ ?_⟩
  rw [← h1, smul_smul, one_div_mul_cancel (sub_ne_zero.mpr (Ne.symm hw40)), one_smul]

/-- Exact multiplier of `Q_9^{TR}` in `central3x3`: for `Q_unit9 := fun m ↦ if m = 9 then 1 else 0`,
`weightedVol * neighborhoodAvg ... 0 = w 4 0 * w 4 9 * (α 4 - lam 4 1)`. -/
theorem central3x3_Q9_coeff_eq {w : Fin 11 → Fin 11 → ℝ} {α : Fin 11 → ℝ}
    {lam : Fin 11 → Fin 11 → ℝ}
    (hV0 : weightedNeighborhoodVol central3x3M w α 0 ≠ 0) (hα4 : α 4 ≠ 0) :
    let Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
    let U_hat := srdInflowStep central3x3Inflow lam α central3x3W w Q_unit9
    weightedNeighborhoodVol central3x3M w α 0 * neighborhoodAvg central3x3M w α U_hat 0 =
      w 4 0 * w 4 9 * (α 4 - lam 4 1) := by
  intro Q_unit9 U_hat
  have hst : ∀ m : Fin 11, m ≠ 4 → m ≠ 9 → stateRedistribute central3x3W w Q_unit9 m = 0 :=
    fun m _ _ ↦ by
      rw [stateRedistribute_def]
      exact Finset.sum_eq_zero fun r hr ↦ by simp [Q_unit9, (by revert m r; decide : r ≠ 9)]
  have hst4 : stateRedistribute central3x3W w Q_unit9 4 = w 4 9 := by
    rw [stateRedistribute_def, show central3x3W 4 = {0, 4, 9} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [Q_unit9]
  have hU_other : ∀ i : Fin 11, i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 11)) →
      U_hat i = 0 := fun i _ ↦ by
    simp only [U_hat, srdInflowStep_apply, smul_eq_mul]
    rw [hst i (by revert i; decide) (by revert i; decide), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk_ne : k ≠ 4 ∧ k ≠ 9 := by revert i k; decide
      rw [hst k hk_ne.1 hk_ne.2, mul_zero]
  have hU4 : U_hat 4 = (1 - lam 4 1 / α 4) * w 4 9 := by
    simp only [U_hat, srdInflowStep_apply, smul_eq_mul,
      show central3x3Inflow 4 = {1} from by decide, Finset.sum_singleton]
    rw [hst4, hst 1 (by decide) (by decide), mul_zero, add_zero]
  have havg := weightedNeighborhoodVol_smul_neighborhoodAvg (E := ℝ) hV0 U_hat
  simp only [smul_eq_mul] at havg
  rw [havg, show central3x3M 0 = {0, 1, 2, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), hU_other 0 (by decide), hU_other 1 (by decide),
    hU_other 2 (by decide), hU_other 5 (by decide), hU_other 6 (by decide), hU4]
  simp only [mul_zero, zero_add, add_zero]; field_simp [hα4]

/-- Nonsymmetric extension of Property 5: for ANY `0 < cfl ≤ 2` and ANY nonnegative unit-sum weights
on `W_4 = {0, 4, 9}` with `0 < w 4 0` and `0 < w 4 9` (regardless of symmetry), `w 4 0 < 1` and
`l = cfl / 2` still produces `neighborhoodAvg ... 0 < 0` on `Q_unit9`. -/
theorem central3x3_nonsymmetric_neg_of_pos {cfl : ℝ} (hcfl0 : 0 < cfl) (hcfl2 : cfl ≤ 2)
    {w : Fin 11 → Fin 11 → ℝ} (hw4_nn : ∀ r ∈ central3x3W 4, 0 ≤ w 4 r)
    (hw4_sum : ∑ r ∈ central3x3W 4, w 4 r = 1) (hw0_nn : ∀ m ∈ central3x3M 0, 0 ≤ w m 0)
    (hw40_pos : 0 < w 4 0) (hw49_pos : 0 < w 4 9) :
    let l := cfl / 2
    let α := central3x3Alpha l
    let lam := central3x3Lam l cfl
    let Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
    let U_hat := srdInflowStep central3x3Inflow lam α central3x3W w Q_unit9
    w 4 0 < 1 ∧ (∀ m, Q_unit9 m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg central3x3M w α U_hat 0 < 0 ∧
      neighborhoodAvg central3x3M w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  dsimp only; set l := cfl / 2; set α := central3x3Alpha l; set lam := central3x3Lam l cfl
  set Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
  set U_hat := srdInflowStep central3x3Inflow lam α central3x3W w Q_unit9
  have hsum4 : w 4 0 + w 4 4 + w 4 9 = 1 := by
    have h := hw4_sum; rw [show central3x3W 4 = {0, 4, 9} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h; linarith
  have hw40_lt : w 4 0 < 1 := by linarith [hw4_nn 4 (by decide)]
  have hl0 : 0 < l := by dsimp only [l]; linarith
  have hl1 : l ≤ 1 := by dsimp only [l]; linarith
  have hα4_pos : 0 < α 4 := by simp only [α, central3x3Alpha_apply]; norm_num; positivity
  have hdiff : α 4 - lam 4 1 = -(cfl ^ 2) / 8 := by
    simp only [α, central3x3Alpha_apply, lam, central3x3Lam_apply, l]; norm_num; ring
  have hV0_pos : 0 < weightedNeighborhoodVol central3x3M w α 0 :=
    weightedNeighborhoodVol_pos hw0_nn (fun m _ ↦ by
      simp only [α, central3x3Alpha_apply]; split_ifs <;> nlinarith) (by decide) hw40_pos hα4_pos
  have hcoeff := central3x3_Q9_coeff_eq (w := w) (α := α) (lam := lam) hV0_pos.ne' hα4_pos.ne'
  have hprod_neg : w 4 0 * w 4 9 * (α 4 - lam 4 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hw40_pos hw49_pos)
      (by rw [hdiff]; nlinarith [sq_pos_of_pos hcfl0])
  have hnavg_neg : neighborhoodAvg central3x3M w α U_hat 0 < 0 := by
    change weightedNeighborhoodVol central3x3M w α 0 *
      neighborhoodAvg central3x3M w α U_hat 0 = w 4 0 * w 4 9 * (α 4 - lam 4 1) at hcoeff
    nlinarith
  exact ⟨hw40_lt, fun m ↦ by split_ifs <;> norm_num,
    hnavg_neg, fun hm ↦ hnavg_neg.not_ge hm.1⟩

/-- **Property 5 (`main.tex:486–491`, `SM2.2`)**: for ANY `0 < cfl ≤ 1` and ANY symmetric
nonnegative unit-sum weights on `W_4 = {0, 4, 9}` with `w 4 0 ≠ 0`, `w 4 0 ≤ 1 / 2 < 1` and
`l = cfl / 2` makes `α 4 - lam 4 1 = -(cfl ^ 2) / 8 < 0`, driving `neighborhoodAvg ... 0 < 0` on
`Q_unit9` (`[0, 1]`-valued input exits `[0, 1]`). -/
theorem central3x3_no_symmetric_monotone_weights {cfl : ℝ} (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1)
    {w : Fin 11 → Fin 11 → ℝ} (hw_sym : w 4 0 = w 4 9)
    (hw4_nn : ∀ r ∈ central3x3W 4, 0 ≤ w 4 r) (hw4_sum : ∑ r ∈ central3x3W 4, w 4 r = 1)
    (hw0_nn : ∀ m ∈ central3x3M 0, 0 ≤ w m 0) (hw40_ne : w 4 0 ≠ 0) :
    let l := cfl / 2
    let α := central3x3Alpha l
    let lam := central3x3Lam l cfl
    let Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
    let U_hat := srdInflowStep central3x3Inflow lam α central3x3W w Q_unit9
    w 4 0 ≤ 1 / 2 ∧ w 4 0 < 1 ∧ l ∈ Set.Ioc 0 (1 / 2) ∧
      α 4 - lam 4 1 = -(cfl ^ 2) / 8 ∧ α 4 - lam 4 1 < 0 ∧
      (∀ m, Q_unit9 m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg central3x3M w α U_hat 0 < 0 ∧
      neighborhoodAvg central3x3M w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  have hw40_pos : 0 < w 4 0 := (hw0_nn 4 (by decide)).lt_of_ne' hw40_ne
  have hns := central3x3_nonsymmetric_neg_of_pos hcfl0 (by linarith) hw4_nn hw4_sum hw0_nn
    hw40_pos (by linarith)
  have hle : w 4 0 ≤ 1 / 2 := by
    rw [show central3x3W 4 = {0, 4, 9} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hw4_sum
    linarith [hw4_nn 4 (by decide)]
  have hdiff : central3x3Alpha (cfl / 2) 4 - central3x3Lam (cfl / 2) cfl 4 1 = -(cfl ^ 2) / 8 := by
    simp only [central3x3Alpha_apply, central3x3Lam_apply]; norm_num; ring
  exact ⟨hle, hns.1, ⟨by linarith, by linarith⟩,
    hdiff, by rw [hdiff]; nlinarith [sq_pos_of_pos hcfl0], hns.2.1, hns.2.2.1, hns.2.2.2⟩

/-- Concrete threshold-weight failure witness (`1 / 2` target threshold) for 3×3 central
merging: for any `0 < cfl ≤ 1` at `l = cfl / 2`, `neighborhoodAvg ... 0 < 0`; and at `l = 1/2`,
`cfl = 1`, `neighborhoodAvg ... 0 = -9 / 1192 < 0`. -/
theorem central3x3_threshold_neg_witness :
    (∀ cfl : ℝ, 0 < cfl → cfl ≤ 1 →
      let l := cfl / 2
      let α := central3x3Alpha l
      let w := thresholdRedistWeight central3x3W α (1 / 2)
      let Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
      let U_hat := srdInflowStep central3x3Inflow (central3x3Lam l cfl) α central3x3W w Q_unit9
      w 4 0 = w 4 9 ∧ w 4 0 = 1 / 2 - l ^ 2 / 2 ∧ w 4 4 = l ^ 2 ∧
        neighborhoodAvg central3x3M w α U_hat 0 < 0) ∧
    (let α := central3x3Alpha (1 / 2)
     let w := thresholdRedistWeight central3x3W α (1 / 2)
     let Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
     let U_hat := srdInflowStep central3x3Inflow (central3x3Lam (1 / 2) 1) α central3x3W w Q_unit9
     neighborhoodAvg central3x3M w α U_hat 0 = -9 / 1192 ∧
       neighborhoodAvg central3x3M w α U_hat 0 < 0) := by
  have hwt : ∀ l : ℝ,
      let w := thresholdRedistWeight central3x3W (central3x3Alpha l) (1 / 2)
      w 4 0 = 1 / 2 - l ^ 2 / 2 ∧ w 4 9 = 1 / 2 - l ^ 2 / 2 ∧ w 4 4 = l ^ 2 := fun l ↦ by
    dsimp only
    have h4 := thresholdRedistWeight_three (central3x3Alpha l) (1 / 2)
      (by decide : central3x3W 4 = {4, 0, 9}) (by decide) (by decide) (by decide)
    have ha0 : central3x3Alpha l 0 = l ^ 2 / 2 := by simp [central3x3Alpha_apply]
    have ha9 : central3x3Alpha l 9 = l ^ 2 / 2 := by simp [central3x3Alpha_apply]
    exact ⟨by linarith [h4.1, ha0], by linarith [h4.2.1, ha9], by linarith [h4.2.2, ha0, ha9]⟩
  refine ⟨fun cfl hcfl0 hcfl1 ↦ ?_, ?_⟩
  · dsimp only; set l := cfl / 2; set α := central3x3Alpha l
    set w := thresholdRedistWeight central3x3W α (1 / 2)
    have h4 := hwt l; have hl0 : 0 < l := by dsimp only [l]; linarith
    have hl_half : l ≤ 1 / 2 := by dsimp only [l]; linarith
    have hw4_nn : ∀ r ∈ central3x3W 4, 0 ≤ w 4 r := fun r hr ↦ by
      rcases (by revert r hr; decide : r = 0 ∨ r = 4 ∨ r = 9) with rfl | rfl | rfl
      · change 0 ≤ thresholdRedistWeight central3x3W (central3x3Alpha l) (1 / 2) 4 0
        rw [h4.1]; nlinarith
      · change 0 ≤ thresholdRedistWeight central3x3W (central3x3Alpha l) (1 / 2) 4 4
        rw [h4.2.2]; positivity
      · change 0 ≤ thresholdRedistWeight central3x3W (central3x3Alpha l) (1 / 2) 4 9
        rw [h4.2.1]; nlinarith
    have hw0_nn : ∀ m ∈ central3x3M 0, 0 ≤ w m 0 := fun m _ ↦
      thresholdRedistWeight_nonneg (central3x3_self_mem_W m) (by norm_num) (fun r _ ↦ by
        rcases (by revert m r; decide : r = 0 ∨ r = 9) with rfl | rfl
        · exact ⟨by simp only [α, central3x3Alpha_apply, ↓reduceIte, true_or]; positivity,
            by simp only [α, central3x3Alpha_apply, ↓reduceIte, true_or]; nlinarith⟩
        · exact ⟨by simp only [α, central3x3Alpha_apply, ↓reduceIte, or_true]; positivity,
            by simp only [α, central3x3Alpha_apply, ↓reduceIte, or_true]; nlinarith⟩) 0
    have hsym := central3x3_no_symmetric_monotone_weights hcfl0 hcfl1 (h4.1.trans h4.2.1.symm)
      hw4_nn (sum_thresholdRedistWeight_eq_one α (1 / 2) (central3x3_self_mem_W 4)) hw0_nn
      (fun h0 ↦ by
        change thresholdRedistWeight central3x3W (central3x3Alpha l) (1 / 2) 4 0 = 0 at h0
        rw [h4.1] at h0; nlinarith)
    exact ⟨h4.1.trans h4.2.1.symm, h4.1, h4.2.2, hsym.2.2.2.2.2.2.1⟩
  · dsimp only; set α := central3x3Alpha (1 / 2)
    set w := thresholdRedistWeight central3x3W α (1 / 2)
    set Q_unit9 : Fin 11 → ℝ := fun m ↦ if m = 9 then 1 else 0
    set U_hat := srdInflowStep central3x3Inflow (central3x3Lam (1 / 2) 1) α central3x3W w Q_unit9
    have h4 := hwt (1 / 2)
    have h40 : w 4 0 = 3 / 8 := by dsimp only [w, α]; rw [h4.1]; norm_num
    have htwo : ∀ i : Fin 11, central3x3W i = {i, 0} → i ≠ 0 → w i 0 = 1 - 2 * α 0 :=
      fun i hi hne ↦ by
        dsimp only [w]; rw [(thresholdRedistWeight_two α (1 / 2) hi hne.symm).1]; simp; ring
    have hw00 : w 0 0 = 1 := thresholdRedistWeight_singleton α (1 / 2) (by decide)
    have hV0 : weightedNeighborhoodVol central3x3M w α 0 = 149 / 64 := by
      rw [weightedNeighborhoodVol_def, show central3x3M 0 = {0, 1, 2, 4, 5, 6} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hw00, htwo 1 (by decide) (by decide), htwo 2 (by decide) (by decide),
        htwo 5 (by decide) (by decide), htwo 6 (by decide) (by decide), h40]
      simp [α, central3x3Alpha_apply]; norm_num
    have hcoeff := central3x3_Q9_coeff_eq (w := w) (α := α) (lam := central3x3Lam (1 / 2) 1)
      (by rw [hV0]; norm_num) (by simp [α, central3x3Alpha_apply])
    have hval : neighborhoodAvg central3x3M w α U_hat 0 = -9 / 1192 := by
      have h49 : w 4 9 = 3 / 8 := by dsimp only [w, α]; rw [h4.2.1]; norm_num
      have ha4 : α 4 = 1 / 8 := by simp [α, central3x3Alpha_apply]; norm_num
      have hlam41 : central3x3Lam (1 / 2) 1 4 1 = 1 / 4 := by simp [central3x3Lam_apply]; norm_num
      change weightedNeighborhoodVol central3x3M w α 0 * neighborhoodAvg central3x3M w α U_hat 0 =
        w 4 0 * w 4 9 * (α 4 - central3x3Lam (1 / 2) 1 4 1) at hcoeff
      rw [hV0, h40, h49, ha4, hlam41] at hcoeff; linarith
    exact ⟨hval, by rw [hval]; norm_num⟩

end Central3x3
end Papers.arxiv_2308_16332
