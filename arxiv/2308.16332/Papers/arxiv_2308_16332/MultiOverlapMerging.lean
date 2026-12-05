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

public import Papers.arxiv_2308_16332.CentralMerging

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Multi-Overlap (Overlap Count 3) State Redistribution Monotonicity

Formalization of Property 3 with overlap count 3 (`main.tex:436–438, 969`, `SM3` / Property 6 in
`supplementary_materials.pdf` pp. 5–7) of Berger–Giuliani, *A new provably stable weighted state
redistribution algorithm* (`arXiv:2308.16332`). Central merging properties (2×2 and
3×3, Properties 4–5) are formalized in `Papers.arxiv_2308_16332.CentralMerging`.

## Main declarations and source correspondence

- **Property 3 (Overlap Count 3) on `Fin 6` (`SM3` / Property 6, `(SM3.1)`)**:
  `overlap3M` (`_def`, `_apply`), `overlap3W` (`_def`, `_apply`),
  `overlap3Inflow` (`_def`, `_apply`), `overlap3Alpha` (`_def`, `_apply`),
  `overlap3Lam` (`_def`, `_apply`), `origSRDOverlap3W` (`_def`, `_apply`),
  `overlap3W_mem_iff_overlap3M_mem`, `overlap3_self_mem_W`,
  `overlap3W_eq_thresholdRedistWeight`, `overlap3_neighborhoodAvg_zero_eq`,
  `overlap3_neighborhoodAvg_one_eq`, `overlap3_neighborhoodAvg_four_eq`,
  `overlap3_threshold_quadCoeff_cfl_092_pos`, `overlap3_threshold_quadCoeff_pos`,
  `overlap3_threshold_mem_Icc`, `overlap3_threshold_conservation`, `overlap3_threshold_cfl_093_neg`,
  `overlap3_origSRD_quadCoeff_pos`, `overlap3_origSRD_mem_Icc`, `overlap3_origSRD_cfl_072_neg`.

## Source notes

- Exact SOS and affine algebraic proofs (`overlap3_threshold_quadCoeff_pos`,
  `overlap3_origSRD_quadCoeff_pos`) replace the numerical sweeps over `l ∈ [0, 1]` and
  `cfl ∈ [0, 0.92]` (or `[0, 0.71]`) described in `supplementary_materials.pdf` `SM3` (pp. 5–7).
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open NumericalAnalysis.FiniteVolume

/-! ### Overlap Count 3 on `Fin 6` (`main.tex:436–438, 969`, `SM3`, Property 6) -/

section Overlap3

/-- Merging neighborhoods `M_j` on `Fin 6` for overlap count 3 (`M_0 = {0, 1}`, `M_4 = {1, 4}`). -/
def overlap3M (j : Fin 6) : Finset (Fin 6) :=
  if j = 0 then {0, 1} else if j = 4 then {1, 4} else {j}

/-- Definitional unfolding of `overlap3M`. -/
theorem overlap3M_def (j : Fin 6) :
    overlap3M j = if j = 0 then {0, 1} else if j = 4 then {1, 4} else {j} := rfl

@[simp, grind =] theorem overlap3M_apply (j : Fin 6) :
    overlap3M j = if j = 0 then {0, 1} else if j = 4 then {1, 4} else {j} := rfl

/-- Update sets `W_i` on `Fin 6` for overlap count 3 (`W_1 = {0, 1, 4}`). -/
def overlap3W (i : Fin 6) : Finset (Fin 6) := if i = 1 then {0, 1, 4} else {i}

/-- Definitional unfolding of `overlap3W`. -/
theorem overlap3W_def (i : Fin 6) :
    overlap3W i = if i = 1 then {0, 1, 4} else {i} := rfl

@[simp, grind =] theorem overlap3W_apply (i : Fin 6) :
    overlap3W i = if i = 1 then {0, 1, 4} else {i} := rfl

/-- Exact reciprocity `j ∈ overlap3W i ↔ i ∈ overlap3M j` on `Fin 6`. -/
theorem overlap3W_mem_iff_overlap3M_mem (i j : Fin 6) :
    j ∈ overlap3W i ↔ i ∈ overlap3M j := by
  revert i j; decide

/-- Reflexivity `i ∈ overlap3W i` on `Fin 6`. -/
theorem overlap3_self_mem_W (i : Fin 6) : i ∈ overlap3W i := by
  revert i; decide

/-- Inflow neighbor sets on `Fin 6` for overlap count 3 with velocity `[1, 1]`. -/
def overlap3Inflow (i : Fin 6) : Finset (Fin 6) :=
  if i = 0 then {2} else if i = 1 then {0, 5} else if i = 4 then {1} else ∅

/-- Definitional unfolding of `overlap3Inflow`. -/
theorem overlap3Inflow_def (i : Fin 6) : overlap3Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5} else if i = 4 then {1} else ∅ := rfl

@[simp, grind =] theorem overlap3Inflow_apply (i : Fin 6) : overlap3Inflow i =
    if i = 0 then {2} else if i = 1 then {0, 5} else if i = 4 then {1} else ∅ := rfl

/-- Volume fractions `α_i` on `Fin 6` for overlap count 3 (`SM3` / Fig. SM3). -/
noncomputable def overlap3Alpha (l : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 ∨ i = 4 then l ^ 2 / 2 else if i = 1 then 1 - (1 - l) ^ 2 / 2 else 1

/-- Definitional unfolding of `overlap3Alpha`. -/
theorem overlap3Alpha_def (l : ℝ) (i : Fin 6) : overlap3Alpha l i =
    if i = 0 ∨ i = 4 then l ^ 2 / 2 else if i = 1 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

@[simp, grind =] theorem overlap3Alpha_apply (l : ℝ) (i : Fin 6) : overlap3Alpha l i =
    if i = 0 ∨ i = 4 then l ^ 2 / 2 else if i = 1 then 1 - (1 - l) ^ 2 / 2 else 1 := rfl

/-- Inflow CFL numbers `λ_{i, k}` on `Fin 6` with `dt / h = cfl / 2` for velocity `[1, 1]`. -/
noncomputable def overlap3Lam (l cfl : ℝ) (i k : Fin 6) : ℝ :=
  if i = 0 then (if k = 2 then cfl / 2 * l else 0)
  else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
  else if i = 4 then (if k = 1 then cfl / 2 * l else 0) else 0

/-- Definitional unfolding of `overlap3Lam`. -/
theorem overlap3Lam_def (l cfl : ℝ) (i k : Fin 6) :
    overlap3Lam l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0) else 0 := rfl

@[simp, grind =] theorem overlap3Lam_apply (l cfl : ℝ) (i k : Fin 6) :
    overlap3Lam l cfl i k =
      if i = 0 then (if k = 2 then cfl / 2 * l else 0)
      else if i = 1 then (if k = 0 then cfl / 2 * l else if k = 5 then cfl / 2 else 0)
      else if i = 4 then (if k = 1 then cfl / 2 * l else 0) else 0 := rfl

/-- Original equal-weight SRD (`w_{1, 0} = w_{1, 1} = w_{1, 4} = 1 / 3`) for overlap count 3. -/
noncomputable def origSRDOverlap3W (i j : Fin 6) : ℝ :=
  if i = 1 then (if j ∈ overlap3W 1 then 1 / 3 else 0) else if j = i then 1 else 0

/-- Definitional unfolding of `origSRDOverlap3W`. -/
theorem origSRDOverlap3W_def (i j : Fin 6) : origSRDOverlap3W i j =
    if i = 1 then (if j ∈ overlap3W 1 then 1 / 3 else 0) else if j = i then 1 else 0 := rfl

@[simp, grind =] theorem origSRDOverlap3W_apply (i j : Fin 6) : origSRDOverlap3W i j =
    if i = 1 then (if j ∈ overlap3W 1 then 1 / 3 else 0) else if j = i then 1 else 0 := rfl

/-- Exact identification of `thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2)` with
`(SM3.1)`: `w_{1,0} = w_{1,4} = 1 / 2 - α_0`, `w_{1,1} = 2 α_0`, unit row sums. -/
theorem overlap3W_eq_thresholdRedistWeight (l : ℝ) :
    let w := thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2)
    let α0 := overlap3Alpha l 0
    w 0 0 = 1 ∧ w 4 4 = 1 ∧ w 1 0 = 1 / 2 - α0 ∧ w 1 4 = 1 / 2 - α0 ∧ w 1 1 = 2 * α0 ∧
      (∀ i j, j ∉ overlap3W i → w i j = 0) ∧
      (∀ i, ∑ j ∈ overlap3W i, w i j = 1) := by
  dsimp only
  have h1 := thresholdRedistWeight_three (overlap3Alpha l) (1 / 2)
    (by decide : overlap3W 1 = {1, 0, 4}) (by decide) (by decide) (by decide)
  have h0 := thresholdRedistWeight_singleton (overlap3Alpha l) (1 / 2)
    (by decide : overlap3W 0 = {0})
  have h4 := thresholdRedistWeight_singleton (overlap3Alpha l) (1 / 2)
    (by decide : overlap3W 4 = {4})
  have ha0 : overlap3Alpha l 0 = l ^ 2 / 2 := by simp [overlap3Alpha_apply]
  have ha4 : overlap3Alpha l 4 = l ^ 2 / 2 := by simp [overlap3Alpha_apply]
  refine ⟨h0, h4, by linarith [h1.1, ha0], by linarith [h1.2.1, ha0, ha4],
    by linarith [h1.2.2, ha0, ha4], fun _ _ hj ↦ thresholdRedistWeight_of_notMem hj,
    fun i ↦ sum_thresholdRedistWeight_eq_one (overlap3Alpha l) (1 / 2) (overlap3_self_mem_W i)⟩

private lemma overlap3_restAvg_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {Q : Fin 6 → E}
    (hw_nn : ∀ l ∈ W 1, 0 ≤ w 1 l) (hsum : ∑ l ∈ W 1, w 1 l = 1) (hW1 : W 1 = {0, 1, 4}) :
    (w 1 0 - w 1 0 ^ 2) • restNeighborhoodAvg W w Q 0 1 =
        w 1 0 • (w 1 1 • Q 1 + w 1 4 • Q 4) ∧
      (w 1 1 - w 1 1 ^ 2) • restNeighborhoodAvg W w Q 1 1 =
        w 1 1 • (w 1 0 • Q 0 + w 1 4 • Q 4) ∧
      (w 1 4 - w 1 4 ^ 2) • restNeighborhoodAvg W w Q 4 1 =
        w 1 4 • (w 1 0 • Q 0 + w 1 1 • Q 1) := by
  have her_rule : ∀ m a b : Fin 6, m ∈ ({0, 1, 4} : Finset (Fin 6)) →
      a ∈ ({0, 1, 4} : Finset (Fin 6)) → b ∈ ({0, 1, 4} : Finset (Fin 6)) →
      m ≠ a → m ≠ b → a ≠ b → ({0, 1, 4} : Finset (Fin 6)).erase m = {a, b} := by decide
  have aux : ∀ {m a b : Fin 6}, m ∈ W 1 → a ∈ W 1 → b ∈ W 1 → m ≠ a → m ≠ b → a ≠ b →
      (w 1 m - w 1 m ^ 2) • restNeighborhoodAvg W w Q m 1 =
        w 1 m • (w 1 a • Q a + w 1 b • Q b) := by
    intro m a b hm ha hb hma hmb hab
    rw [show w 1 m - w 1 m ^ 2 = w 1 m * (1 - w 1 m) by ring, ← smul_smul,
      smul_restNeighborhoodAvg hw_nn hsum hm Q, restStateRedistribute_def,
      show (W 1).erase m = {a, b} from by
        rw [hW1]; exact her_rule m a b (hW1 ▸ hm) (hW1 ▸ ha) (hW1 ▸ hb) hma hmb hab,
      Finset.sum_pair hab]
  refine ⟨aux (by rw [hW1]; decide) (by rw [hW1]; decide) (by rw [hW1]; decide)
      (by decide) (by decide) (by decide),
    aux (by rw [hW1]; decide) (by rw [hW1]; decide) (by rw [hW1]; decide)
      (by decide) (by decide) (by decide),
    aux (by rw [hW1]; decide) (by rw [hW1]; decide) (by rw [hW1]; decide)
      (by decide) (by decide) (by decide)⟩

/-- Overlap-3 update identity for neighborhood `0` in `[AddCommMonoid E] [Module ℝ E]`. -/
theorem overlap3_neighborhoodAvg_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV0 : weightedNeighborhoodVol overlap3M w α 0 ≠ 0) (hα0 : α 0 ≠ 0) (hα1 : α 1 ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1, 4}) (h02 : 0 ∉ W 2) (h05 : 0 ∉ W 5)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0)
    (hU_hat : ∀ i ∈ overlap3M 0, U_hat i = srdInflowStep overlap3Inflow lam α W w Q i) :
    weightedNeighborhoodVol overlap3M w α 0 • neighborhoodAvg overlap3M w α U_hat 0 =
      normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) • Q 0 +
        (w 1 0 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 1 • Q 1 + w 1 4 • Q 4) +
        lam 0 2 • stateRedistribute W w Q 2 +
        (w 1 0 * lam 1 5) • stateRedistribute W w Q 5 := by
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV0 (fun i hi ↦ by
    rcases (by revert i hi; decide : i = 0 ∨ i = 1) with rfl | rfl <;> assumption)
    hw_nn hsum hsupp0 (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have hw00 : w 0 0 = 1 := by simpa [hW0] using hsum 0
  have hw20 : w 2 0 = 0 := hsupp0 2 h02
  have hw50 : w 5 0 = 0 := hsupp0 5 h05
  rw [heq]
  simp only [show overlap3M 0 = {0, 1} from by decide,
    Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1), ↓reduceIte,
    Fin.reduceEq, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5),
    hw00, hw20, hw50, restNeighborhoodAvg_of_notMem h02 hw20 Q,
    restNeighborhoodAvg_of_notMem h05 hw50 Q, normalMergeQuadCoeff_apply]
  have hsub : ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) •
      restNeighborhoodAvg W w Q 0 1 =
      (w 1 0 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 1 • Q 1 + w 1 4 • Q 4) := by
    rw [mul_comm, ← smul_smul, (overlap3_restAvg_one (hw_nn 1) (hsum 1) hW1 (Q := Q)).1,
      smul_smul]; congr 1; ring
  rw [← hsub]; module

/-- Overlap-3 update identity for neighborhood `1` in `[AddCommMonoid E] [Module ℝ E]`. -/
theorem overlap3_neighborhoodAvg_one_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV1 : weightedNeighborhoodVol overlap3M w α 1 ≠ 0) (hα1 : α 1 ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1, 4}) (h15 : 1 ∉ W 5)
    (hsupp1 : ∀ m, 1 ∉ W m → w m 1 = 0)
    (hU_hat : ∀ i ∈ overlap3M 1, U_hat i = srdInflowStep overlap3Inflow lam α W w Q i) :
    weightedNeighborhoodVol overlap3M w α 1 • neighborhoodAvg overlap3M w α U_hat 1 =
      (w 1 1 ^ 2 * (α 1 - (lam 1 0 + lam 1 5))) • Q 1 +
        (w 1 1 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 0 • Q 0 + w 1 4 • Q 4) +
        (w 1 1 * lam 1 0) • Q 0 + (w 1 1 * lam 1 5) • stateRedistribute W w Q 5 := by
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV1 (fun i hi ↦ by
    rw [show overlap3M 1 = {1} from by decide, Finset.mem_singleton] at hi; rwa [hi])
    hw_nn hsum hsupp1 (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have h10 : (1 : Fin 6) ∉ W 0 := by rw [hW0]; decide
  have hw00 : w 0 0 = 1 := by simpa [hW0] using hsum 0
  have hw01 : w 0 1 = 0 := hsupp1 0 h10
  have hw51 : w 5 1 = 0 := hsupp1 5 h15
  have hr0 : restNeighborhoodAvg W w Q 1 0 = Q 0 := by
    rw [restNeighborhoodAvg_of_notMem h10 hw01 Q, stateRedistribute_def, hW0,
      Finset.sum_singleton, hw00, one_smul]
  rw [heq]
  simp only [show overlap3M 1 = {1} from by decide, Finset.sum_singleton,
    ↓reduceIte, Fin.reduceEq, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5), hw01, hw51, hr0,
    restNeighborhoodAvg_of_notMem h15 hw51 Q]
  have hsub : ((w 1 1 - w 1 1 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) •
      restNeighborhoodAvg W w Q 1 1 =
      (w 1 1 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 0 • Q 0 + w 1 4 • Q 4) := by
    rw [mul_comm, ← smul_smul, (overlap3_restAvg_one (hw_nn 1) (hsum 1) hW1 (Q := Q)).2.1,
      smul_smul]; congr 1; ring
  rw [← hsub]; module

/-- Overlap-3 update identity for neighborhood `4` in `[AddCommMonoid E] [Module ℝ E]`. -/
theorem overlap3_neighborhoodAvg_four_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV4 : weightedNeighborhoodVol overlap3M w α 4 ≠ 0) (hα1 : α 1 ≠ 0) (hα4 : α 4 ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1, 4}) (hW4 : W 4 = {4}) (h45 : 4 ∉ W 5)
    (hsupp4 : ∀ m, 4 ∉ W m → w m 4 = 0)
    (hU_hat : ∀ i ∈ overlap3M 4, U_hat i = srdInflowStep overlap3Inflow lam α W w Q i) :
    weightedNeighborhoodVol overlap3M w α 4 • neighborhoodAvg overlap3M w α U_hat 4 =
      ((α 4 - lam 4 1) + w 1 4 ^ 2 * (α 1 - (lam 1 0 + lam 1 5)) + w 1 4 * lam 4 1) • Q 4 +
        (w 1 4 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 0 • Q 0 + w 1 1 • Q 1) +
        (lam 4 1 * w 1 1) • Q 1 + (lam 4 1 * w 1 0 + w 1 4 * lam 1 0) • Q 0 +
        (w 1 4 * lam 1 5) • stateRedistribute W w Q 5 := by
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV4 (fun i hi ↦ by
    rcases (by revert i hi; decide : i = 1 ∨ i = 4) with rfl | rfl <;> assumption)
    hw_nn hsum hsupp4 (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have h40 : (4 : Fin 6) ∉ W 0 := by rw [hW0]; decide
  have hw00 : w 0 0 = 1 := by simpa [hW0] using hsum 0
  have hw44 : w 4 4 = 1 := by simpa [hW4] using hsum 4
  have hw04 : w 0 4 = 0 := hsupp4 0 h40
  have hw54 : w 5 4 = 0 := hsupp4 5 h45
  have hr1_lam : (1 - w 1 4) • restNeighborhoodAvg W w Q 4 1 = w 1 0 • Q 0 + w 1 1 • Q 1 := by
    rw [smul_restNeighborhoodAvg (hw_nn 1) (hsum 1) (by rw [hW1]; decide) Q,
      restStateRedistribute_def, show (W 1).erase 4 = {0, 1} from by rw [hW1]; decide,
      Finset.sum_pair (by decide)]
  have hr0 : restNeighborhoodAvg W w Q 4 0 = Q 0 := by
    rw [restNeighborhoodAvg_of_notMem h40 hw04 Q, stateRedistribute_def, hW0,
      Finset.sum_singleton, hw00, one_smul]
  rw [heq]
  simp only [show overlap3M 4 = {1, 4} from by decide,
    Finset.sum_pair (by decide : (1 : Fin 6) ≠ 4), ↓reduceIte,
    Fin.reduceEq, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5),
    hw44, hw04, hw54, hr0, restNeighborhoodAvg_of_notMem h45 hw54 Q]
  have hsub : ((w 1 4 - w 1 4 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) •
      restNeighborhoodAvg W w Q 4 1 =
      (w 1 4 * (α 1 - (lam 1 0 + lam 1 5))) • (w 1 0 • Q 0 + w 1 1 • Q 1) := by
    rw [mul_comm, ← smul_smul, (overlap3_restAvg_one (hw_nn 1) (hsum 1) hW1 (Q := Q)).2.2,
      smul_smul]; congr 1; ring
  have hsub2 : (lam 4 1 * (1 - w 1 4)) • restNeighborhoodAvg W w Q 4 1 =
      lam 4 1 • (w 1 0 • Q 0 + w 1 1 • Q 1) := by
    rw [mul_comm, ← smul_smul, smul_comm, hr1_lam]
  rw [← hsub, one_smul, hsub2]; module

/-- Exact SM7 SOS factorization and strict positivity at `cfl = 92 / 100` for threshold weights. -/
theorem overlap3_threshold_quadCoeff_cfl_092_pos {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    let α := overlap3Alpha l
    let lam := overlap3Lam l (92 / 100)
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    200 * normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) =
        52 * (l ^ 2 - 25 / 26 * l + 19 / 100) ^ 2 +
          1028 / 325 * l ^ 2 + 307 / 2500 + 25 * l ^ 5 * (1 - l) + 2 * l ^ 5 ∧
      0 < normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) := by
  have hid : 200 * normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
      (overlap3Lam l (92 / 100) 0 2) (overlap3Lam l (92 / 100) 1 0)
      (overlap3Lam l (92 / 100) 1 5)
      (thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2) 1 0) =
      52 * (l ^ 2 - 25 / 26 * l + 19 / 100) ^ 2 +
        1028 / 325 * l ^ 2 + 307 / 2500 + 25 * l ^ 5 * (1 - l) + 2 * l ^ 5 := by
    rw [(overlap3W_eq_thresholdRedistWeight l).2.2.1]
    simp only [normalMergeQuadCoeff_apply, overlap3Alpha_apply, overlap3Lam_apply]; norm_num; ring
  exact ⟨hid, by
    nlinarith [sq_nonneg (l ^ 2 - 25 / 26 * l + 19 / 100), sq_nonneg l,
      pow_nonneg hl0 5, mul_nonneg (pow_nonneg hl0 5) (sub_nonneg.mpr hl1)]⟩

/-- Strict positivity of `normalMergeQuadCoeff` for overlap count 3 with threshold weights across
ALL `l ∈ [0, 1]` and ALL `cfl ∈ [0, 92 / 100]` (`Property 6`). -/
theorem overlap3_threshold_quadCoeff_pos {l cfl : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 92 / 100) :
    let α := overlap3Alpha l
    let lam := overlap3Lam l cfl
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    0 < normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) := by
  dsimp only; set α := overlap3Alpha l; set w := thresholdRedistWeight overlap3W α (1 / 2)
  set f : ℝ → ℝ := fun c ↦ normalMergeQuadCoeff (α 0) (α 1)
    (overlap3Lam l c 0 2) (overlap3Lam l c 1 0) (overlap3Lam l c 1 5) (w 1 0)
  have haff : (92 / 100 : ℝ) * f cfl = (92 / 100 - cfl) * f 0 + cfl * f (92 / 100) := by
    simp only [f, normalMergeQuadCoeff_apply, overlap3Lam_apply]; norm_num; ring
  have hw10 : w 1 0 = (1 - l ^ 2) / 2 := by
    dsimp only [w]; rw [(overlap3W_eq_thresholdRedistWeight l).2.2.1]
    simp only [overlap3Alpha_apply]; norm_num; ring
  have hf0 : 0 < f 0 := by
    have h8 : 8 * f 0 = 4 * l ^ 2 + (1 - l ^ 2) ^ 2 * (2 - (1 - l) ^ 2) := by
      simp only [f, normalMergeQuadCoeff_apply, overlap3Lam_apply, hw10, α, overlap3Alpha_apply]
      norm_num; ring
    have h2 : (1 - l ^ 2) ^ 2 ≤ (1 - l ^ 2) ^ 2 * (2 - (1 - l) ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    nlinarith [sq_nonneg l]
  have hf92 : 0 < f (92 / 100) := (overlap3_threshold_quadCoeff_cfl_092_pos hl0 hl1).2
  have hprod : 0 < (92 / 100 - cfl) * f 0 + cfl * f (92 / 100) := by
    rcases eq_or_lt_of_le hcfl0 with rfl | hpos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hf0.le) (mul_pos hpos hf92)
  change 0 < f cfl; linarith

private lemma overlap3_mem_Icc_of_quadCoeff {w : Fin 6 → Fin 6 → ℝ} {l cfl lo hi : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    (hw_nn : ∀ m, ∀ k ∈ overlap3W m, 0 ≤ w m k) (hsum : ∀ m, ∑ k ∈ overlap3W m, w m k = 1)
    (hsupp : ∀ m k, k ∉ overlap3W m → w m k = 0)
    (hw10_le : w 1 0 ≤ 1) (hw11_pos : 0 < w 1 1) (hw11_le : w 1 1 ≤ 1) (hw14_eq : w 1 4 = w 1 0)
    (hquad : 0 ≤ normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
      (overlap3Lam l cfl 0 2) (overlap3Lam l cfl 1 0) (overlap3Lam l cfl 1 5) (w 1 0))
    {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ ({0, 1, 4} : Finset (Fin 6)),
      U_hat i = srdInflowStep overlap3Inflow (overlap3Lam l cfl) (overlap3Alpha l) overlap3W w Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    let α := overlap3Alpha l
    let Q_next := neighborhoodAvg overlap3M w α U_hat
    Q_next 0 ∈ Set.Icc lo hi ∧ Q_next 1 ∈ Set.Icc lo hi ∧ Q_next 4 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 0 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 1 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 4 ∈ Set.Icc lo hi := by
  dsimp only; set α := overlap3Alpha l; set lam := overlap3Lam l cfl
  set Q_next := neighborhoodAvg overlap3M w α U_hat
  have hα_pos : ∀ m : Fin 6, 0 < α m := fun m ↦ by
    simp only [α, overlap3Alpha_apply]; split_ifs <;> nlinarith
  have hw00 : w 0 0 = 1 := by simpa [show overlap3W 0 = {0} from by decide] using hsum 0
  have hw44 : w 4 4 = 1 := by simpa [show overlap3W 4 = {4} from by decide] using hsum 4
  have hw_le : ∀ m k : Fin 6, w m k ≤ 1 := fun m k ↦ by
    by_cases hk : k ∈ overlap3W m
    · exact (Finset.single_le_sum (hw_nn m) hk).trans_eq (hsum m)
    · rw [hsupp m k hk]; norm_num
  have hV : ∀ j : Fin 6, 0 < w j j → 0 < weightedNeighborhoodVol overlap3M w α j := fun j hj ↦
    weightedNeighborhoodVol_pos
      (fun m hm ↦ hw_nn m j ((overlap3W_mem_iff_overlap3M_mem m j).mpr hm))
      (fun m _ ↦ (hα_pos m).le)
      ((overlap3W_mem_iff_overlap3M_mem j j).mp (overlap3_self_mem_W j)) hj (hα_pos j)
  have hsub1 : lam 1 0 + lam 1 5 ≤ α 1 := by
    simp only [lam, overlap3Lam_apply, α, overlap3Alpha_apply]; norm_num; nlinarith
  have hlam_nn : ∀ i k, 0 ≤ lam i k := fun i k ↦ by
    simp only [lam, overlap3Lam_apply]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by linarith) hl0.le | linarith
  have hw10_nn : 0 ≤ w 1 0 := hw_nn 1 0 (by decide)
  have hQ0 : Q_next 0 ∈ Set.Icc lo hi := by
    refine srd_general_update_mem_Icc (hV 0 (by rw [hw00]; norm_num))
      (fun i _ ↦ (hα_pos i).ne') hw_nn hsum (fun m hm ↦ hsupp m 0 hm)
      (fun i hi ↦ hU_hat i (by rcases (by revert i hi; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
        decide)) ?_ ?_ ?_ hQ
    · rw [show overlap3M 0 = {0, 1} from by decide, Finset.sum_pair (by decide)]
      simp only [show overlap3Inflow 0 = {2} from by decide,
        show overlap3Inflow 1 = {0, 5} from by decide, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5), hw00, hsupp 2 0 (by decide),
        hsupp 5 0 (by decide), show (1 ^ 2 * (α 0 - lam 0 2) + 1 * (0 * lam 0 2)) +
          (w 1 0 ^ 2 * (α 1 - (lam 1 0 + lam 1 5)) + w 1 0 * (1 * lam 1 0 + 0 * lam 1 5)) =
          normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) from by
        rw [normalMergeQuadCoeff_apply]; ring]
      exact hquad
    · intro i hi
      rcases (by revert i hi; decide : i = 0 ∨ i = 1) with rfl | rfl
      · rw [hw00]; norm_num
      · rw [show overlap3Inflow 1 = {0, 5} from by decide, Finset.sum_pair (by decide)]
        exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hsub1)
    · intro i hi k _
      exact mul_nonneg (hw_nn i 0 ((overlap3W_mem_iff_overlap3M_mem i 0).mpr hi))
        (mul_nonneg (hlam_nn i k) (sub_nonneg.mpr (hw_le k 0)))
  have hQ1 : Q_next 1 ∈ Set.Icc lo hi :=
    srd_singleton_mem_Icc (by decide) (hV 1 hw11_pos) (hα_pos 1).ne' hw_nn hsum
      (hw_nn 1 1 (by decide)) hw11_le (fun m hm ↦ hsupp m 1 hm)
      (fun k hk ↦ by rcases (by revert k hk; decide : k = 0 ∨ k = 5) with rfl | rfl <;> decide)
      (fun k _ ↦ hlam_nn 1 k) (by rw [show overlap3Inflow 1 = {0, 5} from by decide,
        Finset.sum_pair (by decide)]; exact hsub1)
      (fun i hi ↦ hU_hat i (by
        rw [show overlap3M 1 = {1} from by decide, Finset.mem_singleton] at hi; rw [hi]; decide)) hQ
  have hQ4 : Q_next 4 ∈ Set.Icc lo hi := by
    refine srd_general_update_mem_Icc (hV 4 (by rw [hw44]; norm_num))
      (fun i _ ↦ (hα_pos i).ne') hw_nn hsum (fun m hm ↦ hsupp m 4 hm)
      (fun i hi ↦ hU_hat i (by rcases (by revert i hi; decide : i = 1 ∨ i = 4) with rfl | rfl <;>
        decide)) ?_ ?_ ?_ hQ
    · rw [show overlap3M 4 = {1, 4} from by decide, Finset.sum_pair (by decide)]
      simp only [show overlap3Inflow 1 = {0, 5} from by decide,
        show overlap3Inflow 4 = {1} from by decide, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5), hw44, hsupp 0 4 (by decide),
        hsupp 5 4 (by decide), show (w 1 4 ^ 2 * (α 1 - (lam 1 0 + lam 1 5)) +
          w 1 4 * (0 * lam 1 0 + 0 * lam 1 5)) +
          (1 ^ 2 * (α 4 - lam 4 1) + 1 * (w 1 4 * lam 4 1)) =
          normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) from by
        rw [hw14_eq, show α 4 = α 0 by simp [α, overlap3Alpha_apply],
          show lam 4 1 = lam 0 2 by simp [lam, overlap3Lam_apply],
          ← show lam 1 0 = lam 0 2 by simp [lam, overlap3Lam_apply],
          normalMergeQuadCoeff_apply]; ring]
      exact hquad
    · intro i hi
      rcases (by revert i hi; decide : i = 1 ∨ i = 4) with rfl | rfl
      · rw [show overlap3Inflow 1 = {0, 5} from by decide, Finset.sum_pair (by decide)]
        exact mul_nonneg (by rw [hw14_eq]; nlinarith) (sub_nonneg.mpr hsub1)
      · rw [hw44]; norm_num
    · intro i hi k _
      exact mul_nonneg (hw_nn i 4 ((overlap3W_mem_iff_overlap3M_mem i 4).mpr hi))
        (mul_nonneg (hlam_nn i k) (sub_nonneg.mpr (hw_le k 4)))
  have hst : ∀ i : Fin 6, (∀ j ∈ overlap3W i, Q_next j ∈ Set.Icc lo hi) →
      stateRedistribute overlap3W w Q_next i ∈ Set.Icc lo hi := fun i hi ↦
    stateRedistribute_mem_Icc (hw_nn i) (hsum i) hi
  refine ⟨hQ0, hQ1, hQ4,
    hst 0 (fun j hj ↦ by
      rw [show overlap3W 0 = {0} from by decide, Finset.mem_singleton] at hj; rwa [hj]),
    hst 1 (fun j hj ↦ by
      rcases (by revert j hj; decide : j = 0 ∨ j = 1 ∨ j = 4) with rfl | rfl | rfl <;> assumption),
    hst 4 (fun j hj ↦ by
      rw [show overlap3W 4 = {4} from by decide, Finset.mem_singleton] at hj; rwa [hj])⟩

private lemma overlap3_threshold_props {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    let α := overlap3Alpha l
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    (∀ m, ∀ k ∈ overlap3W m, 0 ≤ w m k) ∧ (∀ m, ∑ k ∈ overlap3W m, w m k = 1) ∧
      (∀ m k, k ∉ overlap3W m → w m k = 0) ∧ w 1 0 ≤ 1 ∧ 0 < w 1 1 ∧ w 1 1 ≤ 1 ∧
      w 1 4 = w 1 0 ∧ (∀ j, 0 < weightedNeighborhoodVol overlap3M w α j) := by
  dsimp only; set α := overlap3Alpha l; set w := thresholdRedistWeight overlap3W α (1 / 2)
  have hα_pos : ∀ m : Fin 6, 0 < α m := fun m ↦ by
    simp only [α, overlap3Alpha_apply]; split_ifs <;> nlinarith
  have hbnd : ∀ m : Fin 6, ∀ r ∈ (overlap3W m).erase m, 0 ≤ α r ∧ α r ≤ 1 / 2 := fun m r _ ↦ by
    rcases (by revert m r; decide : r = 0 ∨ r = 4) with rfl | rfl <;>
      exact ⟨(hα_pos _).le, by simp [α, overlap3Alpha_apply]; nlinarith⟩
  have hw_nn : ∀ m, ∀ k ∈ overlap3W m, 0 ≤ w m k := fun m k _ ↦
    thresholdRedistWeight_nonneg (overlap3_self_mem_W m) (by norm_num) (hbnd m) k
  have hwt := overlap3W_eq_thresholdRedistWeight l
  have hw11_pos : 0 < w 1 1 := by
    dsimp only [w]; rw [hwt.2.2.2.2.1]; exact mul_pos (by norm_num) (hα_pos 0)
  have hV_pos : ∀ j : Fin 6, 0 < weightedNeighborhoodVol overlap3M w α j := fun j ↦ by
    refine weightedNeighborhoodVol_pos
      (fun m hm ↦ hw_nn m j ((overlap3W_mem_iff_overlap3M_mem m j).mpr hm))
      (fun m _ ↦ (hα_pos m).le)
      ((overlap3W_mem_iff_overlap3M_mem j j).mp (overlap3_self_mem_W j)) ?_ (hα_pos j)
    rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 4 ∨ overlap3W j = {j}) with
      rfl | rfl | rfl | hj
    · change 0 < thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2) 0 0
      rw [hwt.1]; norm_num
    · exact hw11_pos
    · change 0 < thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2) 4 4
      rw [hwt.2.1]; norm_num
    · dsimp only [w]; rw [thresholdRedistWeight_singleton α (1 / 2) hj]; norm_num
  exact ⟨hw_nn, fun m ↦ sum_thresholdRedistWeight_eq_one α (1 / 2) (overlap3_self_mem_W m),
    fun _ _ hk ↦ thresholdRedistWeight_of_notMem hk,
    thresholdRedistWeight_le_one (overlap3_self_mem_W 1) (by norm_num) (hbnd 1) 0, hw11_pos,
    thresholdRedistWeight_le_one (overlap3_self_mem_W 1) (by norm_num) (hbnd 1) 1,
    by dsimp only [w]; rw [hwt.2.2.2.1, hwt.2.2.1], hV_pos⟩

/-- Full `Set.Icc lo hi` monotonicity (`Property 6`) for overlap count 3 with threshold weights
across ALL `0 < l ≤ 1` and ALL `0 ≤ cfl ≤ 92 / 100`. -/
theorem overlap3_threshold_mem_Icc {l cfl lo hi : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 92 / 100) {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ ({0, 1, 4} : Finset (Fin 6)),
      U_hat i = srdInflowStep overlap3Inflow (overlap3Lam l cfl) (overlap3Alpha l) overlap3W
        (thresholdRedistWeight overlap3W (overlap3Alpha l) (1 / 2)) Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    let α := overlap3Alpha l
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    let Q_next := neighborhoodAvg overlap3M w α U_hat
    Q_next 0 ∈ Set.Icc lo hi ∧ Q_next 1 ∈ Set.Icc lo hi ∧ Q_next 4 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 0 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 1 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W w Q_next 4 ∈ Set.Icc lo hi := by
  have hp := overlap3_threshold_props hl0 hl1
  exact overlap3_mem_Icc_of_quadCoeff hl0 hl1 hcfl0 (by linarith) hp.1 hp.2.1 hp.2.2.1
    hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
    (overlap3_threshold_quadCoeff_pos hl0.le hl1 hcfl0 hcfl1).le hU_hat hQ

/-- Exact discrete conservation on `Fin 6` for overlap count 3 with threshold weights. -/
theorem overlap3_threshold_conservation {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (U : Fin 6 → E) :
    let α := overlap3Alpha l
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    ∑ i : Fin 6, α i • stateRedistribute overlap3W w (neighborhoodAvg overlap3M w α U) i =
      ∑ m : Fin 6, α m • U m := by
  have hp := overlap3_threshold_props hl0 hl1
  exact sum_smul_stateRedistribute_neighborhoodAvg overlap3W_mem_iff_overlap3M_mem
    hp.2.1 (fun j ↦ (hp.2.2.2.2.2.2.2 j).ne') U

private lemma overlap3_zero_neg_witness {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} (hα0 : 0 < α 0) (hα1 : 0 < α 1)
    (hV0 : 0 < weightedNeighborhoodVol overlap3M w α 0)
    (hw_nn : ∀ m, ∀ l ∈ overlap3W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ overlap3W m, w m l = 1)
    (hsupp0 : ∀ m, 0 ∉ overlap3W m → w m 0 = 0)
    (hneg_c : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) < 0) :
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep overlap3Inflow lam α overlap3W w Q
    (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧ neighborhoodAvg overlap3M w α U_hat 0 < 0 ∧
      neighborhoodAvg overlap3M w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro Q U_hat
  have hQ : ∀ m, Q m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by dsimp only [Q]; split_ifs <;> norm_num
  have havg := overlap3_neighborhoodAvg_zero_eq (E := ℝ) (lam := lam) (Q := Q) (U_hat := U_hat)
    hV0.ne' hα0.ne' hα1.ne' hw_nn hsum (by decide) (by decide) (by decide) (by decide) hsupp0
    (fun _ _ ↦ rfl)
  have hst25 : stateRedistribute overlap3W w Q 2 = 0 ∧ stateRedistribute overlap3W w Q 5 = 0 := by
    refine ⟨?_, ?_⟩ <;> (rw [stateRedistribute_def]; simp [overlap3W_apply, Q])
  simp only [smul_eq_mul, hst25.1, hst25.2, show Q 0 = 1 from rfl, show Q 1 = 0 from by simp [Q],
    show Q 4 = 0 from by simp [Q], mul_zero, add_zero, mul_one] at havg
  have hneg : neighborhoodAvg overlap3M w α U_hat 0 < 0 := by nlinarith
  exact ⟨hQ, hneg, fun hm ↦ hneg.not_ge hm.1⟩

/-- Failure witness for overlap count 3 with threshold weights at `cfl = 93 / 100`, `l = 1 / 4`:
`normalMergeQuadCoeff = -121 / 409600 < 0` and `[0, 1]` exits into `< 0`. -/
theorem overlap3_threshold_cfl_093_neg :
    let α := overlap3Alpha (1 / 4)
    let lam := overlap3Lam (1 / 4) (93 / 100)
    let w := thresholdRedistWeight overlap3W α (1 / 2)
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep overlap3Inflow lam α overlap3W w Q
    normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) = -121 / 409600 ∧
      normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) < 0 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧ neighborhoodAvg overlap3M w α U_hat 0 < 0 ∧
      neighborhoodAvg overlap3M w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam w Q U_hat
  have hp := overlap3_threshold_props (l := 1 / 4) (by norm_num) (by norm_num)
  have hw10 : w 1 0 = 15 / 32 := by
    dsimp only [w]; rw [(overlap3W_eq_thresholdRedistWeight (1 / 4)).2.2.1]
    simp [overlap3Alpha_apply]; norm_num
  have hcoeff : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) =
      -121 / 409600 := by rw [hw10]; simp [α, lam, normalMergeQuadCoeff_apply]; norm_num
  have hwit := overlap3_zero_neg_witness (by simp [overlap3Alpha_apply])
    (by simp [overlap3Alpha_apply]; norm_num) (hp.2.2.2.2.2.2.2 0) hp.1 hp.2.1
    (fun m hm ↦ hp.2.2.1 m 0 hm) (by rw [hcoeff]; norm_num)
  exact ⟨hcoeff, by rw [hcoeff]; norm_num, hwit.1, hwit.2.1, hwit.2.2⟩

private lemma origSRDOverlap3W_props :
    (∀ m, ∀ k ∈ overlap3W m, 0 ≤ origSRDOverlap3W m k) ∧
      (∀ m, ∑ k ∈ overlap3W m, origSRDOverlap3W m k = 1) ∧
      (∀ m k, k ∉ overlap3W m → origSRDOverlap3W m k = 0) := by
  refine ⟨fun m k _ ↦ by simp only [origSRDOverlap3W_apply]; split_ifs <;> norm_num, fun m ↦ ?_,
    fun m k hk ↦ ?_⟩
  · by_cases hm : m = 1
    · rw [hm, show overlap3W 1 = {0, 1, 4} from by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [origSRDOverlap3W_apply]; norm_num
    · rw [show overlap3W m = {m} from by revert m hm; decide, Finset.sum_singleton]
      simp [origSRDOverlap3W_apply, hm]
  · by_cases hm : m = 1
    · subst hm; simp only [origSRDOverlap3W_apply, ↓reduceIte, ite_eq_right_iff]
      intro h; exact absurd h hk
    · simp [origSRDOverlap3W_apply, hm, show k ≠ m from fun h ↦ hk (h ▸ overlap3_self_mem_W m)]

/-- Exact square-completion + strict positivity of `normalMergeQuadCoeff` for original equal-weight
SRD (`origSRDOverlap3W 1 0 = 1 / 3`) across all `l : ℝ` and `cfl ∈ [0, 71 / 100]`. -/
theorem overlap3_origSRD_quadCoeff_pos {l cfl : ℝ}
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 71 / 100) :
    normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
        (overlap3Lam l (71 / 100) 0 2) (overlap3Lam l (71 / 100) 1 0)
        (overlap3Lam l (71 / 100) 1 5) (origSRDOverlap3W 1 0) =
        (2 / 3 * l - 99 / 800) ^ 2 + 4591 / 5760000 ∧
      0 < normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
        (overlap3Lam l cfl 0 2) (overlap3Lam l cfl 1 0) (overlap3Lam l cfl 1 5)
        (origSRDOverlap3W 1 0) := by
  have hid : normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
      (overlap3Lam l (71 / 100) 0 2) (overlap3Lam l (71 / 100) 1 0)
      (overlap3Lam l (71 / 100) 1 5) (origSRDOverlap3W 1 0) =
      (2 / 3 * l - 99 / 800) ^ 2 + 4591 / 5760000 := by
    simp only [normalMergeQuadCoeff_apply, overlap3Alpha_apply, overlap3Lam_apply,
      origSRDOverlap3W_apply]; norm_num; ring
  set f : ℝ → ℝ := fun c ↦ normalMergeQuadCoeff (overlap3Alpha l 0) (overlap3Alpha l 1)
    (overlap3Lam l c 0 2) (overlap3Lam l c 1 0) (overlap3Lam l c 1 5) (origSRDOverlap3W 1 0)
  have haff : (71 / 100 : ℝ) * f cfl = (71 / 100 - cfl) * f 0 + cfl * f (71 / 100) := by
    simp only [f, normalMergeQuadCoeff_apply, overlap3Lam_apply]; norm_num; ring
  have hf0 : 0 < f 0 := by
    have heq : f 0 = 1 / 18 + l / 9 + 4 / 9 * l ^ 2 := by
      simp only [f, normalMergeQuadCoeff_apply, overlap3Alpha_apply, overlap3Lam_apply,
        origSRDOverlap3W_apply]; norm_num; ring
    nlinarith [sq_nonneg (2 / 3 * l + 1 / 12)]
  have hf71 : 0 < f (71 / 100) := by
    change 0 < normalMergeQuadCoeff _ _ _ _ _ _ at *
    rw [hid]; nlinarith [sq_nonneg (2 / 3 * l - 99 / 800)]
  refine ⟨hid, by
    change 0 < f cfl
    rcases eq_or_lt_of_le hcfl0 with rfl | hpos
    · exact hf0
    · have hprod := add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith : 0 ≤ 71 / 100 - cfl) hf0.le) (mul_pos hpos hf71)
      linarith⟩

/-- Full `Set.Icc lo hi` monotonicity for overlap count 3 with original equal weights
(`origSRDOverlap3W`, `w = 1 / 3`) across ALL `0 < l ≤ 1` and `0 ≤ cfl ≤ 71 / 100`. -/
theorem overlap3_origSRD_mem_Icc {l cfl lo hi : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 71 / 100) {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ ({0, 1, 4} : Finset (Fin 6)),
      U_hat i = srdInflowStep overlap3Inflow (overlap3Lam l cfl) (overlap3Alpha l)
        overlap3W origSRDOverlap3W Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    let Q_next := neighborhoodAvg overlap3M origSRDOverlap3W (overlap3Alpha l) U_hat
    Q_next 0 ∈ Set.Icc lo hi ∧ Q_next 1 ∈ Set.Icc lo hi ∧ Q_next 4 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W origSRDOverlap3W Q_next 0 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W origSRDOverlap3W Q_next 1 ∈ Set.Icc lo hi ∧
      stateRedistribute overlap3W origSRDOverlap3W Q_next 4 ∈ Set.Icc lo hi := by
  have hp := origSRDOverlap3W_props
  exact overlap3_mem_Icc_of_quadCoeff hl0 hl1 hcfl0 (by linarith) hp.1 hp.2.1 hp.2.2
    (by simp [origSRDOverlap3W_apply]; norm_num) (by simp [origSRDOverlap3W_apply])
    (by simp [origSRDOverlap3W_apply]; norm_num) (by simp [origSRDOverlap3W_apply])
    (overlap3_origSRD_quadCoeff_pos hcfl0 hcfl1).2.le hU_hat hQ

/-- Failure witness for original equal-weight SRD (`w = 1 / 3`) in overlap count 3 at
`cfl = 72 / 100`, `l = 19 / 100`: `normalMergeQuadCoeff = -11 / 22500 < 0` and `[0, 1]` exits. -/
theorem overlap3_origSRD_cfl_072_neg :
    let α := overlap3Alpha (19 / 100)
    let lam := overlap3Lam (19 / 100) (72 / 100)
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep overlap3Inflow lam α overlap3W origSRDOverlap3W Q
    normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (origSRDOverlap3W 1 0) =
        -11 / 22500 ∧
      normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (origSRDOverlap3W 1 0) < 0 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧ neighborhoodAvg overlap3M origSRDOverlap3W α U_hat 0 < 0 ∧
      neighborhoodAvg overlap3M origSRDOverlap3W α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam Q U_hat; have hp := origSRDOverlap3W_props
  have hcoeff : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5)
      (origSRDOverlap3W 1 0) = -11 / 22500 := by
    simp [α, lam, normalMergeQuadCoeff_apply, origSRDOverlap3W_apply]; norm_num
  have hV0 : 0 < weightedNeighborhoodVol overlap3M origSRDOverlap3W α 0 := by
    rw [weightedNeighborhoodVol_def, show overlap3M 0 = {0, 1} from by decide, Finset.sum_pair
      (by decide)]
    simp [origSRDOverlap3W_apply, α, overlap3Alpha_apply]; norm_num
  have hwit := overlap3_zero_neg_witness (by simp [α, overlap3Alpha_apply])
    (by simp [α, overlap3Alpha_apply]; norm_num) hV0 hp.1 hp.2.1 (fun m hm ↦ hp.2.2 m 0 hm)
    (by rw [hcoeff]; norm_num)
  exact ⟨hcoeff, by rw [hcoeff]; norm_num, hwit.1, hwit.2.1, hwit.2.2⟩

end Overlap3

end Papers.arxiv_2308_16332
