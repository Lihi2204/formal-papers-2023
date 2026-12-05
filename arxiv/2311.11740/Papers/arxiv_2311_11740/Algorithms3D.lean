module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.Bitmap3DGlobal
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Incremental Vertex-Contribution Algorithms (Algorithms 3 & 4, Parallel & Low-Memory 3D)

This module formalizes the 3D incremental filtration algorithms from Section 2.2 and the Appendix
of Laky and Zavala (`arXiv:2311.11740`):

- Algorithm 4 (`alg:fill_data_3D`, `main.tex:942-972`): exact 8-voxel neighborhood fill
  (`fillData3D`) with sentinel `M + 1`, proved equivalent to sublevel thresholding
  (`fillData3D_le_iff`).
- Algorithm 3 (`alg:3D_contributions_serial`, `main.tex:901-940`): single-pass birth/death
  histogram computation using `Tuple.sort` (`argsort`) and the Table 2 $f_{\mathrm{adj}}$
  threshold cascade (`stagePattern3D`), proved exact for every filtration level $c \le M$ even
  with arbitrary voxel-intensity ties (`serialCount3D_eq_patternCount3D`,
  `serialBackCalcQ0_3D_eq_patternCount3D`, and exact curve recovery for 26-C EC, surface area,
  volume, and 3D perimeter).
- Formalization note witness (`alg3D_three_voxel_branch_discrepancy`): proves that the literal
  3-voxel branch in Algorithm 3 (`main.tex:926-928`, comparing `adjacency[0]` against
  `1 + √2 + √3` and `√3`) always returns `q3_0` and misclassifies `q3_1` and `q3_2`, whereas
  evaluating `adjacency[1]` with thresholds `1 + √2 + √3` and `3√2` is exact.
- Parallel 3D equivalence (`parallelIn3D_eq_serial`, `parallelOut3D_eq_serial`), Section 2.3
  low-memory streaming equivalence (`fillData3DLowMem_eq`), and 8-bit 3D storage bounds
  (`42 * (M + 2)` entries; `10794` entries / `43176` bytes for `M = 255`, `main.tex:340`).

Concrete non-degenerate 2D and 3D filtration witnesses live in `Witnesses.lean`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## Algorithm 4: 3D Neighborhood Data Fill (`alg:fill_data_3D`) -/

/-- Exact transcription of Algorithm 4 (`alg:fill_data_3D`, `main.tex:947-970`): populates all 8
local entries `data[0..7]` using independent `IF` guards with sentinel `M + 1` outside
`[0, h) × [0, w) × [0, d)`, matching the binary corner map `cornerOfFin8`. -/
def fillData3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) : Fin 8 → ℕ
  | ⟨0, _⟩ =>
      if hi : 0 < v.1.val then
        if hj : 0 < v.2.1.val then
          if hk : 0 < v.2.2.val then
            field ⟨v.1.val - 1, by omega⟩ ⟨v.2.1.val - 1, by omega⟩ ⟨v.2.2.val - 1, by omega⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨1, _⟩ =>
      if hi : v.1.val < h then
        if hj : 0 < v.2.1.val then
          if hk : 0 < v.2.2.val then
            field ⟨v.1.val, hi⟩ ⟨v.2.1.val - 1, by omega⟩ ⟨v.2.2.val - 1, by omega⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨2, _⟩ =>
      if hi : 0 < v.1.val then
        if hj : v.2.1.val < w then
          if hk : 0 < v.2.2.val then
            field ⟨v.1.val - 1, by omega⟩ ⟨v.2.1.val, hj⟩ ⟨v.2.2.val - 1, by omega⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨3, _⟩ =>
      if hi : v.1.val < h then
        if hj : v.2.1.val < w then
          if hk : 0 < v.2.2.val then
            field ⟨v.1.val, hi⟩ ⟨v.2.1.val, hj⟩ ⟨v.2.2.val - 1, by omega⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨4, _⟩ =>
      if hi : 0 < v.1.val then
        if hj : 0 < v.2.1.val then
          if hk : v.2.2.val < d then
            field ⟨v.1.val - 1, by omega⟩ ⟨v.2.1.val - 1, by omega⟩ ⟨v.2.2.val, hk⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨5, _⟩ =>
      if hi : v.1.val < h then
        if hj : 0 < v.2.1.val then
          if hk : v.2.2.val < d then
            field ⟨v.1.val, hi⟩ ⟨v.2.1.val - 1, by omega⟩ ⟨v.2.2.val, hk⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨6, _⟩ =>
      if hi : 0 < v.1.val then
        if hj : v.2.1.val < w then
          if hk : v.2.2.val < d then
            field ⟨v.1.val - 1, by omega⟩ ⟨v.2.1.val, hj⟩ ⟨v.2.2.val, hk⟩
          else M + 1
        else M + 1
      else M + 1
  | ⟨7, _⟩ =>
      if hi : v.1.val < h then
        if hj : v.2.1.val < w then
          if hk : v.2.2.val < d then
            field ⟨v.1.val, hi⟩ ⟨v.2.1.val, hj⟩ ⟨v.2.2.val, hk⟩
          else M + 1
        else M + 1
      else M + 1

/-- Algorithm 4 exactness: for any threshold `c ≤ M`, `decide (fillData3D field M v q ≤ c)` equals
the exact binary sublevel neighborhood at corner `cornerOfFin8 q`. -/
theorem fillData3D_le_iff {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) (q : Fin 8) {c : ℕ} (hc : c ≤ M) :
    decide (fillData3D field M v q ≤ c) =
      (vertexNeighborhood3D (sublevelBinary3D field c) v).cell (cornerOfFin8 q) := by
  rw [vertexNeighborhood3D_cell]
  have hnotM : ¬(M + 1 ≤ c) := by omega
  have hcv0 : ∀ k : Fin 8, (cornerOfFin8 k 0).val = match k with
      | 0 | 2 | 4 | 6 => 0 | _ => 1 := fun k ↦ by
    fin_cases k <;> rw [(cornerOfFin8_val _).1] <;> decide
  have hcv1 : ∀ k : Fin 8, (cornerOfFin8 k 1).val = match k with
      | 0 | 1 | 4 | 5 => 0 | _ => 1 := fun k ↦ by
    fin_cases k <;> rw [(cornerOfFin8_val _).2.1] <;> decide
  have hcv2 : ∀ k : Fin 8, (cornerOfFin8 k 2).val = match k with
      | 0 | 1 | 2 | 3 => 0 | _ => 1 := fun k ↦ by
    fin_cases k <;> rw [(cornerOfFin8_val _).2.2] <;> decide
  rw [hcv0 q, hcv1 q, hcv2 q]
  fin_cases q <;> dsimp [fillData3D] <;> simp only [Nat.cast_zero, Nat.cast_one] <;>
    split_ifs with hi hj hk
  all_goals
    first
    | (have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 0) = (v.2.1.val - 1 : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 0) = (v.2.2.val - 1 : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ (by omega) (by omega) (by omega),
         sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 0) = (v.2.1.val - 1 : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 0) = (v.2.2.val - 1 : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ hi (by omega) (by omega), sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 1) = (v.2.1.val : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 0) = (v.2.2.val - 1 : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ (by omega) hj (by omega), sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 1) = (v.2.1.val : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 0) = (v.2.2.val - 1 : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ hi hj (by omega), sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 0) = (v.2.1.val - 1 : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 1) = (v.2.2.val : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ (by omega) (by omega) hk, sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 0) = (v.2.1.val - 1 : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 1) = (v.2.2.val : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ hi (by omega) hk, sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 1) = (v.2.1.val : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 1) = (v.2.2.val : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ (by omega) hj hk, sublevelBinary3D_apply])
    | (have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
       have hc' : ((v.2.1.val : ℤ) - 1 + 1) = (v.2.1.val : ℕ) := by omega
       have hz : ((v.2.2.val : ℤ) - 1 + 1) = (v.2.2.val : ℕ) := by omega
       rw [hr, hc', hz, sampleField3D_of_lt _ hi hj hk, sublevelBinary3D_apply])
    | (rw [sampleField3D_of_out_of_bounds _ (by omega)]; simp [hnotM])

/-! ## Algorithm 3 Threshold Cascade, Discrepancy Witness, and Exactness -/

/-- Set of the first `r` cube corners in the sorted order `pos : Equiv.Perm (Fin 8)`. -/
def prefixSet (pos : Equiv.Perm (Fin 8)) (r : ℕ) : Finset (Fin 3 → Fin 2) :=
  (Finset.univ.filter fun j : Fin 8 ↦ j.val < r).image (fun j ↦ cornerOfFin8 (pos j))

/-- Set of the trailing empty cube corners `{pos j | r ≤ j}` in the sorted order `pos`. -/
def suffixSet (pos : Equiv.Perm (Fin 8)) (r : ℕ) : Finset (Fin 3 → Fin 2) :=
  (Finset.univ.filter fun j : Fin 8 ↦ r ≤ j.val).image (fun j ↦ cornerOfFin8 (pos j))

private theorem prefixSet_card (pos : Equiv.Perm (Fin 8)) {r : ℕ} (hr : r ≤ 8) :
    (prefixSet pos r).card = r := by
  rw [prefixSet, Finset.card_image_of_injective]
  · have hbij : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj; simp_all
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn; simp only [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
    rw [hbij, Finset.card_range]
  · intro j₁ j₂ h
    exact pos.injective (fin8EquivCorner.injective (by simpa [fin8EquivCorner_apply] using h))

private theorem prefixSet_compl_eq_suffixSet (pos : Equiv.Perm (Fin 8)) (r : ℕ) :
    (prefixSet pos r)ᶜ = suffixSet pos r := by
  ext x
  simp only [Finset.mem_compl, prefixSet, suffixSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  let j0 : Fin 8 := pos.symm (fin8EquivCorner.symm x)
  have hj0 : cornerOfFin8 (pos j0) = x := by
    simp only [j0, Equiv.apply_symm_apply, ← fin8EquivCorner_apply]
  constructor
  · intro hnot
    refine ⟨j0, ?_, hj0⟩
    by_contra hlt
    exact hnot ⟨j0, by omega, hj0⟩
  · rintro ⟨j, hj, rfl⟩ ⟨j', hj', heq⟩
    have hjj : j' = j :=
      pos.injective (fin8EquivCorner.injective (by simpa [fin8EquivCorner_apply] using heq))
    omega

/-- Repaired Algorithm 3 (`alg:3D_contributions_serial`, `main.tex:916-935`) stage classifier:
for stage `r : Fin 8` (corresponding to `r.val + 1` active voxels), selects the exact Table 2
`Pattern3D` class using the strict `fAdj` threshold cascade on `prefixSet pos 2..4` (for 2–4
active voxels) and `suffixSet pos 5..6` (for 5–6 active voxels). -/
noncomputable def stagePattern3D (pos : Equiv.Perm (Fin 8)) (r : Fin 8) : Pattern3D :=
  match r with
  | ⟨0, _⟩ => .q1
  | ⟨1, _⟩ =>
      let adj0 := fAdj (prefixSet pos 2)
      let _ : Decidable (adj0 < Real.sqrt 2) := Classical.propDecidable _
      let _ : Decidable (adj0 < Real.sqrt 3) := Classical.propDecidable _
      if adj0 < Real.sqrt 2 then .q2_0
      else if adj0 < Real.sqrt 3 then .q2_1
      else .q2_2
  | ⟨2, _⟩ =>
      let adj1 := fAdj (prefixSet pos 3)
      let _ : Decidable (adj1 < 1 + Real.sqrt 2 + Real.sqrt 3) := Classical.propDecidable _
      let _ : Decidable (adj1 < 3 * Real.sqrt 2) := Classical.propDecidable _
      if adj1 < 1 + Real.sqrt 2 + Real.sqrt 3 then .q3_0
      else if adj1 < 3 * Real.sqrt 2 then .q3_1
      else .q3_2
  | ⟨3, _⟩ =>
      let adj2 := fAdj (prefixSet pos 4)
      let _ : Decidable (adj2 < 3 + 3 * Real.sqrt 2) := Classical.propDecidable _
      let _ : Decidable (adj2 < 3 + 2 * Real.sqrt 2 + Real.sqrt 3) := Classical.propDecidable _
      let _ : Decidable (adj2 < 2 + 3 * Real.sqrt 2 + Real.sqrt 3) := Classical.propDecidable _
      let _ : Decidable (adj2 < 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) := Classical.propDecidable _
      let _ : Decidable (adj2 < 6 * Real.sqrt 2) := Classical.propDecidable _
      if adj2 < 3 + 3 * Real.sqrt 2 then .q4_0
      else if adj2 < 3 + 2 * Real.sqrt 2 + Real.sqrt 3 then .q4_1
      else if adj2 < 2 + 3 * Real.sqrt 2 + Real.sqrt 3 then .q4_2
      else if adj2 < 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 then .q4_3
      else if adj2 < 6 * Real.sqrt 2 then .q4_4
      else .q4_5
  | ⟨4, _⟩ =>
      let adjE1 := fAdj (suffixSet pos 5)
      let _ : Decidable (adjE1 < 1 + Real.sqrt 2 + Real.sqrt 3) := Classical.propDecidable _
      let _ : Decidable (adjE1 < 3 * Real.sqrt 2) := Classical.propDecidable _
      if adjE1 < 1 + Real.sqrt 2 + Real.sqrt 3 then .q5_0
      else if adjE1 < 3 * Real.sqrt 2 then .q5_1
      else .q5_2
  | ⟨5, _⟩ =>
      let adjE0 := fAdj (suffixSet pos 6)
      let _ : Decidable (adjE0 < Real.sqrt 2) := Classical.propDecidable _
      let _ : Decidable (adjE0 < Real.sqrt 3) := Classical.propDecidable _
      if adjE0 < Real.sqrt 2 then .q6_0
      else if adjE0 < Real.sqrt 3 then .q6_1
      else .q6_2
  | ⟨6, _⟩ => .q7
  | ⟨7, _⟩ => .q8

/-- Literal transcription of Algorithm 3's 3-voxel branch (`main.tex:926-932`), which mistakenly
compares `adjacency[0]` (`fAdj (prefixSet pos 2)`) against `1 + √2 + √3` and `√3`. -/
noncomputable def classify3VoxelLiteral (pos : Equiv.Perm (Fin 8)) : Pattern3D :=
  let adj0 := fAdj (prefixSet pos 2)
  let _ : Decidable (adj0 < 1 + Real.sqrt 2 + Real.sqrt 3) := Classical.propDecidable _
  let _ : Decidable (adj0 < Real.sqrt 3) := Classical.propDecidable _
  if adj0 < 1 + Real.sqrt 2 + Real.sqrt 3 then .q3_0
  else if adj0 < Real.sqrt 3 then .q3_1
  else .q3_2

/-- Every stage `r` outputs a `Pattern3D` whose `voxelCount` is `r.val + 1`. -/
theorem stagePattern3D_voxelCount (pos : Equiv.Perm (Fin 8)) (r : Fin 8) :
    (stagePattern3D pos r).voxelCount = r.val + 1 := by
  fin_cases r <;> dsimp only [stagePattern3D] <;> (try split_ifs) <;> rfl

private theorem voxelCount_val (p : Pattern3D) :
    p.voxelCount = match p with
      | .q0 => 0 | .q1 => 1 | .q2_0 | .q2_1 | .q2_2 => 2 | .q3_0 | .q3_1 | .q3_2 => 3
      | .q4_0 | .q4_1 | .q4_2 | .q4_3 | .q4_4 | .q4_5 => 4 | .q5_0 | .q5_1 | .q5_2 => 5
      | .q6_0 | .q6_1 | .q6_2 => 6 | .q7 => 7 | .q8 => 8 := by
  cases p <;> rfl

private theorem table2FAdj_val (p : Pattern3D) :
    table2FAdj p = match p with
      | .q0 | .q1 | .q7 | .q8 => 0
      | .q2_0 | .q6_0 => 1 | .q2_1 | .q6_1 => Real.sqrt 2 | .q2_2 | .q6_2 => Real.sqrt 3
      | .q3_0 | .q5_0 => 2 + Real.sqrt 2
      | .q3_1 | .q5_1 => 1 + Real.sqrt 2 + Real.sqrt 3
      | .q3_2 | .q5_2 => 3 * Real.sqrt 2
      | .q4_0 => 4 + 2 * Real.sqrt 2 | .q4_1 => 3 + 3 * Real.sqrt 2
      | .q4_2 => 3 + 2 * Real.sqrt 2 + Real.sqrt 3
      | .q4_3 => 2 + 3 * Real.sqrt 2 + Real.sqrt 3
      | .q4_4 => 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3
      | .q4_5 => 6 * Real.sqrt 2 := by
  cases p <;> rfl

/-- Core classification theorem for Algorithm 3: whenever `activeSet3D N = prefixSet pos (r + 1)`,
the threshold cascade `stagePattern3D pos r` returns `classify3D N` exactly. -/
theorem stagePattern3D_eq_classify3D (pos : Equiv.Perm (Fin 8)) (r : Fin 8)
    (N : Neighborhood3D) (hact : activeSet3D N = prefixSet pos (r.val + 1)) :
    stagePattern3D pos r = classify3D N := by
  have hcard : (activeSet3D N).card = r.val + 1 := by
    rw [hact]; exact prefixSet_card pos (by omega)
  have hvox : (classify3D N).voxelCount = r.val + 1 := by
    rw [← activeSet3D_card_eq_voxelCount, hcard]
  have hsep := table2FAdj_strict_separation
  rcases hsep with ⟨⟨h20, h21⟩, ⟨h30, h31⟩, ⟨h40, h41, h42, h43, h44⟩⟩
  simp only [table2FAdj_val] at h20 h21 h30 h31 h40 h41 h42 h43 h44
  fin_cases r
  · dsimp at hvox
    cases hp : classify3D N <;> rw [hp] at hvox <;> simp [voxelCount_val] at hvox
    rfl
  · dsimp at hact hcard hvox
    have hf : fAdj (prefixSet pos 2) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_le_four N (by omega), hact]
    cases hp : classify3D N <;> rw [hp] at hvox hf <;> simp [voxelCount_val] at hvox <;>
      simp only [table2FAdj_val] at hf <;>
      simp only [stagePattern3D, hf]
    · simp [h20]
    · simp [h21]
    · simp [show ¬Real.sqrt 3 < Real.sqrt 2 by linarith]
  · dsimp at hact hcard hvox
    have hf : fAdj (prefixSet pos 3) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_le_four N (by omega), hact]
    cases hp : classify3D N <;> rw [hp] at hvox hf <;> simp [voxelCount_val] at hvox <;>
      simp only [table2FAdj_val] at hf <;>
      simp only [stagePattern3D, hf]
    · simp [h30]
    · simp [h31]
    · simp [show ¬(3 * Real.sqrt 2 < 1 + Real.sqrt 2 + Real.sqrt 3) by linarith]
  · dsimp at hact hcard hvox
    have hf : fAdj (prefixSet pos 4) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_le_four N (by omega), hact]
    cases hp : classify3D N <;> rw [hp] at hvox hf <;> simp [voxelCount_val] at hvox <;>
      simp only [table2FAdj_val] at hf <;>
      simp only [stagePattern3D, hf]
    · simp [h40]
    · simp [h41]
    · simp [show ¬(3 + 2 * Real.sqrt 2 + Real.sqrt 3 < 3 + 3 * Real.sqrt 2) by linarith, h42]
    · simp [show ¬(2 + 3 * Real.sqrt 2 + Real.sqrt 3 < 3 + 3 * Real.sqrt 2) by linarith,
        show ¬(2 + 3 * Real.sqrt 2 + Real.sqrt 3 < 3 + 2 * Real.sqrt 2 + Real.sqrt 3) by linarith,
        h43]
    · simp [show ¬(2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 < 3 + 3 * Real.sqrt 2) by linarith,
        show ¬(2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 < 3 + 2 * Real.sqrt 2 + Real.sqrt 3) by
          linarith,
        show ¬(2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 < 2 + 3 * Real.sqrt 2 + Real.sqrt 3) by
          linarith,
        h44]
    · simp [show ¬(6 * Real.sqrt 2 < 3 + 3 * Real.sqrt 2) by linarith,
        show ¬(6 * Real.sqrt 2 < 3 + 2 * Real.sqrt 2 + Real.sqrt 3) by linarith,
        show ¬(6 * Real.sqrt 2 < 2 + 3 * Real.sqrt 2 + Real.sqrt 3) by linarith,
        show ¬(6 * Real.sqrt 2 < 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) by linarith]
  · dsimp at hact hcard hvox
    have hf : fAdj (suffixSet pos 5) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_gt_four N (by omega), hact,
        prefixSet_compl_eq_suffixSet]
    cases hp : classify3D N <;> rw [hp] at hvox hf <;> simp [voxelCount_val] at hvox <;>
      simp only [table2FAdj_val] at hf <;>
      simp only [stagePattern3D, hf]
    · simp [h30]
    · simp [h31]
    · simp [show ¬(3 * Real.sqrt 2 < 1 + Real.sqrt 2 + Real.sqrt 3) by linarith]
  · dsimp at hact hcard hvox
    have hf : fAdj (suffixSet pos 6) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_gt_four N (by omega), hact,
        prefixSet_compl_eq_suffixSet]
    cases hp : classify3D N <;> rw [hp] at hvox hf <;> simp [voxelCount_val] at hvox <;>
      simp only [table2FAdj_val] at hf <;>
      simp only [stagePattern3D, hf]
    · simp [h20]
    · simp [h21]
    · simp [show ¬Real.sqrt 3 < Real.sqrt 2 by linarith]
  · dsimp at hvox
    cases hp : classify3D N <;> rw [hp] at hvox <;> simp [voxelCount_val] at hvox
    rfl
  · dsimp at hvox
    cases hp : classify3D N <;> rw [hp] at hvox <;> simp [voxelCount_val] at hvox
    rfl

/-- Verified discrepancy in Algorithm 3 (`main.tex:926-928`):
(1) For EVERY permutation `pos : Equiv.Perm (Fin 8)`, `adjacency[0] = fAdj (prefixSet pos 2)` is
at most `√3 < 1 + √2 + √3`, so the literal 3-voxel branch `classify3VoxelLiteral pos` ALWAYS
returns `q3_0` (making the `ELSIF` and `ELSE` branches unreachable).
(2) Concrete permutations for `q3_1` (`[0, 1, 6]`) and `q3_2` (`[0, 3, 5]`) are misclassified as
`q3_0` by `classify3VoxelLiteral`, whereas the repaired `stagePattern3D pos 2` classifies both
correctly. -/
theorem alg3D_three_voxel_branch_discrepancy :
    (∀ pos : Equiv.Perm (Fin 8), classify3VoxelLiteral pos = .q3_0) ∧
    (∃ pos₁ pos₂ : Equiv.Perm (Fin 8),
      stagePattern3D pos₁ 2 = .q3_1 ∧ classify3VoxelLiteral pos₁ = .q3_0 ∧
      stagePattern3D pos₂ 2 = .q3_2 ∧ classify3VoxelLiteral pos₂ = .q3_0) := by
  have huniv : ∀ pos : Equiv.Perm (Fin 8), classify3VoxelLiteral pos = .q3_0 := by
    intro pos
    let N : Neighborhood3D := ⟨fun x ↦ decide (x ∈ prefixSet pos 2)⟩
    have hact : activeSet3D N = prefixSet pos 2 := by
      ext x; simp [N, mem_activeSet3D_iff]
    have hcard : (activeSet3D N).card = 2 := by
      rw [hact]; exact prefixSet_card pos (by omega)
    have hvox : (classify3D N).voxelCount = 2 := by
      rw [← activeSet3D_card_eq_voxelCount, hcard]
    have hf : fAdj (prefixSet pos 2) = table2FAdj (classify3D N) := by
      rw [← effectiveFAdj_eq_table2, effectiveFAdj_of_le_four N (by omega), hact]
    have hsep := table2FAdj_strict_separation
    have hlt : fAdj (prefixSet pos 2) < 1 + Real.sqrt 2 + Real.sqrt 3 := by
      rw [hf]
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h20 : (1 : ℝ) < Real.sqrt 2 := hsep.1.1
      have h21 : Real.sqrt 2 < Real.sqrt 3 := hsep.1.2
      cases hp : classify3D N <;> rw [hp] at hvox <;> simp [voxelCount_val] at hvox <;>
        simp only [table2FAdj_val] <;> linarith
    dsimp only [classify3VoxelLiteral]
    simp only [hlt, ↓reduceIte]
  refine ⟨huniv, ?_⟩
  let pos₁ : Equiv.Perm (Fin 8) := Equiv.swap 2 6
  let pos₂ : Equiv.Perm (Fin 8) := Equiv.swap 1 3 * Equiv.swap 2 5
  refine ⟨pos₁, pos₂, ?_, huniv pos₁, ?_, huniv pos₂⟩
  · have hact₁ : activeSet3D Pattern3D.q3_1.rep = prefixSet pos₁ 3 := by
      ext x
      have hx : x = cornerOfFin8 (fin8OfCorner x) := by
        rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
      rw [hx]
      generalize fin8OfCorner x = k
      simp only [mem_activeSet3D_iff, prefixSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hinj : ∀ j : Fin 8, cornerOfFin8 (pos₁ j) = cornerOfFin8 k ↔ pos₁ j = k := fun j ↦
        ⟨fun h ↦ fin8EquivCorner.injective (by simpa [fin8EquivCorner_apply] using h),
         fun h ↦ congrArg cornerOfFin8 h⟩
      simp_rw [hinj]
      fin_cases k <;> decide
    rw [stagePattern3D_eq_classify3D pos₁ 2 Pattern3D.q3_1.rep hact₁, classify3D_rep]
  · have hact₂ : activeSet3D Pattern3D.q3_2.rep = prefixSet pos₂ 3 := by
      ext x
      have hx : x = cornerOfFin8 (fin8OfCorner x) := by
        rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
      rw [hx]
      generalize fin8OfCorner x = k
      simp only [mem_activeSet3D_iff, prefixSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hinj : ∀ j : Fin 8, cornerOfFin8 (pos₂ j) = cornerOfFin8 k ↔ pos₂ j = k := fun j ↦
        ⟨fun h ↦ fin8EquivCorner.injective (by simpa [fin8EquivCorner_apply] using h),
         fun h ↦ congrArg cornerOfFin8 h⟩
      simp_rw [hinj]
      fin_cases k <;> decide
    rw [stagePattern3D_eq_classify3D pos₂ 2 Pattern3D.q3_2.rep hact₂, classify3D_rep]

/-! ## Single-Vertex Birth/Death Increments and Algorithm 3 Exactness -/

/-- Single-vertex birth increment `q_{p,in}[t]` in Algorithm 3 (`alg:3D_contributions_serial`). -/
noncomputable def vertexIn3D (data : Fin 8 → ℕ) (p : Pattern3D) (t : ℕ) : ℕ :=
  let pos := Tuple.sort data
  ∑ r : Fin 8, if stagePattern3D pos r = p ∧ data (pos r) = t then 1 else 0

/-- Single-vertex death increment `q_{p,out}[t]` in Algorithm 3 (`alg:3D_contributions_serial`). -/
noncomputable def vertexOut3D (data : Fin 8 → ℕ) (p : Pattern3D) (t : ℕ) : ℕ :=
  let pos := Tuple.sort data
  ∑ r : Fin 7,
    if stagePattern3D pos ⟨r.val, by omega⟩ = p ∧ data (pos ⟨r.val + 1, by omega⟩) = t then
      1 else 0

/-- Binary 3D neighborhood induced by thresholding `data : Fin 8 → ℕ` at level `c`. -/
def nbhdOfData3D (data : Fin 8 → ℕ) (c : ℕ) : Neighborhood3D where
  cell x := decide (data (fin8OfCorner x) ≤ c)

private theorem sum_birth_death_eq3 {a b c : ℕ} (hab : a ≤ b) :
    (∑ t ∈ Finset.range (c + 1),
      ((if a = t then (1 : ℤ) else 0) - (if b = t then (1 : ℤ) else 0))) =
    if a ≤ c ∧ c < b then 1 else 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ t ∈ Finset.range (c + 1), if a = t then (1 : ℤ) else 0) =
      if a ≤ c then 1 else 0 := by
    by_cases ha : a ≤ c
    · have hmem : a ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq, hmem, ha]
    · have hmem : a ∉ Finset.range (c + 1) := by simp; omega
      simp [Finset.sum_ite_eq, hmem, ha]
  have h2 : (∑ t ∈ Finset.range (c + 1), if b = t then (1 : ℤ) else 0) =
      if b ≤ c then 1 else 0 := by
    by_cases hb : b ≤ c
    · have hmem : b ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq, hmem, hb]
    · have hmem : b ∉ Finset.range (c + 1) := by simp; omega
      simp [Finset.sum_ite_eq, hmem, hb]
  rw [h1, h2]
  split_ifs <;> omega

/-- Exact single-vertex 3D telescoping theorem (handles arbitrary voxel-intensity ties):
for every non-empty pattern `p ≠ .q0` and threshold `c`, the cumulative net increment
`∑ t ≤ c, (vertexIn3D data p t - vertexOut3D data p t)` equals `1` iff
`classify3D (nbhdOfData3D data c) = p`, and `0` otherwise. -/
theorem sum_vertexNet3D_eq_indicator (data : Fin 8 → ℕ) {p : Pattern3D} (hp : p ≠ .q0) (c : ℕ) :
    (∑ t ∈ Finset.range (c + 1), ((vertexIn3D data p t : ℤ) - (vertexOut3D data p t : ℤ))) =
      if classify3D (nbhdOfData3D data c) = p then 1 else 0 := by
  set pos := Tuple.sort data
  set s : Fin 8 → ℕ := fun k ↦ data (pos k)
  have hmono : Monotone s := Tuple.monotone_sort data
  have hvpos : 1 ≤ p.voxelCount ∧ p.voxelCount ≤ 8 := by
    cases p <;> first | exact absurd rfl hp | decide
  let r0 : Fin 8 := ⟨p.voxelCount - 1, by omega⟩
  have hr0_val : r0.val + 1 = p.voxelCount := by dsimp [r0]; omega
  -- Collapse `vertexIn3D` to the unique stage `r0`.
  have hIn : ∀ t : ℕ, vertexIn3D data p t =
      if stagePattern3D pos r0 = p ∧ s r0 = t then 1 else 0 := by
    intro t
    rw [vertexIn3D]
    rw [Finset.sum_eq_single r0]
    · intro r _ hne
      have hnot : stagePattern3D pos r ≠ p := by
        intro heq
        have hv := stagePattern3D_voxelCount pos r
        rw [heq] at hv
        exact hne (Fin.ext (by omega))
      simp [pos, hnot]
    · intro hmem; exact absurd (Finset.mem_univ r0) hmem
  -- Determine `activeSet3D (nbhdOfData3D data c)` when `s r ≤ c` and (if `r < 7`) `c < s (r+1)`.
  have hact_eq : ∀ (r : Fin 8),
      (s r ≤ c ∧ (∀ hlt : r.val < 7, c < s ⟨r.val + 1, by omega⟩)) →
      activeSet3D (nbhdOfData3D data c) = prefixSet pos (r.val + 1) := by
    intro r ⟨hle, hgt⟩
    ext x
    simp only [mem_activeSet3D_iff, nbhdOfData3D, decide_eq_true_eq, prefixSet, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    let j0 : Fin 8 := pos.symm (fin8OfCorner x)
    have hj0_eq : cornerOfFin8 (pos j0) = x := by
      simp only [j0, Equiv.apply_symm_apply]
      rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
    have hdata_eq : data (fin8OfCorner x) = s j0 := by simp [s, j0]
    rw [hdata_eq]
    constructor
    · intro hle'
      refine ⟨j0, ?_, hj0_eq⟩
      by_contra hge
      have hlt7 : r.val < 7 := by omega
      have hr1 : (⟨r.val + 1, by omega⟩ : Fin 8) ≤ j0 := by
        change r.val + 1 ≤ j0.val; omega
      have hstep := hmono hr1
      have hstrict := hgt hlt7
      omega
    · rintro ⟨j, hj, hcx⟩
      have hjj : j = j0 := by
        have hk : pos j = fin8OfCorner x := by
          rw [← fin8EquivCorner_symm_apply]
          exact fin8EquivCorner.injective (by
            rw [fin8EquivCorner_apply, fin8EquivCorner.apply_symm_apply]; exact hcx)
        exact pos.injective (by simp [j0, hk])
      rw [← hjj]
      have hle_r : j ≤ r := by change j.val ≤ r.val; omega
      exact le_trans (hmono hle_r) hle
  -- Characterize when `(activeSet3D (nbhdOfData3D data c)).card = r.val + 1`.
  have hcard_iff : ∀ (r : Fin 8),
      (activeSet3D (nbhdOfData3D data c)).card = r.val + 1 ↔
        (s r ≤ c ∧ ∀ hlt : r.val < 7, c < s ⟨r.val + 1, by omega⟩) := by
    intro r
    constructor
    · intro hcard
      have hcnt :
          (Finset.univ.filter fun j : Fin 8 ↦ s j ≤ c).card = r.val + 1 := by
        rw [← hcard]
        refine Finset.card_bij (fun j _ ↦ cornerOfFin8 (pos j)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [mem_activeSet3D_iff, nbhdOfData3D, decide_eq_true_eq]
          have hfin : fin8OfCorner (cornerOfFin8 (pos j)) = pos j := by
            rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply,
              fin8EquivCorner.symm_apply_apply]
          rw [hfin]; exact hj
        · intro j₁ _ j₂ _ h
          exact pos.injective (fin8EquivCorner.injective (by simpa [fin8EquivCorner_apply] using h))
        · intro x hx
          simp only [mem_activeSet3D_iff, nbhdOfData3D, decide_eq_true_eq] at hx
          refine ⟨pos.symm (fin8OfCorner x), ?_, ?_⟩
          · simp [s, hx]
          · simp only [Equiv.apply_symm_apply]
            rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply,
              fin8EquivCorner.apply_symm_apply]
      constructor
      · by_contra hnot
        have hsub : (Finset.univ.filter fun j : Fin 8 ↦ s j ≤ c) ⊆
            Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge
          have : r ≤ j := by change r.val ≤ j.val; omega
          have := hmono this
          omega
        have hle_c := Finset.card_le_card hsub
        have hr_card : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val).card = r.val := by
          have hbij : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val).card =
              (Finset.range r.val).card := by
            refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
            · intro j hj; simp_all
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn; simp only [Finset.mem_range] at hn
              refine ⟨⟨n, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hn
          rw [hbij, Finset.card_range]
        omega
      · intro hlt
        by_contra hnot
        have hsup : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val + 2) ⊆
            Finset.univ.filter fun j : Fin 8 ↦ s j ≤ c := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hjle : j ≤ ⟨r.val + 1, by omega⟩ := by change j.val ≤ r.val + 1; omega
          have := hmono hjle
          omega
        have hle_c := Finset.card_le_card hsup
        have hr2_card : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val + 2).card =
            r.val + 2 := by
          have hbij : (Finset.univ.filter fun j : Fin 8 ↦ j.val < r.val + 2).card =
              (Finset.range (r.val + 2)).card := by
            refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
            · intro j hj; simp_all
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn; simp only [Finset.mem_range] at hn
              refine ⟨⟨n, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hn
          rw [hbij, Finset.card_range]
        omega
    · intro hcond
      rw [hact_eq r hcond]
      exact prefixSet_card pos (by omega)
  -- Split into `r0.val < 7` (`p ≠ .q8`) and `r0.val = 7` (`p = .q8`).
  by_cases hlt7 : r0.val < 7
  · let r0' : Fin 7 := ⟨r0.val, hlt7⟩
    have hOut : ∀ t : ℕ, vertexOut3D data p t =
        if stagePattern3D pos r0 = p ∧ s ⟨r0.val + 1, by omega⟩ = t then 1 else 0 := by
      intro t
      rw [vertexOut3D]
      rw [Finset.sum_eq_single r0']
      · intro r _ hne
        have hnot : stagePattern3D pos ⟨r.val, by omega⟩ ≠ p := by
          intro heq
          have hv := stagePattern3D_voxelCount pos ⟨r.val, by omega⟩
          rw [heq] at hv
          have hrval : r.val = r0'.val := by dsimp [r0']; dsimp at hv; omega
          exact hne (Fin.ext hrval)
        simp [pos, hnot]
      · intro hmem; exact absurd (Finset.mem_univ r0') hmem
    by_cases hstg : stagePattern3D pos r0 = p
    · have hle_step : s r0 ≤ s ⟨r0.val + 1, by omega⟩ :=
        hmono (by change r0.val ≤ r0.val + 1; omega)
      have hsum :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn3D data p t : ℤ) - (vertexOut3D data p t : ℤ))) =
          if s r0 ≤ c ∧ c < s ⟨r0.val + 1, by omega⟩ then 1 else 0 := by
        rw [← sum_birth_death_eq3 (c := c) hle_step]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hIn t, hOut t]
        simp [hstg]
      rw [hsum]
      have hiff :
          (s r0 ≤ c ∧ c < s ⟨r0.val + 1, by omega⟩) ↔ classify3D (nbhdOfData3D data c) = p := by
        constructor
        · rintro ⟨h1, h2⟩
          have hcond : s r0 ≤ c ∧ ∀ _ : r0.val < 7, c < s ⟨r0.val + 1, by omega⟩ :=
            ⟨h1, fun _ ↦ h2⟩
          rw [← stagePattern3D_eq_classify3D pos r0 _ (hact_eq r0 hcond), hstg]
        · intro hcls
          have hcard : (activeSet3D (nbhdOfData3D data c)).card = r0.val + 1 := by
            rw [activeSet3D_card_eq_voxelCount, hcls, hr0_val]
          have hcond := (hcard_iff r0).mp hcard
          exact ⟨hcond.1, hcond.2 hlt7⟩
      simp only [hiff]
    · have hsum :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn3D data p t : ℤ) - (vertexOut3D data p t : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [hIn t, hOut t]
        simp [hstg]
      rw [hsum]
      have hne : classify3D (nbhdOfData3D data c) ≠ p := by
        intro hcls
        have hcard : (activeSet3D (nbhdOfData3D data c)).card = r0.val + 1 := by
          rw [activeSet3D_card_eq_voxelCount, hcls, hr0_val]
        have hcond := (hcard_iff r0).mp hcard
        have heq := stagePattern3D_eq_classify3D pos r0 _ (hact_eq r0 hcond)
        rw [hcls] at heq
        exact hstg heq
      simp [hne]
  · -- Case `r0.val = 7`, i.e., `p = .q8`.
    have hp8 : p = .q8 := by
      cases p <;> simp [r0, voxelCount_val] at hlt7 ⊢
    subst hp8
    have hr7 : r0 = 7 := by ext; rfl
    have hOut : ∀ t : ℕ, vertexOut3D data .q8 t = 0 := by
      intro t
      rw [vertexOut3D]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : stagePattern3D pos ⟨r.val, by omega⟩ ≠ .q8 := by
        intro heq
        have hv := stagePattern3D_voxelCount pos ⟨r.val, by omega⟩
        rw [heq, voxelCount_val] at hv
        dsimp at hv
        omega
      simp [pos, hnot]
    have hstg : stagePattern3D pos 7 = .q8 := rfl
    have hsum :
        (∑ t ∈ Finset.range (c + 1),
          ((vertexIn3D data .q8 t : ℤ) - (vertexOut3D data .q8 t : ℤ))) =
        if s 7 ≤ c then 1 else 0 := by
      have hrew :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn3D data .q8 t : ℤ) - (vertexOut3D data .q8 t : ℤ))) =
          ∑ t ∈ Finset.range (c + 1), if s 7 = t then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hIn t, hOut t, hr7, hstg]
        simp
      rw [hrew]
      by_cases h7 : s 7 ≤ c
      · have hmem : s 7 ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
        simp [Finset.sum_ite_eq, hmem, h7]
      · have hmem : s 7 ∉ Finset.range (c + 1) := by simp; omega
        simp [Finset.sum_ite_eq, hmem, h7]
    rw [hsum]
    have hiff : s 7 ≤ c ↔ classify3D (nbhdOfData3D data c) = .q8 := by
      constructor
      · intro h7
        have hcond : s 7 ≤ c ∧ ∀ hlt : (7 : Fin 8).val < 7, c < s ⟨(7 : Fin 8).val + 1, by omega⟩ :=
          ⟨h7, fun hlt ↦ absurd hlt (by decide)⟩
        rw [← stagePattern3D_eq_classify3D pos 7 _ (hact_eq 7 hcond), hstg]
      · intro hcls
        have hcard : (activeSet3D (nbhdOfData3D data c)).card = (7 : Fin 8).val + 1 := by
          rw [activeSet3D_card_eq_voxelCount, hcls]; rfl
        exact ((hcard_iff 7).mp hcard).1
    simp only [hiff]

/-! ## Serial Algorithm 3, Curve Recovery, Parallel & Low-Memory 3D, and Storage Bounds -/

/-- Serial Algorithm 3 (`alg:3D_contributions_serial`) birth histogram `q_{p,in}[t]` over all
$(h + 1)(w + 1)(d + 1)$ grid vertices. -/
noncomputable def serialIn3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), vertexIn3D (fillData3D field M v) p t

/-- Serial Algorithm 3 (`alg:3D_contributions_serial`) death histogram `q_{p,out}[t]` over all
$(h + 1)(w + 1)(d + 1)$ grid vertices. -/
noncomputable def serialOut3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), vertexOut3D (fillData3D field M v) p t

/-- Cumulative count of 3D pattern `p` at threshold `c` reconstructed by prefix summation from
Algorithm 3's histograms. -/
noncomputable def serialCount3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (p : Pattern3D) (c : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (c + 1), ((serialIn3D field M p t : ℤ) - (serialOut3D field M p t : ℤ))

/-- Back-calculated empty-pattern count `q0` at threshold `c` (`main.tex:340`). -/
noncomputable def serialBackCalcQ0_3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (c : ℕ) : ℤ :=
  ((h + 1) * (w + 1) * (d + 1) : ℤ) -
    ∑ p ∈ Finset.univ.erase Pattern3D.q0, serialCount3D field M p c

/-- Main correctness theorem for Algorithm 3 (`alg:3D_contributions_serial`):
for any 3D integer field, any maximum filtration level `M`, any `c ≤ M`, and every non-empty
pattern `p ≠ .q0`, the single-pass prefix sum `serialCount3D field M p c` equals the exact
sublevel pattern count `patternCount3D (sublevelBinary3D field c) p` (even with arbitrary ties).
-/
theorem serialCount3D_eq_patternCount3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    {p : Pattern3D} (hp : p ≠ .q0) {c : ℕ} (hc : c ≤ M) :
    serialCount3D field M p c = (patternCount3D (sublevelBinary3D field c) p : ℤ) := by
  rw [serialCount3D, patternCount3D_eq_sum]
  simp only [serialIn3D, serialOut3D, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_vertexNet3D_eq_indicator (fillData3D field M v) hp c]
  have hnbhd : nbhdOfData3D (fillData3D field M v) c =
      vertexNeighborhood3D (sublevelBinary3D field c) v := by
    ext x
    have hx := fillData3D_le_iff field M v (fin8OfCorner x) hc
    have hback : cornerOfFin8 (fin8OfCorner x) = x := by
      rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
    rw [hback] at hx
    exact hx
  rw [hnbhd]
  split_ifs <;> norm_num

/-- Exact back-calculation of the empty 3D pattern count `q0` from the 21 non-empty counts
(`main.tex:340`). -/
theorem serialBackCalcQ0_3D_eq_patternCount3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ)
    (M : ℕ) {c : ℕ} (hc : c ≤ M) :
    serialBackCalcQ0_3D field M c = (patternCount3D (sublevelBinary3D field c) .q0 : ℤ) := by
  rw [serialBackCalcQ0_3D]
  have hsum :
      (∑ p ∈ Finset.univ.erase Pattern3D.q0, serialCount3D field M p c) =
      ∑ p ∈ Finset.univ.erase Pattern3D.q0,
        (patternCount3D (sublevelBinary3D field c) p : ℤ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact serialCount3D_eq_patternCount3D field M (Finset.ne_of_mem_erase hp) hc
  rw [hsum]
  have htot := sum_patternCount3D_eq_total_vertices (sublevelBinary3D field c)
  have htot_z : (∑ p : Pattern3D, (patternCount3D (sublevelBinary3D field c) p : ℤ)) =
      ((h + 1) * (w + 1) * (d + 1) : ℤ) := by
    exact_mod_cast htot
  rw [← htot_z, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Pattern3D.q0)]
  ring

/-- Reconstruct any 3D descriptor curve (26-C EC, surface area, volume, perimeter) from Algorithm 3
by dotting with its Table 2 weight vector. -/
noncomputable def descriptorCurve3D {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (wt : Pattern3D → ℚ) (c : ℕ) : ℚ :=
  ∑ p : Pattern3D, (serialCount3D field M p c : ℚ) * wt p

private theorem descriptorCurve3D_eq_weighted {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ)
    (M : ℕ) (wt : Pattern3D → ℚ) (hq0 : wt .q0 = 0) {c : ℕ} (hc : c ≤ M) :
    descriptorCurve3D field M wt c =
      ∑ p : Pattern3D, (patternCount3D (sublevelBinary3D field c) p : ℚ) * wt p := by
  rw [descriptorCurve3D]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p = .q0
  · subst hp; simp [hq0]
  · rw [serialCount3D_eq_patternCount3D field M hp hc]
    norm_cast

/-- Algorithm 3 recovers the exact 26-connected Euler characteristic curve at every `c ≤ M`. -/
theorem serialEC26Curve_eq {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve3D field M table2EC c = ((sublevelComplex3D field c).eulerChar : ℚ) := by
  rw [descriptorCurve3D_eq_weighted field M table2EC table2_q0_zero.2.2.2.2.1 hc,
    ← eulerChar26C_eq_weighted_sum, sublevelComplex3D_eq]

/-- Algorithm 3 recovers the exact 3D boundary surface area curve (using repaired `table2Area`)
at every `c ≤ M`. -/
theorem serialSurfaceAreaCurve3D_eq {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve3D field M table2Area c = (surfaceArea3D (sublevelBinary3D field c) : ℚ) := by
  rw [descriptorCurve3D_eq_weighted field M table2Area table2_q0_zero.2.2.2.2.2.2.1 hc,
    ← surfaceArea3D_eq_weighted_sum]

/-- Algorithm 3 recovers the exact 3D volume curve at every `c ≤ M`. -/
theorem serialVolumeCurve3D_eq {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve3D field M table2Volume c = (volume3D (sublevelBinary3D field c) : ℚ) := by
  rw [descriptorCurve3D_eq_weighted field M table2Volume table2_q0_zero.2.2.2.2.2.2.2 hc,
    ← volume3D_eq_weighted_sum]

/-- Algorithm 3 recovers the exact 3D perimeter (boundary dihedral crease) curve at every
`c ≤ M`. -/
theorem serialPerimeterCurve3D_eq {h w d : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve3D field M table2Perimeter c =
      (perimeter3D (sublevelBinary3D field c) : ℚ) := by
  rw [descriptorCurve3D_eq_weighted field M table2Perimeter table2_q0_zero.2.2.2.2.2.1 hc,
    ← perimeter3D_eq_weighted_sum]

/-- Per-thread 3D birth histogram for parallel Algorithm 3 (`main.tex:340, 902`). -/
noncomputable def threadIn3D {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (tid : Fin nThreads) (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v ↦ assign v = tid), vertexIn3D (fillData3D field M v) p t

/-- Per-thread 3D death histogram for parallel Algorithm 3. -/
noncomputable def threadOut3D {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (tid : Fin nThreads) (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v ↦ assign v = tid), vertexOut3D (fillData3D field M v) p t

/-- Reduced parallel 3D birth histogram. -/
noncomputable def parallelIn3D {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ tid : Fin nThreads, threadIn3D field M assign tid p t

/-- Reduced parallel 3D death histogram. -/
noncomputable def parallelOut3D {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (p : Pattern3D) (t : ℕ) : ℕ :=
  ∑ tid : Fin nThreads, threadOut3D field M assign tid p t

/-- Parallel 3D execution produces bit-for-bit identical birth histograms to serial Algorithm 3
under any vertex-to-thread assignment (`main.tex:340, 902`). -/
theorem parallelIn3D_eq_serial {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (p : Pattern3D) (t : ℕ) :
    parallelIn3D field M assign p t = serialIn3D field M p t := by
  rw [parallelIn3D, serialIn3D]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Parallel 3D execution produces bit-for-bit identical death histograms to serial Algorithm 3
under any vertex-to-thread assignment. -/
theorem parallelOut3D_eq_serial {h w d nThreads : ℕ} (field : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) → Fin nThreads)
    (p : Pattern3D) (t : ℕ) :
    parallelOut3D field M assign p t = serialOut3D field M p t := by
  rw [parallelOut3D, serialOut3D]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Low-memory streaming 3D fill (Section 2.2/2.3, `main.tex:387-391`): reads at most 8 individual
voxel positions via an external reader `readCell`. -/
def fillData3DLowMem {h w d : ℕ} (readCell : Fin h → Fin w → Fin d → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) : Fin 8 → ℕ :=
  fillData3D readCell M v

/-- Low-memory 3D streaming yields the exact same neighborhood values whenever `readCell` agrees
pointwise with the in-memory 3D `field`. -/
theorem fillData3DLowMem_eq {h w d : ℕ} (field readCell : Fin h → Fin w → Fin d → ℕ)
    (hread : ∀ i j k, readCell i j k = field i j k) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1)) :
    fillData3DLowMem readCell M v = fillData3D field M v := by
  have hfun : readCell = field := funext fun i ↦ funext fun j ↦ funext fun k ↦ hread i j k
  rw [fillData3DLowMem, hfun]

/-- Number of entries in the 3D vertex-contribution array (21 non-empty types × 2 in/out columns ×
`(M + 2)` filtration bins, `main.tex:340`). -/
def arrayEntries3D (M : ℕ) : ℕ := 42 * (M + 2)

/-- Storage size in bytes for 32-bit integer entries (`4` bytes each) on an 8-bit 3D field
(`M = 255`): `10794` entries and `43176` bytes (`main.tex:340`). -/
theorem storage_8bit_3D : arrayEntries3D 255 = 10794 ∧ 4 * arrayEntries3D 255 = 43176 := by
  decide

end Papers.arxiv_2311_11740
