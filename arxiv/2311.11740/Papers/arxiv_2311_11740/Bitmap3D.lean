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

public import Papers.arxiv_2311_11740.CubicalComplex
public import Papers.arxiv_2311_11740.OctahedralOrbits3D

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Bitmap Local Vertex Contributions and Table 2 Verification

This module formalizes the local 3D vertex contribution definitions, $O_h$-invariance, and exact
Table 2 (`tab:3D_bitmap_contributions`, `main.tex:340-381`) verification from Section 2.2 of Laky
and Zavala (`arXiv:2311.11740`):

- Genuine local fractional 3D cell contributions on $2 \times 2 \times 2$ vertex neighborhoods
  (`localV3D`, `localE3D`, `localF3D`, `localVox3D`, `localEC3D`, `localArea3D`, `localVolume3D`,
  `localPerimeter3D`), proved invariant under the full octahedral group $O_h$ (`OctahedralGroup`).
- Exact verification of every column of Table 2 (`table2V`, `table2E`, `table2F`, `table2Vox`,
  `table2EC`, `table2Perimeter`, `table2Area`, `table2Volume`) across all 22 symmetry classes.
- Proof of the exact local face-incidence parity identity
  $4 \cdot \mathrm{Area} + 2 \cdot (4 \cdot F_{\mathrm{int}}) = 3 \cdot |\mathcal{V}|$ and the
  verified Table 2 Row 10 (`q4_1`, `main.tex:361`) area discrepancy
  (`table2_row10_area_discrepancy`): showing the true surface area contribution is `3/2 = 1.5`,
  whereas `main.tex:361` lists `1.75`, and proving no even-voxel configuration has area `7/4`.

Global summation and weighted-sum decomposition theorems live in `Bitmap3DGlobal.lean`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## Cube Slice Coordinates and Genuine Local 3D Cell Contributions -/

/-- Corner of the unit 3-cube `{0, 1}³` with coordinate `a` fixed to `s` and the remaining two
coordinates (in increasing index order) set to `(u, v)`. -/
@[expose] def sliceCorner (a : Fin 3) (s u v : Fin 2) : Fin 3 → Fin 2 :=
  match a with
  | ⟨0, _⟩ => fun i ↦ match i with | ⟨0, _⟩ => s | ⟨1, _⟩ => u | ⟨2, _⟩ => v
  | ⟨1, _⟩ => fun i ↦ match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => s | ⟨2, _⟩ => v
  | ⟨2, _⟩ => fun i ↦ match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v | ⟨2, _⟩ => s

/-- Local 26-connected vertex contribution: `1` if any of the 8 surrounding voxels is active,
else `0`. -/
@[expose] def localV3D (N : Neighborhood3D) : ℚ :=
  if (activeSet3D N).Nonempty then 1 else 0

/-- Local half-edge contribution: each of the 6 incident axis half-edges `(a, s)` contributes `1/2`
if at least one of its 4 incident voxels is active. -/
@[expose] def localE3D (N : Neighborhood3D) : ℚ :=
  (∑ a : Fin 3, ∑ s : Fin 2,
    if N.cell (sliceCorner a s 0 0) || N.cell (sliceCorner a s 0 1) ||
       N.cell (sliceCorner a s 1 0) || N.cell (sliceCorner a s 1 1) then
      (1 : ℚ)
    else 0) / 2

/-- Local quarter-face contribution: each of the 12 incident coordinate quarter-faces `(a, u, v)`
contributes `1/4` if at least one of its 2 incident voxels is active. -/
@[expose] def localF3D (N : Neighborhood3D) : ℚ :=
  (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
    if N.cell (sliceCorner a 0 u v) || N.cell (sliceCorner a 1 u v) then (1 : ℚ) else 0) / 4

/-- Local eighth-voxel contribution: each active voxel contributes `1/8`. -/
@[expose] def localVox3D (N : Neighborhood3D) : ℚ :=
  ((activeSet3D N).card : ℚ) / 8

/-- Local 26-connected Euler characteristic contribution $V - E + F - \mathrm{Vox}$. -/
@[expose] def localEC3D (N : Neighborhood3D) : ℚ :=
  localV3D N - localE3D N + localF3D N - localVox3D N

/-- Local boundary surface area contribution: each of the 12 incident quarter-faces contributes
`1/4` when it separates an active voxel from an inactive voxel. -/
@[expose] def localArea3D (N : Neighborhood3D) : ℚ :=
  (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
    if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then (1 : ℚ) else 0) / 4

/-- Local interior quarter-face contribution: each quarter-face shared by two active voxels
contributes `1/4`. -/
@[expose] def localInteriorF3D (N : Neighborhood3D) : ℚ :=
  (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
    if N.cell (sliceCorner a 0 u v) && N.cell (sliceCorner a 1 u v) then (1 : ℚ) else 0) / 4

/-- Local volume contribution, equal to `localVox3D N`. -/
@[expose] def localVolume3D (N : Neighborhood3D) : ℚ :=
  localVox3D N

/-- Local 3D perimeter (boundary dihedral crease length) contribution: each of the 6 incident
axis half-edges contributes half of its $2 \times 2$ cross-sectional `sliceCreaseMultiplicity`. -/
@[expose] def localPerimeter3D (N : Neighborhood3D) : ℚ :=
  (∑ a : Fin 3, ∑ s : Fin 2,
    (sliceCreaseMultiplicity
      (N.cell (sliceCorner a s 0 0)) (N.cell (sliceCorner a s 0 1))
      (N.cell (sliceCorner a s 1 0)) (N.cell (sliceCorner a s 1 1)) : ℚ)) / 2

theorem sliceCorner_zero_0 (s u v : Fin 2) : sliceCorner 0 s u v 0 = s := by rfl
theorem sliceCorner_zero_1 (s u v : Fin 2) : sliceCorner 0 s u v 1 = u := by rfl
theorem sliceCorner_zero_2 (s u v : Fin 2) : sliceCorner 0 s u v 2 = v := by rfl
theorem sliceCorner_one_0 (s u v : Fin 2) : sliceCorner 1 s u v 0 = u := by rfl
theorem sliceCorner_one_1 (s u v : Fin 2) : sliceCorner 1 s u v 1 = s := by rfl
theorem sliceCorner_one_2 (s u v : Fin 2) : sliceCorner 1 s u v 2 = v := by rfl
theorem sliceCorner_two_0 (s u v : Fin 2) : sliceCorner 2 s u v 0 = u := by rfl
theorem sliceCorner_two_1 (s u v : Fin 2) : sliceCorner 2 s u v 1 = v := by rfl
theorem sliceCorner_two_2 (s u v : Fin 2) : sliceCorner 2 s u v 2 = s := by rfl

/-- Semantic characterization of `localV3D` as an existence indicator over cube corners. -/
theorem localV3D_eq_ite_exists (N : Neighborhood3D) :
    localV3D N = if ∃ x : Fin 3 → Fin 2, N.cell x = true then 1 else 0 := by
  rw [localV3D]
  simp only [Finset.Nonempty, mem_activeSet3D_iff]

/-- Axis-expanded half-edge sum for `localE3D`. -/
theorem localE3D_eq_sum_axes (N : Neighborhood3D) :
    localE3D N =
      ((∑ s : Fin 2,
          if N.cell (sliceCorner 0 s 0 0) || N.cell (sliceCorner 0 s 0 1) ||
             N.cell (sliceCorner 0 s 1 0) || N.cell (sliceCorner 0 s 1 1) then
            (1 : ℚ) else 0) +
       (∑ s : Fin 2,
          if N.cell (sliceCorner 1 s 0 0) || N.cell (sliceCorner 1 s 0 1) ||
             N.cell (sliceCorner 1 s 1 0) || N.cell (sliceCorner 1 s 1 1) then
            (1 : ℚ) else 0) +
       (∑ s : Fin 2,
          if N.cell (sliceCorner 2 s 0 0) || N.cell (sliceCorner 2 s 0 1) ||
             N.cell (sliceCorner 2 s 1 0) || N.cell (sliceCorner 2 s 1 1) then
            (1 : ℚ) else 0)) / 2 := by
  rw [localE3D, Fin.sum_univ_three]

/-- Axis-expanded half-edge sum for `localPerimeter3D`. -/
theorem localPerimeter3D_eq_sum_axes (N : Neighborhood3D) :
    localPerimeter3D N =
      ((∑ s : Fin 2, (sliceCreaseMultiplicity
          (N.cell (sliceCorner 0 s 0 0)) (N.cell (sliceCorner 0 s 0 1))
          (N.cell (sliceCorner 0 s 1 0)) (N.cell (sliceCorner 0 s 1 1)) : ℚ)) +
       (∑ s : Fin 2, (sliceCreaseMultiplicity
          (N.cell (sliceCorner 1 s 0 0)) (N.cell (sliceCorner 1 s 0 1))
          (N.cell (sliceCorner 1 s 1 0)) (N.cell (sliceCorner 1 s 1 1)) : ℚ)) +
       (∑ s : Fin 2, (sliceCreaseMultiplicity
          (N.cell (sliceCorner 2 s 0 0)) (N.cell (sliceCorner 2 s 0 1))
          (N.cell (sliceCorner 2 s 1 0)) (N.cell (sliceCorner 2 s 1 1)) : ℚ))) / 2 := by
  rw [localPerimeter3D, Fin.sum_univ_three]

/-- Axis-expanded quarter-face sum for `localF3D`. -/
theorem localF3D_eq_sum_axes (N : Neighborhood3D) :
    localF3D N =
      ((∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 0 0 u v) || N.cell (sliceCorner 0 1 u v) then (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 1 0 u v) || N.cell (sliceCorner 1 1 u v) then (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 2 0 u v) || N.cell (sliceCorner 2 1 u v) then (1 : ℚ) else 0)) /
        4 := by
  rw [localF3D, Fin.sum_univ_three]

/-- Axis-expanded boundary quarter-face sum for `localArea3D`. -/
theorem localArea3D_eq_sum_axes (N : Neighborhood3D) :
    localArea3D N =
      ((∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 0 0 u v) ≠ N.cell (sliceCorner 0 1 u v) then (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 1 0 u v) ≠ N.cell (sliceCorner 1 1 u v) then (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ v : Fin 2,
          if N.cell (sliceCorner 2 0 u v) ≠ N.cell (sliceCorner 2 1 u v) then (1 : ℚ) else 0)) /
        4 := by
  rw [localArea3D, Fin.sum_univ_three]

/-- Integral quarter-face scaling identity for `localArea3D`. -/
theorem four_mul_localArea3D_eq_nat_sum (N : Neighborhood3D) :
    4 * localArea3D N =
      ((∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then (1 : ℕ) else 0 : ℕ) :
        ℚ) := by
  rw [localArea3D]
  have hcast :
      ((∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then (1 : ℕ) else 0 : ℕ) :
        ℚ) =
      ∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then (1 : ℚ) else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> norm_num
  rw [hcast]
  ring

/-- Indicator-sum formula for `localVox3D`. -/
theorem localVox3D_eq_sum_indicator (N : Neighborhood3D) :
    localVox3D N =
      (∑ x : Fin 3 → Fin 2, if N.cell x = true then (1 : ℚ) else 0) / 8 := by
  rw [localVox3D]
  congr 1
  have hc : (activeSet3D N).card =
      (Finset.univ.filter fun x : Fin 3 → Fin 2 ↦ N.cell x = true).card := by
    congr 1; ext x; simp [mem_activeSet3D_iff]
  rw [hc]
  simp

/-- Alternating-sum formula for `localEC3D`. -/
theorem localEC3D_eq_alternating (N : Neighborhood3D) :
    localEC3D N = localV3D N - localE3D N + localF3D N - localVox3D N := by rfl

/-! ## Exact Face-Incidence Parity Identity -/

/-- Exact integer count of boundary quarter-faces around a 3D vertex neighborhood. -/
private def bdryQuarterFaceCount (N : Neighborhood3D) : ℕ :=
  ∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
    if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then 1 else 0

/-- Exact integer count of interior quarter-faces around a 3D vertex neighborhood. -/
private def intQuarterFaceCount (N : Neighborhood3D) : ℕ :=
  ∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
    if N.cell (sliceCorner a 0 u v) && N.cell (sliceCorner a 1 u v) then 1 else 0

/-- For every fixed axis `a : Fin 3`, summing a function over all 8 pairs `(s, u, v) ∈ {0,1}³`
at `sliceCorner a s u v` equals summing over all 8 cube corners `Fin 3 → Fin 2`. -/
private theorem sum_sliceCorner_eq_sum_univ {M : Type*} [AddCommMonoid M]
    (a : Fin 3) (f : (Fin 3 → Fin 2) → M) :
    (∑ u : Fin 2, ∑ v : Fin 2, (f (sliceCorner a 0 u v) + f (sliceCorner a 1 u v))) =
      ∑ x : Fin 3 → Fin 2, f x := by
  have hswap :
      (∑ u : Fin 2, ∑ v : Fin 2, (f (sliceCorner a 0 u v) + f (sliceCorner a 1 u v))) =
      ∑ t : Fin 2 × Fin 2 × Fin 2, f (sliceCorner a t.1 t.2.1 t.2.2) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ac_rfl
  rw [hswap]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    match a with
    | ⟨0, _⟩ =>
      { toFun := fun ⟨s, u, v⟩ ↦ sliceCorner 0 s u v
        invFun := fun x ↦ (x 0, x 1, x 2)
        left_inv := fun ⟨s, u, v⟩ ↦ rfl
        right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
    | ⟨1, _⟩ =>
      { toFun := fun ⟨s, u, v⟩ ↦ sliceCorner 1 s u v
        invFun := fun x ↦ (x 1, x 0, x 2)
        left_inv := fun ⟨s, u, v⟩ ↦ rfl
        right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
    | ⟨2, _⟩ =>
      { toFun := fun ⟨s, u, v⟩ ↦ sliceCorner 2 s u v
        invFun := fun x ↦ (x 2, x 0, x 1)
        left_inv := fun ⟨s, u, v⟩ ↦ rfl
        right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
  have he : ∀ t : Fin 2 × Fin 2 × Fin 2, e t = sliceCorner a t.1 t.2.1 t.2.2 := by
    intro ⟨s, u, v⟩
    fin_cases a <;> rfl
  simp_rw [← he]
  exact Equiv.sum_comp e f

/-- Exact natural-number face-incidence identity on every 3D neighborhood:
`bdryQuarterFaceCount N + 2 * intQuarterFaceCount N = 3 * (activeSet3D N).card`. -/
private theorem bdryQuarterFaceCount_add_two_mul_int (N : Neighborhood3D) :
    bdryQuarterFaceCount N + 2 * intQuarterFaceCount N = 3 * (activeSet3D N).card := by
  rw [bdryQuarterFaceCount, intQuarterFaceCount, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpt : ∀ (a : Fin 3) (u v : Fin 2),
      (if N.cell (sliceCorner a 0 u v) ≠ N.cell (sliceCorner a 1 u v) then 1 else 0) +
      2 * (if N.cell (sliceCorner a 0 u v) && N.cell (sliceCorner a 1 u v) then 1 else 0) =
      (if N.cell (sliceCorner a 0 u v) = true then 1 else 0) +
      (if N.cell (sliceCorner a 1 u v) = true then 1 else 0) := by
    intro a u v
    cases N.cell (sliceCorner a 0 u v) <;> cases N.cell (sliceCorner a 1 u v) <;> decide
  simp_rw [hpt]
  have hinner : ∀ a : Fin 3,
      (∑ u : Fin 2, ∑ v : Fin 2,
        ((if N.cell (sliceCorner a 0 u v) = true then 1 else 0) +
         (if N.cell (sliceCorner a 1 u v) = true then 1 else 0))) =
      (activeSet3D N).card := by
    intro a
    rw [sum_sliceCorner_eq_sum_univ a (fun x ↦ if N.cell x = true then 1 else 0)]
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [mem_activeSet3D_iff]
  simp_rw [hinner]
  simp

/-- Exact local face-incidence identity in `ℚ`:
$4 \cdot \mathrm{Area}(N) + 2 \cdot (4 \cdot F_{\mathrm{int}}(N)) = 3 \cdot |\mathcal{V}(N)|$. -/
theorem localArea3D_add_two_mul_interior (N : Neighborhood3D) :
    4 * localArea3D N + 2 * (4 * localInteriorF3D N) = 3 * ((activeSet3D N).card : ℚ) := by
  have hnat := bdryQuarterFaceCount_add_two_mul_int N
  have hcast : (bdryQuarterFaceCount N : ℚ) + 2 * (intQuarterFaceCount N : ℚ) =
      3 * ((activeSet3D N).card : ℚ) := by exact_mod_cast hnat
  have hA : 4 * localArea3D N = (bdryQuarterFaceCount N : ℚ) := by
    rw [localArea3D, bdryQuarterFaceCount]
    push_cast
    ring_nf
  have hI : 4 * localInteriorF3D N = (intQuarterFaceCount N : ℚ) := by
    rw [localInteriorF3D, intQuarterFaceCount]
    push_cast
    ring_nf
  rw [hA, hI]
  exact hcast

/-- Exact relation expressing local surface area in terms of local faces and active voxel count:
$4 \cdot \mathrm{Area}(N) = 2 \cdot (4 \cdot F(N)) - 3 \cdot |\mathcal{V}(N)|$. -/
theorem localArea3D_eq_two_mul_localF3D_sub (N : Neighborhood3D) :
    4 * localArea3D N = 2 * (4 * localF3D N) - 3 * ((activeSet3D N).card : ℚ) := by
  have hF : localF3D N = localArea3D N + localInteriorF3D N := by
    rw [localF3D, localArea3D, localInteriorF3D, ← add_div]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    cases N.cell (sliceCorner a 0 u v) <;> cases N.cell (sliceCorner a 1 u v) <;> norm_num
  have hpar := localArea3D_add_two_mul_interior N
  linarith

/-- Parity obstruction: whenever a 3D vertex neighborhood has 4 active voxels (in fact any even
number of active voxels), its boundary quarter-face count is even, so its local surface area
contribution is an integer multiple of `1/2` and can never equal `7/4 = 1.75`. -/
theorem localArea3D_ne_seven_fourths_of_even {N : Neighborhood3D}
    (heven : Even (activeSet3D N).card) : localArea3D N ≠ 7 / 4 := by
  intro h74
  have hA : (bdryQuarterFaceCount N : ℚ) = 7 := by
    have h4 : 4 * localArea3D N = 7 := by rw [h74]; norm_num
    have h4' : 4 * localArea3D N = (bdryQuarterFaceCount N : ℚ) := by
      rw [localArea3D, bdryQuarterFaceCount]
      push_cast
      ring_nf
    linarith
  have hnat7 : bdryQuarterFaceCount N = 7 := by exact_mod_cast hA
  have hpar := bdryQuarterFaceCount_add_two_mul_int N
  rcases heven with ⟨k, hk⟩
  omega

/-! ## $O_h$-Invariance of All Local 3D Cell Contributions -/

/-- `localV3D` is invariant under the full octahedral group $O_h$. -/
theorem localV3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localV3D (g • N) = localV3D N := by
  simp only [localV3D, activeSet3D_smul, Finset.map_nonempty]

/-- `localVox3D` is invariant under the full octahedral group $O_h$. -/
theorem localVox3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localVox3D (g • N) = localVox3D N := by
  simp only [localVox3D, activeSet3D_smul, Finset.card_map]

/-- Directed quarter-face embedding from `Fin 3 × Fin 2 × Fin 2 × Fin 2` into ordered pairs of
cube corners at Hamming distance 1. -/
private def mapQuarterFace (t : Fin 3 × Fin 2 × Fin 2 × Fin 2) : Fin 8 × Fin 8 :=
  (fin8OfCorner (sliceCorner t.1 t.2.2.2 t.2.1 t.2.2.1),
   fin8OfCorner (sliceCorner t.1 (1 - t.2.2.2) t.2.1 t.2.2.1))

private theorem mapQuarterFace_hamming (t : Fin 3 × Fin 2 × Fin 2 × Fin 2) :
    hammingDist3 (cornerOfFin8 (mapQuarterFace t).1) (cornerOfFin8 (mapQuarterFace t).2) = 1 := by
  revert t; decide

private theorem mapQuarterFace_injective : Function.Injective mapQuarterFace := by
  decide

private theorem mapQuarterFace_surjective (p : Fin 8 × Fin 8)
    (h : hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1) :
    ∃ t : Fin 3 × Fin 2 × Fin 2 × Fin 2, mapQuarterFace t = p := by
  revert p h; decide

/-- Any symmetric weight `φ : Bool → Bool → ℚ` summed over the 12 quarter-faces equals half its
sum over all 24 ordered cube-edge pairs at Hamming distance 1. -/
private theorem sum_quarterFaces_eq_half_hamming1 (N : Neighborhood3D) (φ : Bool → Bool → ℚ)
    (hsym : ∀ p q, φ p q = φ q p) :
    (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
      φ (N.cell (sliceCorner a 0 u v)) (N.cell (sliceCorner a 1 u v))) =
    (∑ p : Fin 8 × Fin 8,
      if hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1 then
        φ (N.cell (cornerOfFin8 p.1)) (N.cell (cornerOfFin8 p.2))
      else 0) / 2 := by
  have h2 :
      2 * (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        φ (N.cell (sliceCorner a 0 u v)) (N.cell (sliceCorner a 1 u v))) =
      ∑ t : Fin 3 × Fin 2 × Fin 2 × Fin 2,
        φ (N.cell (sliceCorner t.1 t.2.2.2 t.2.1 t.2.2.1))
          (N.cell (sliceCorner t.1 (1 - t.2.2.2) t.2.1 t.2.2.1)) := by
    rw [Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) - 0 = 1 := by decide
    have h11 : (1 : Fin 2) - 1 = 0 := by decide
    rw [h10, h11, hsym (N.cell (sliceCorner a 1 u v)) (N.cell (sliceCorner a 0 u v))]
    ring
  have hbij :
      (∑ t : Fin 3 × Fin 2 × Fin 2 × Fin 2,
        φ (N.cell (sliceCorner t.1 t.2.2.2 t.2.1 t.2.2.1))
          (N.cell (sliceCorner t.1 (1 - t.2.2.2) t.2.1 t.2.2.1))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦
          hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1),
        φ (N.cell (cornerOfFin8 p.1)) (N.cell (cornerOfFin8 p.2)) := by
    refine Finset.sum_bij (fun t _ ↦ mapQuarterFace t) ?_ ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mapQuarterFace_hamming t
    · intro t₁ _ t₂ _ h; exact mapQuarterFace_injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases mapQuarterFace_surjective p hp with ⟨t, rfl⟩
      exact ⟨t, Finset.mem_univ t, rfl⟩
    · intro t _
      dsimp only [mapQuarterFace]
      have h1 : cornerOfFin8 (fin8OfCorner (sliceCorner t.1 t.2.2.2 t.2.1 t.2.2.1)) =
          sliceCorner t.1 t.2.2.2 t.2.1 t.2.2.1 := by
        rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
      have h2' : cornerOfFin8 (fin8OfCorner (sliceCorner t.1 (1 - t.2.2.2) t.2.1 t.2.2.1)) =
          sliceCorner t.1 (1 - t.2.2.2) t.2.1 t.2.2.1 := by
        rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
      rw [h1, h2']
  rw [← Finset.sum_filter]
  rw [← hbij, ← h2]
  ring

/-- Any symmetric quarter-face sum is invariant under $O_h$. -/
private theorem sum_quarterFaces_smul (g : OctahedralGroup) (N : Neighborhood3D)
    (φ : Bool → Bool → ℚ) (hsym : ∀ p q, φ p q = φ q p) :
    (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
      φ ((g • N).cell (sliceCorner a 0 u v)) ((g • N).cell (sliceCorner a 1 u v))) =
    ∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
      φ (N.cell (sliceCorner a 0 u v)) (N.cell (sliceCorner a 1 u v)) := by
  rw [sum_quarterFaces_eq_half_hamming1 (g • N) φ hsym,
    sum_quarterFaces_eq_half_hamming1 N φ hsym]
  congr 1
  let e : Fin 8 ≃ Fin 8 :=
    (fin8EquivCorner.trans (actCubeEquiv g⁻¹)).trans fin8EquivCorner.symm
  have he : ∀ k : Fin 8, cornerOfFin8 (e k) = actCube g⁻¹ (cornerOfFin8 k) := by
    intro k
    rw [← fin8EquivCorner_apply]
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, actCubeEquiv_apply,
      fin8EquivCorner_apply]
  have hterm : ∀ p : Fin 8 × Fin 8,
      (if hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1 then
        φ ((g • N).cell (cornerOfFin8 p.1)) ((g • N).cell (cornerOfFin8 p.2))
      else 0) =
      (if hammingDist3 (cornerOfFin8 (e p.1)) (cornerOfFin8 (e p.2)) = 1 then
        φ (N.cell (cornerOfFin8 (e p.1))) (N.cell (cornerOfFin8 (e p.2)))
      else 0) := by
    intro p
    rw [he p.1, he p.2, hammingDist3_actCube, smul_cell, smul_cell]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.prodCongr e e)
    (fun p : Fin 8 × Fin 8 ↦
      if hammingDist3 (cornerOfFin8 p.1) (cornerOfFin8 p.2) = 1 then
        φ (N.cell (cornerOfFin8 p.1)) (N.cell (cornerOfFin8 p.2))
      else 0)

/-- `localF3D` is invariant under the full octahedral group $O_h$. -/
theorem localF3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localF3D (g • N) = localF3D N := by
  rw [localF3D, localF3D]
  congr 1
  exact sum_quarterFaces_smul g N (fun p q ↦ if p || q then 1 else 0)
    (fun p q ↦ by cases p <;> cases q <;> rfl)

/-- `localArea3D` is invariant under the full octahedral group $O_h$. -/
theorem localArea3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localArea3D (g • N) = localArea3D N := by
  rw [localArea3D, localArea3D]
  congr 1
  exact sum_quarterFaces_smul g N (fun p q ↦ if p ≠ q then 1 else 0)
    (fun p q ↦ by cases p <;> cases q <;> rfl)

/-- Active subset of the 4-voxel slice `{ x | x a = s }`. -/
private def sliceActiveSet (N : Neighborhood3D) (a : Fin 3) (s : Fin 2) : Finset (Fin 3 → Fin 2) :=
  (activeSet3D N).filter fun x ↦ x a = s

private theorem xorFin2_invol (b : Bool) (u : Fin 2) : xorFin2 b (xorFin2 b u) = u := by
  cases b <;> fin_cases u <;> decide

private theorem xorFin2_eq_iff (b : Bool) (u v : Fin 2) :
    xorFin2 b u = v ↔ u = xorFin2 b v := by
  cases b <;> fin_cases u <;> fin_cases v <;> decide

/-- Equivariance of `sliceActiveSet` under $O_h$. -/
private theorem sliceActiveSet_smul (g : OctahedralGroup) (N : Neighborhood3D) (a : Fin 3)
    (s : Fin 2) :
    sliceActiveSet (g • N) a s =
      (sliceActiveSet N (g.perm⁻¹ a) (xorFin2 (g.flips a) s)).map
        (actCubeEquiv g).toEmbedding := by
  ext x
  simp only [sliceActiveSet, Finset.mem_filter, Finset.mem_map, mem_activeSet3D_iff, smul_cell,
    Equiv.toEmbedding_apply, actCubeEquiv_apply]
  constructor
  · rintro ⟨hx, hxa⟩
    refine ⟨actCube g⁻¹ x, ⟨hx, ?_⟩, ?_⟩
    · have hback : actCube g (actCube g⁻¹ x) = x := by
        rw [← actCube_mul, mul_inv_cancel, actCube_one]
      have hcoord : xorFin2 (g.flips a) (actCube g⁻¹ x (g.perm⁻¹ a)) = s := by
        have := congrFun hback a
        simpa [actCube_apply] using this.trans hxa
      exact (xorFin2_eq_iff _ _ _).mp hcoord
    · rw [← actCube_mul, mul_inv_cancel, actCube_one]
  · rintro ⟨u, ⟨hu, hua⟩, rfl⟩
    have hinv : actCube g⁻¹ (actCube g u) = u := by
      rw [← actCube_mul, inv_mul_cancel, actCube_one]
    refine ⟨?_, ?_⟩
    · rw [hinv]; exact hu
    · change xorFin2 (g.flips a) (u (g.perm⁻¹ a)) = s
      rw [hua, xorFin2_invol]

/-- The 4-element `Finset` of corners in slice `{x | x a = s}` matches `sliceCorner a s`. -/
private theorem sliceActiveSet_eq_image (N : Neighborhood3D) (a : Fin 3) (s : Fin 2) :
    sliceActiveSet N a s =
      (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ N.cell (sliceCorner a s p.1 p.2) = true).image
        (fun p ↦ sliceCorner a s p.1 p.2) := by
  ext x
  simp only [sliceActiveSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    mem_activeSet3D_iff]
  constructor
  · rintro ⟨hx, hxa⟩
    fin_cases a
    · refine ⟨(x 1, x 2), ?_, ?_⟩
      · have heq : sliceCorner ⟨0, by omega⟩ s (x 1) (x 2) = x := by
          funext i; fin_cases i
          · exact hxa.symm
          · rfl
          · rfl
        dsimp only; rw [heq]; exact hx
      · funext i; fin_cases i
        · exact hxa.symm
        · rfl
        · rfl
    · refine ⟨(x 0, x 2), ?_, ?_⟩
      · have heq : sliceCorner ⟨1, by omega⟩ s (x 0) (x 2) = x := by
          funext i; fin_cases i
          · rfl
          · exact hxa.symm
          · rfl
        dsimp only; rw [heq]; exact hx
      · funext i; fin_cases i
        · rfl
        · exact hxa.symm
        · rfl
    · refine ⟨(x 0, x 1), ?_, ?_⟩
      · have heq : sliceCorner ⟨2, by omega⟩ s (x 0) (x 1) = x := by
          funext i; fin_cases i
          · rfl
          · rfl
          · exact hxa.symm
        dsimp only; rw [heq]; exact hx
      · funext i; fin_cases i
        · rfl
        · rfl
        · exact hxa.symm
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    refine ⟨huv, ?_⟩
    fin_cases a <;> rfl

/-- Characterization of half-edge activity via `sliceActiveSet`. -/
private theorem halfEdgeActive_iff_nonempty (N : Neighborhood3D) (a : Fin 3) (s : Fin 2) :
    (N.cell (sliceCorner a s 0 0) || N.cell (sliceCorner a s 0 1) ||
     N.cell (sliceCorner a s 1 0) || N.cell (sliceCorner a s 1 1)) = true ↔
      (sliceActiveSet N a s).Nonempty := by
  rw [sliceActiveSet_eq_image, Finset.image_nonempty]
  simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and, Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨(0, 0), h⟩
    · exact ⟨(0, 1), h⟩
    · exact ⟨(1, 0), h⟩
    · exact ⟨(1, 1), h⟩
  · rintro ⟨⟨u, v⟩, huv⟩
    fin_cases u <;> fin_cases v
    · exact Or.inl (Or.inl (Or.inl huv))
    · exact Or.inl (Or.inl (Or.inr huv))
    · exact Or.inl (Or.inr huv)
    · exact Or.inr huv

/-- Two corners of the same slice `{x | x a = s}` are at Hamming distance 2 iff both free
coordinates differ (i.e., they are diagonally opposite). -/
private theorem hammingDist3_sliceCorner_eq_two_iff (a : Fin 3) (s u₁ v₁ u₂ v₂ : Fin 2) :
    hammingDist3 (sliceCorner a s u₁ v₁) (sliceCorner a s u₂ v₂) = 2 ↔ u₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  fin_cases a <;> fin_cases s <;> fin_cases u₁ <;> fin_cases v₁ <;>
    fin_cases u₂ <;> fin_cases v₂ <;> decide

/-- Characterization of `sliceCreaseMultiplicity` purely via cardinality and existence of a
Hamming-2 pair inside `sliceActiveSet N a s`. -/
private theorem sliceCrease_eq_card_hasDiag (N : Neighborhood3D) (a : Fin 3) (s : Fin 2) :
    sliceCreaseMultiplicity
      (N.cell (sliceCorner a s 0 0)) (N.cell (sliceCorner a s 0 1))
      (N.cell (sliceCorner a s 1 0)) (N.cell (sliceCorner a s 1 1)) =
    if (sliceActiveSet N a s).card = 1 ∨ (sliceActiveSet N a s).card = 3 then 1
    else if (sliceActiveSet N a s).card = 2 ∧
        ∃ x ∈ sliceActiveSet N a s, ∃ y ∈ sliceActiveSet N a s, hammingDist3 x y = 2 then 2
    else 0 := by
  have hinj : Function.Injective (fun p : Fin 2 × Fin 2 ↦ sliceCorner a s p.1 p.2) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    fin_cases a
    · have h1 := congrFun h 1; have h2 := congrFun h 2; exact Prod.ext h1 h2
    · have h1 := congrFun h 0; have h2 := congrFun h 2; exact Prod.ext h1 h2
    · have h1 := congrFun h 0; have h2 := congrFun h 1; exact Prod.ext h1 h2
  have hcard :
      (sliceActiveSet N a s).card =
        (if N.cell (sliceCorner a s 0 0) then 1 else 0) +
        (if N.cell (sliceCorner a s 0 1) then 1 else 0) +
        (if N.cell (sliceCorner a s 1 0) then 1 else 0) +
        (if N.cell (sliceCorner a s 1 1) then 1 else 0) := by
    rw [sliceActiveSet_eq_image, Finset.card_image_of_injective _ hinj, Finset.card_filter,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hdiag :
      (∃ x ∈ sliceActiveSet N a s, ∃ y ∈ sliceActiveSet N a s, hammingDist3 x y = 2) ↔
      (N.cell (sliceCorner a s 0 0) = true ∧ N.cell (sliceCorner a s 1 1) = true) ∨
      (N.cell (sliceCorner a s 0 1) = true ∧ N.cell (sliceCorner a s 1 0) = true) := by
    rw [sliceActiveSet_eq_image]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨u₁, v₁⟩, h1, rfl⟩, _, ⟨⟨u₂, v₂⟩, h2, rfl⟩, hd⟩
      rw [hammingDist3_sliceCorner_eq_two_iff] at hd
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all
    · rintro (⟨h00, h11⟩ | ⟨h01, h10⟩)
      · exact ⟨sliceCorner a s 0 0, ⟨(0, 0), h00, rfl⟩, sliceCorner a s 1 1,
          ⟨(1, 1), h11, rfl⟩, (hammingDist3_sliceCorner_eq_two_iff a s 0 0 1 1).mpr (by decide)⟩
      · exact ⟨sliceCorner a s 0 1, ⟨(0, 1), h01, rfl⟩, sliceCorner a s 1 0,
          ⟨(1, 0), h10, rfl⟩, (hammingDist3_sliceCorner_eq_two_iff a s 0 1 1 0).mpr (by decide)⟩
  simp only [hcard, hdiag, sliceCreaseMultiplicity_spec]
  cases N.cell (sliceCorner a s 0 0) <;> cases N.cell (sliceCorner a s 0 1) <;>
    cases N.cell (sliceCorner a s 1 0) <;> cases N.cell (sliceCorner a s 1 1) <;> decide

/-- Bijection on the 6 axis half-edges induced by an octahedral symmetry `g`. -/
private def halfEdgeEquiv (g : OctahedralGroup) : (Fin 3 × Fin 2) ≃ (Fin 3 × Fin 2) where
  toFun p := (g.perm⁻¹ p.1, xorFin2 (g.flips p.1) p.2)
  invFun p := (g.perm p.1, xorFin2 (g.flips (g.perm p.1)) p.2)
  left_inv p := by
    ext
    · simp
    · simp [xorFin2_invol]
  right_inv p := by
    ext
    · simp
    · simp [xorFin2_invol]

/-- `localE3D` is invariant under the full octahedral group $O_h$. -/
theorem localE3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localE3D (g • N) = localE3D N := by
  rw [localE3D, localE3D]
  congr 1
  have hrew : ∀ M : Neighborhood3D,
      (∑ a : Fin 3, ∑ s : Fin 2,
        if M.cell (sliceCorner a s 0 0) || M.cell (sliceCorner a s 0 1) ||
           M.cell (sliceCorner a s 1 0) || M.cell (sliceCorner a s 1 1) then
          (1 : ℚ)
        else 0) =
      ∑ p : Fin 3 × Fin 2, if (sliceActiveSet M p.1 p.2).Nonempty then (1 : ℚ) else 0 := by
    intro M
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [halfEdgeActive_iff_nonempty]
  rw [hrew (g • N), hrew N]
  have hpt : ∀ p : Fin 3 × Fin 2,
      (if (sliceActiveSet (g • N) p.1 p.2).Nonempty then (1 : ℚ) else 0) =
      if (sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2).Nonempty then 1 else 0 := by
    intro p
    simp only [sliceActiveSet_smul, Finset.map_nonempty, halfEdgeEquiv, Equiv.coe_fn_mk]
    split_ifs <;> simp_all
  simp_rw [hpt]
  exact Equiv.sum_comp (halfEdgeEquiv g)
    (fun p : Fin 3 × Fin 2 ↦ if (sliceActiveSet N p.1 p.2).Nonempty then (1 : ℚ) else 0)

/-- `localPerimeter3D` is invariant under the full octahedral group $O_h$. -/
theorem localPerimeter3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localPerimeter3D (g • N) = localPerimeter3D N := by
  rw [localPerimeter3D, localPerimeter3D]
  congr 1
  have hrew : ∀ M : Neighborhood3D,
      (∑ a : Fin 3, ∑ s : Fin 2,
        (sliceCreaseMultiplicity
          (M.cell (sliceCorner a s 0 0)) (M.cell (sliceCorner a s 0 1))
          (M.cell (sliceCorner a s 1 0)) (M.cell (sliceCorner a s 1 1)) : ℚ)) =
      ∑ p : Fin 3 × Fin 2,
        ((if (sliceActiveSet M p.1 p.2).card = 1 ∨ (sliceActiveSet M p.1 p.2).card = 3 then 1
          else if (sliceActiveSet M p.1 p.2).card = 2 ∧
              ∃ x ∈ sliceActiveSet M p.1 p.2, ∃ y ∈ sliceActiveSet M p.1 p.2,
                hammingDist3 x y = 2 then 2
          else 0 : ℕ) : ℚ) := by
    intro M
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sliceCrease_eq_card_hasDiag]
  rw [hrew (g • N), hrew N]
  have hdiag_map : ∀ S : Finset (Fin 3 → Fin 2),
      (∃ x ∈ S.map (actCubeEquiv g).toEmbedding, ∃ y ∈ S.map (actCubeEquiv g).toEmbedding,
        hammingDist3 x y = 2) ↔
      (∃ x ∈ S, ∃ y ∈ S, hammingDist3 x y = 2) := by
    intro S
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, actCubeEquiv_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hd⟩
      rw [hammingDist3_actCube] at hd
      exact ⟨u, hu, v, hv, hd⟩
    · rintro ⟨u, hu, v, hv, hd⟩
      exact ⟨actCube g u, ⟨u, hu, rfl⟩, actCube g v, ⟨v, hv, rfl⟩, by
        rw [hammingDist3_actCube]; exact hd⟩
  have hpt : ∀ p : Fin 3 × Fin 2,
      ((if (sliceActiveSet (g • N) p.1 p.2).card = 1 ∨ (sliceActiveSet (g • N) p.1 p.2).card = 3
        then 1
        else if (sliceActiveSet (g • N) p.1 p.2).card = 2 ∧
            ∃ x ∈ sliceActiveSet (g • N) p.1 p.2, ∃ y ∈ sliceActiveSet (g • N) p.1 p.2,
              hammingDist3 x y = 2 then 2
        else 0 : ℕ) : ℚ) =
      ((if (sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2).card = 1 ∨
            (sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2).card = 3 then 1
        else if (sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2).card = 2 ∧
            ∃ x ∈ sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2,
              ∃ y ∈ sliceActiveSet N (halfEdgeEquiv g p).1 (halfEdgeEquiv g p).2,
                hammingDist3 x y = 2 then 2
        else 0 : ℕ) : ℚ) := by
    intro p
    simp only [sliceActiveSet_smul, Finset.card_map, hdiag_map, halfEdgeEquiv, Equiv.coe_fn_mk]
    congr 1
  simp_rw [hpt]
  exact Equiv.sum_comp (halfEdgeEquiv g)
    (fun p : Fin 3 × Fin 2 ↦
      ((if (sliceActiveSet N p.1 p.2).card = 1 ∨ (sliceActiveSet N p.1 p.2).card = 3 then 1
        else if (sliceActiveSet N p.1 p.2).card = 2 ∧
            ∃ x ∈ sliceActiveSet N p.1 p.2, ∃ y ∈ sliceActiveSet N p.1 p.2,
              hammingDist3 x y = 2 then 2
        else 0 : ℕ) : ℚ))

/-- `localEC3D` is invariant under the full octahedral group $O_h$. -/
theorem localEC3D_smul (g : OctahedralGroup) (N : Neighborhood3D) :
    localEC3D (g • N) = localEC3D N := by
  simp only [localEC3D, localV3D_smul, localE3D_smul, localF3D_smul, localVox3D_smul]

/-! ## Table 2 Weights, Exact Verification, and Row 10 Discrepancy -/

/-- Table 2 (`tab:3D_bitmap_contributions`): 26-connected vertex weights `V (26-C)`. -/
@[expose] def table2V : Pattern3D → ℚ
  | .q0 => 0
  | _   => 1

/-- Table 2 (`tab:3D_bitmap_contributions`): half-edge weights `E (26-C)`. -/
@[expose] def table2E : Pattern3D → ℚ
  | .q0   => 0
  | .q1   => 3 / 2
  | .q2_0 => 2
  | .q2_1 => 5 / 2
  | .q2_2 => 3
  | .q3_0 => 5 / 2
  | .q4_0 => 5 / 2
  | _     => 3

/-- Table 2 (`tab:3D_bitmap_contributions`): quarter-face weights `F (26-C)`. -/
@[expose] def table2F : Pattern3D → ℚ
  | .q0   => 0
  | .q1   => 3 / 4
  | .q2_0 => 5 / 4
  | .q2_1 => 6 / 4
  | .q2_2 => 6 / 4
  | .q3_0 => 7 / 4
  | .q3_1 => 8 / 4
  | .q3_2 => 9 / 4
  | .q4_0 => 8 / 4
  | .q4_1 => 9 / 4
  | .q4_2 => 9 / 4
  | .q4_3 => 10 / 4
  | .q4_4 => 10 / 4
  | .q4_5 => 12 / 4
  | .q5_0 => 10 / 4
  | .q5_1 => 11 / 4
  | .q5_2 => 12 / 4
  | .q6_0 => 11 / 4
  | .q6_1 => 12 / 4
  | .q6_2 => 12 / 4
  | .q7   => 12 / 4
  | .q8   => 12 / 4

/-- Table 2 (`tab:3D_bitmap_contributions`): eighth-voxel weights `Vox (26-C)` and `Volume`. -/
@[expose] def table2Vox : Pattern3D → ℚ
  | .q0 => 0 | .q1 => 1 / 8
  | .q2_0 | .q2_1 | .q2_2 => 2 / 8
  | .q3_0 | .q3_1 | .q3_2 => 3 / 8
  | .q4_0 | .q4_1 | .q4_2 | .q4_3 | .q4_4 | .q4_5 => 4 / 8
  | .q5_0 | .q5_1 | .q5_2 => 5 / 8
  | .q6_0 | .q6_1 | .q6_2 => 6 / 8
  | .q7 => 7 / 8 | .q8 => 1

/-- Table 2 (`tab:3D_bitmap_contributions`): 26-connected Euler characteristic weights
`EC (26-C)`. -/
@[expose] def table2EC : Pattern3D → ℚ
  | .q0   => 0
  | .q1   => 1 / 8
  | .q2_0 => 0
  | .q2_1 => -(1 / 4)
  | .q2_2 => -(3 / 4)
  | .q3_0 => -(1 / 8)
  | .q3_1 => -(3 / 8)
  | .q3_2 => -(1 / 8)
  | .q4_0 => 0
  | .q4_1 => -(1 / 4)
  | .q4_2 => -(1 / 4)
  | .q4_3 => 0
  | .q4_4 => 0
  | .q4_5 => 1 / 2
  | .q5_0 => -(1 / 8)
  | .q5_1 => 1 / 8
  | .q5_2 => 3 / 8
  | .q6_0 => 0
  | .q6_1 => 1 / 4
  | .q6_2 => 1 / 4
  | .q7   => 1 / 8
  | .q8   => 0

/-- Table 2 (`tab:3D_bitmap_contributions`): 3D perimeter (boundary dihedral crease) weights. -/
@[expose] def table2Perimeter : Pattern3D → ℚ
  | .q0   => 0
  | .q1   => 3 / 2
  | .q2_0 => 1
  | .q2_1 => 3
  | .q2_2 => 3
  | .q3_0 => 3 / 2
  | .q3_1 => 5 / 2
  | .q3_2 => 9 / 2
  | .q4_0 => 0
  | .q4_1 => 3
  | .q4_2 => 2
  | .q4_3 => 3
  | .q4_4 => 2
  | .q4_5 => 6
  | .q5_0 => 3 / 2
  | .q5_1 => 5 / 2
  | .q5_2 => 9 / 2
  | .q6_0 => 1
  | .q6_1 => 3
  | .q6_2 => 3
  | .q7   => 3 / 2
  | .q8   => 0

/-- Corrected Table 2 (`tab:3D_bitmap_contributions`) boundary surface area weights.
Matches all 21 other rows of `main.tex:352-374` verbatim and repairs Row 10 (`q4_1`, `main.tex:361`)
from the printed `1.75` to the exact geometric value `3/2 = 1.5`. -/
@[expose] def table2Area : Pattern3D → ℚ
  | .q0   => 0
  | .q1   => 3 / 4
  | .q2_0 => 1
  | .q2_1 => 3 / 2
  | .q2_2 => 3 / 2
  | .q3_0 => 5 / 4
  | .q3_1 => 7 / 4
  | .q3_2 => 9 / 4
  | .q4_0 => 1
  | .q4_1 => 3 / 2
  | .q4_2 => 3 / 2
  | .q4_3 => 2
  | .q4_4 => 2
  | .q4_5 => 3
  | .q5_0 => 5 / 4
  | .q5_1 => 7 / 4
  | .q5_2 => 9 / 4
  | .q6_0 => 1
  | .q6_1 => 3 / 2
  | .q6_2 => 3 / 2
  | .q7   => 3 / 4
  | .q8   => 0

/-- Literal Table 2 (`main.tex:352-374`) surface area column, preserving the printed `1.75 = 7/4`
in Row 10 (`q4_1`, `main.tex:361`) to document the exact source discrepancy. -/
@[expose] def table2AreaLiteral : Pattern3D → ℚ
  | .q4_1 => 7 / 4
  | p     => table2Area p

/-- Exact pointwise difference between literal printed Table 2 area and geometric `table2Area`:
the two agree on all 21 rows other than `q4_1`, where the literal table exceeds the geometric value
by `+1/4` (`1.75 - 1.5 = 0.25`). -/
theorem table2AreaLiteral_sub_table2Area (p : Pattern3D) :
    table2AreaLiteral p - table2Area p = if p = .q4_1 then 1 / 4 else 0 := by
  cases p <;> simp [table2AreaLiteral, table2Area]
  norm_num

/-- Table 2 (`tab:3D_bitmap_contributions`): volume weights (identical to `table2Vox`). -/
@[expose] def table2Volume : Pattern3D → ℚ := table2Vox

/-- Local 26-connected vertex contribution agrees with Table 2 (`V (26-C)`). -/
theorem localV3D_eq_table2 (N : Neighborhood3D) : localV3D N = table2V (classify3D N) := by
  have hiff : (activeSet3D N).Nonempty ↔ 0 < (classify3D N).voxelCount := by
    rw [← Finset.card_pos, activeSet3D_card_eq_voxelCount]
  have hv : ∀ p : Pattern3D, 0 < p.voxelCount ↔ p ≠ .q0 := fun p ↦ by cases p <;> decide
  simp only [localV3D, hiff, hv]
  cases classify3D N <;> simp [table2V]

/-- Local eighth-voxel contribution agrees with Table 2 (`Vox (26-C)`). -/
theorem localVox3D_eq_table2 (N : Neighborhood3D) : localVox3D N = table2Vox (classify3D N) := by
  have hv : ∀ p : Pattern3D, (p.voxelCount : ℚ) / 8 = table2Vox p := by
    intro p
    have hnat : ∀ q : Pattern3D, q.voxelCount = match q with
        | .q0 => 0 | .q1 => 1 | .q2_0 | .q2_1 | .q2_2 => 2 | .q3_0 | .q3_1 | .q3_2 => 3
        | .q4_0 | .q4_1 | .q4_2 | .q4_3 | .q4_4 | .q4_5 => 4 | .q5_0 | .q5_1 | .q5_2 => 5
        | .q6_0 | .q6_1 | .q6_2 => 6 | .q7 => 7 | .q8 => 8 := fun q ↦ by cases q <;> rfl
    rw [hnat p]
    cases p <;> norm_num [table2Vox]
  rw [localVox3D, activeSet3D_card_eq_voxelCount]
  exact hv (classify3D N)

/-- Local volume contribution agrees with Table 2 (`Volume`). -/
theorem localVolume3D_eq_table2 (N : Neighborhood3D) :
    localVolume3D N = table2Volume (classify3D N) :=
  localVox3D_eq_table2 N

/-- Fast integer evaluation of `2 * localE3D` on canonical representatives. -/
private theorem localE3D_rep (p : Pattern3D) : localE3D p.rep = table2E p := by
  have hnat : ∀ q : Pattern3D,
      (∑ a : Fin 3, ∑ s : Fin 2,
        if q.rep.cell (sliceCorner a s 0 0) || q.rep.cell (sliceCorner a s 0 1) ||
           q.rep.cell (sliceCorner a s 1 0) || q.rep.cell (sliceCorner a s 1 1) then
          (1 : ℕ)
        else 0) =
      match q with
      | .q0 => 0 | .q1 => 3 | .q2_0 => 4 | .q2_1 => 5 | .q2_2 => 6
      | .q3_0 => 5 | .q4_0 => 5 | _ => 6 := by
    intro q; cases q <;> decide
  have hcast :
      (∑ a : Fin 3, ∑ s : Fin 2,
        if p.rep.cell (sliceCorner a s 0 0) || p.rep.cell (sliceCorner a s 0 1) ||
           p.rep.cell (sliceCorner a s 1 0) || p.rep.cell (sliceCorner a s 1 1) then
          (1 : ℚ)
        else 0) =
      ((match p with
        | .q0 => 0 | .q1 => 3 | .q2_0 => 4 | .q2_1 => 5 | .q2_2 => 6
        | .q3_0 => 5 | .q4_0 => 5 | _ => 6 : ℕ) : ℚ) := by
    rw [← hnat p]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      split_ifs <;> norm_num
  rw [localE3D, hcast]
  cases p <;> norm_num [table2E]

/-- Local half-edge contribution agrees with Table 2 (`E (26-C)`) on every 3D neighborhood. -/
theorem localE3D_eq_table2 (N : Neighborhood3D) : localE3D N = table2E (classify3D N) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  rw [← localE3D_smul g N, hg, localE3D_rep]

/-- Fast integer evaluation of `4 * localF3D` on canonical representatives. -/
private theorem localF3D_rep (p : Pattern3D) : localF3D p.rep = table2F p := by
  have hnat : ∀ q : Pattern3D,
      (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if q.rep.cell (sliceCorner a 0 u v) || q.rep.cell (sliceCorner a 1 u v) then
          (1 : ℕ)
        else 0) =
      match q with
      | .q0 => 0 | .q1 => 3 | .q2_0 => 5 | .q2_1 => 6 | .q2_2 => 6
      | .q3_0 => 7 | .q3_1 => 8 | .q3_2 => 9 | .q4_0 => 8 | .q4_1 => 9
      | .q4_2 => 9 | .q4_3 => 10 | .q4_4 => 10 | .q4_5 => 12 | .q5_0 => 10
      | .q5_1 => 11 | .q5_2 => 12 | .q6_0 => 11 | .q6_1 => 12 | .q6_2 => 12
      | .q7 => 12 | .q8 => 12 := by
    intro q; cases q <;> decide
  have hcast :
      (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if p.rep.cell (sliceCorner a 0 u v) || p.rep.cell (sliceCorner a 1 u v) then
          (1 : ℚ)
        else 0) =
      ((match p with
        | .q0 => 0 | .q1 => 3 | .q2_0 => 5 | .q2_1 => 6 | .q2_2 => 6
        | .q3_0 => 7 | .q3_1 => 8 | .q3_2 => 9 | .q4_0 => 8 | .q4_1 => 9
        | .q4_2 => 9 | .q4_3 => 10 | .q4_4 => 10 | .q4_5 => 12 | .q5_0 => 10
        | .q5_1 => 11 | .q5_2 => 12 | .q6_0 => 11 | .q6_1 => 12 | .q6_2 => 12
        | .q7 => 12 | .q8 => 12 : ℕ) : ℚ) := by
    rw [← hnat p]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> norm_num
  rw [localF3D, hcast]
  cases p <;> norm_num [table2F]

/-- Local quarter-face contribution agrees with Table 2 (`F (26-C)`) on every 3D neighborhood. -/
theorem localF3D_eq_table2 (N : Neighborhood3D) : localF3D N = table2F (classify3D N) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  rw [← localF3D_smul g N, hg, localF3D_rep]

/-- Local 26-connected Euler characteristic contribution agrees with Table 2 (`EC (26-C)`) on every
3D neighborhood. -/
theorem localEC3D_eq_table2 (N : Neighborhood3D) : localEC3D N = table2EC (classify3D N) := by
  rw [localEC3D, localV3D_eq_table2, localE3D_eq_table2, localF3D_eq_table2, localVox3D_eq_table2]
  cases classify3D N <;> norm_num [table2V, table2E, table2F, table2Vox, table2EC]

/-- Fast integer evaluation of `4 * localArea3D` on canonical representatives. -/
private theorem localArea3D_rep (p : Pattern3D) : localArea3D p.rep = table2Area p := by
  have hnat : ∀ q : Pattern3D,
      (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if q.rep.cell (sliceCorner a 0 u v) ≠ q.rep.cell (sliceCorner a 1 u v) then
          (1 : ℕ)
        else 0) =
      match q with
      | .q0 => 0 | .q1 => 3 | .q2_0 => 4 | .q2_1 => 6 | .q2_2 => 6
      | .q3_0 => 5 | .q3_1 => 7 | .q3_2 => 9 | .q4_0 => 4 | .q4_1 => 6
      | .q4_2 => 6 | .q4_3 => 8 | .q4_4 => 8 | .q4_5 => 12 | .q5_0 => 5
      | .q5_1 => 7 | .q5_2 => 9 | .q6_0 => 4 | .q6_1 => 6 | .q6_2 => 6
      | .q7 => 3 | .q8 => 0 := by
    intro q; cases q <;> decide
  have hcast :
      (∑ a : Fin 3, ∑ u : Fin 2, ∑ v : Fin 2,
        if p.rep.cell (sliceCorner a 0 u v) ≠ p.rep.cell (sliceCorner a 1 u v) then
          (1 : ℚ)
        else 0) =
      ((match p with
        | .q0 => 0 | .q1 => 3 | .q2_0 => 4 | .q2_1 => 6 | .q2_2 => 6
        | .q3_0 => 5 | .q3_1 => 7 | .q3_2 => 9 | .q4_0 => 4 | .q4_1 => 6
        | .q4_2 => 6 | .q4_3 => 8 | .q4_4 => 8 | .q4_5 => 12 | .q5_0 => 5
        | .q5_1 => 7 | .q5_2 => 9 | .q6_0 => 4 | .q6_1 => 6 | .q6_2 => 6
        | .q7 => 3 | .q8 => 0 : ℕ) : ℚ) := by
    rw [← hnat p]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> norm_num
  rw [localArea3D, hcast]
  cases p <;> norm_num [table2Area]

/-- Local boundary surface area contribution agrees with the repaired Table 2 (`table2Area`) on
every 3D neighborhood. -/
theorem localArea3D_eq_table2 (N : Neighborhood3D) : localArea3D N = table2Area (classify3D N) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  rw [← localArea3D_smul g N, hg, localArea3D_rep]

/-- Fast integer evaluation of `2 * localPerimeter3D` on canonical representatives. -/
private theorem localPerimeter3D_rep (p : Pattern3D) :
    localPerimeter3D p.rep = table2Perimeter p := by
  have hnat : ∀ q : Pattern3D,
      (∑ a : Fin 3, ∑ s : Fin 2,
        sliceCreaseMultiplicity
          (q.rep.cell (sliceCorner a s 0 0)) (q.rep.cell (sliceCorner a s 0 1))
          (q.rep.cell (sliceCorner a s 1 0)) (q.rep.cell (sliceCorner a s 1 1))) =
      match q with
      | .q0 => 0 | .q1 => 3 | .q2_0 => 2 | .q2_1 => 6 | .q2_2 => 6
      | .q3_0 => 3 | .q3_1 => 5 | .q3_2 => 9 | .q4_0 => 0 | .q4_1 => 6
      | .q4_2 => 4 | .q4_3 => 6 | .q4_4 => 4 | .q4_5 => 12 | .q5_0 => 3
      | .q5_1 => 5 | .q5_2 => 9 | .q6_0 => 2 | .q6_1 => 6 | .q6_2 => 6
      | .q7 => 3 | .q8 => 0 := by
    intro q
    simp_rw [sliceCreaseMultiplicity_spec]
    cases q <;> decide
  have hcast :
      (∑ a : Fin 3, ∑ s : Fin 2,
        (sliceCreaseMultiplicity
          (p.rep.cell (sliceCorner a s 0 0)) (p.rep.cell (sliceCorner a s 0 1))
          (p.rep.cell (sliceCorner a s 1 0)) (p.rep.cell (sliceCorner a s 1 1)) : ℚ)) =
      ((match p with
        | .q0 => 0 | .q1 => 3 | .q2_0 => 2 | .q2_1 => 6 | .q2_2 => 6
        | .q3_0 => 3 | .q3_1 => 5 | .q3_2 => 9 | .q4_0 => 0 | .q4_1 => 6
        | .q4_2 => 4 | .q4_3 => 6 | .q4_4 => 4 | .q4_5 => 12 | .q5_0 => 3
        | .q5_1 => 5 | .q5_2 => 9 | .q6_0 => 2 | .q6_1 => 6 | .q6_2 => 6
        | .q7 => 3 | .q8 => 0 : ℕ) : ℚ) := by
    rw [← hnat p]
    push_cast
    rfl
  rw [localPerimeter3D, hcast]
  cases p <;> norm_num [table2Perimeter]

/-- Local 3D perimeter (boundary dihedral crease length) contribution agrees with Table 2
(`Perimeter`) on every 3D neighborhood. -/
theorem localPerimeter3D_eq_table2 (N : Neighborhood3D) :
    localPerimeter3D N = table2Perimeter (classify3D N) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep3D N
  rw [← localPerimeter3D_smul g N, hg, localPerimeter3D_rep]

/-- Verified discrepancy in Table 2, Row 10 (`q4_1`, `main.tex:361`): the corner-star 4-voxel
configuration has 6 boundary quarter-faces and true local surface area `3/2 = 1.5`, whereas
`main.tex:361` lists `1.75 = 7/4` (which is impossible for any 4-voxel configuration by
`localArea3D_ne_seven_fourths_of_even`). -/
theorem table2_row10_area_discrepancy :
    localArea3D Pattern3D.q4_1.rep = 3 / 2 ∧
    table2AreaLiteral .q4_1 = 7 / 4 ∧
    localArea3D Pattern3D.q4_1.rep ≠ table2AreaLiteral .q4_1 := by
  refine ⟨?_, rfl, ?_⟩
  · rw [localArea3D_rep]; rfl
  · rw [localArea3D_rep]; norm_num [table2Area, table2AreaLiteral]

/-- The empty 3D vertex type `q0` contributes zero to all Table 2 topological and geometric
descriptors (`main.tex:340`). -/
theorem table2_q0_zero :
    table2V .q0 = 0 ∧ table2E .q0 = 0 ∧ table2F .q0 = 0 ∧ table2Vox .q0 = 0 ∧
    table2EC .q0 = 0 ∧ table2Perimeter .q0 = 0 ∧ table2Area .q0 = 0 ∧ table2Volume .q0 = 0 := by
  norm_num [table2V, table2E, table2F, table2Vox, table2EC, table2Perimeter, table2Area,
    table2Volume]

end Papers.arxiv_2311_11740
