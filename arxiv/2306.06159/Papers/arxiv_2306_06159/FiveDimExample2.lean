module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.FiveDimHodge

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Appendix D Example 2 (`h^{1,1}=1, h^{1,3}=111`) for `arXiv:2306.06159v1`

Formalizes the first five-dimensional reflexive polytope example from Appendix D of
Berglund--He--Heyes--Hirst--Jejjala--Lukas, *New Calabi--Yau Manifolds from Genetic Algorithms*
(`arXiv:2306.06159v1`), proving reflexivity, dual polytope identification, lattice point and facet
interior counts (`123` primal, `7` dual, `6` facet-interior), exact Batyrev four-fold Hodge and
Euler numbers `(h^{1,1}, h^{1,2}, h^{1,3}, h^{2,2}, χ) = (1, 0, 111, 492, 720)`, and membership in
the `h^{1,1} = 1` and mirror `h^{3,1} = 1` classes under standard Lean axioms.

## Main declarations

* `ex2V`, `ex2QVerts`, `ex2Δ`, `ex2P`, `ex2Q`, `isReflexivePolytope_ex2Δ`, `dualPolar_ex2Δ`,
  `extremePoints_dualPolar_ex2Δ`, `isVertexMatrix_ex2V`, `extremePoints_ex2Δ`,
  `ex2Q_lattice_mem_iff`, `latticePointCount_ex2Q`, `numLatticePoints_ex2Δ`,
  `ex2_facetInterior_sum`.
* `batyrevH11_ex2Δ`, `batyrevH12Fourfold_ex2Δ`, `batyrevHDual1_ex2Δ`,
  `batyrevH22Fourfold_ex2Δ`, `batyrevEulerFourfold_ex2Δ`, `ex2Δ_mem_batyrevH11One`,
  `ex2_polar_mem_batyrevHDual1One`.

## Source correspondence

* `appendices.tex` (`\label{sec:examples}`, Example 1): vertex
  matrix `ex2V`, dual `ex2QVerts`, Footnote 8 four-fold relations, and Hodge numbers
  `h^{1,1} = 1`, `h^{1,2} = 0`, `h^{1,3} = 111`, `h^{2,2} = 492`, `χ = 720`.
* `main.tex` (`\label{sec:5d_h11}`): explicit `h^{1,1} = 1`
  witness and mirror `h^{3,1} = 1` polytope.
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding ReflexivePolytopeClass affineDim_add_affineDim_dualFace_add_one
  batyrevEulerFourfold batyrevH11 batyrevH11Class batyrevH11Class_mk batyrevH11_eq_sum
  batyrevH12Fourfold batyrevH12Fourfold_eq_sum batyrevH22Fourfold batyrevHDual1 batyrevHDual1Class
  batyrevHDual1Class_mk batyrevHDual1_eq_sum dualFace interiorLatticePointCount isExposed_dualFace
  isIntegralLattice_stdIncl latticePointCount primalFace reflexivePolytopeSetoid stdIncl
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 1. Vertex Matrices, Reflexivity, and Lattice Counts (`5 × 6`) -/

section Example2

/-- Vertex matrix `ex2V` (`5 × 6`) from Appendix D, first example. -/
def ex2V : Matrix (Fin 5) (Fin 6) ℤ :=
  Matrix.of ![![0, 4, -1, 2, -1, -2], ![3, -1, -4, 9, 0, -3], ![2, 2, -2, 2, -2, 2],
    ![1, -3, 0, 3, 0, -1], ![3, -5, 1, -1, 1, -1]]

/-- Dual-vertex matrix `ex2QVerts` (`5 × 6`) for the polar polytope `ex2Δ°`. -/
def ex2QVerts : Matrix (Fin 5) (Fin 6) ℤ :=
  Matrix.of ![![-2, -1, 0, 1, 1, 1], ![0, 1, 0, -1, 0, 0], ![1, -1, 0, 0, 0, 1],
    ![0, -2, 2, 2, -1, -1], ![-1, 0, -1, 0, 0, 2]]

/-- The five-dimensional polytope `ex2Δ = polytopeOfMatrix ex2V`. -/
noncomputable def ex2Δ : Set (StrongDual ℝ (Fin 5 → ℝ)) := polytopeOfMatrix ex2V

/-- Primal realization `ex2P = primalPolytopeOfMatrix ex2V`. -/
noncomputable def ex2P : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex2V

/-- Dual realization `ex2Q = primalPolytopeOfMatrix ex2QVerts`. -/
noncomputable def ex2Q : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex2QVerts

/-- Explicit matrix unfolding of `ex2V`. -/
theorem ex2V_def : ex2V = Matrix.of ![![0, 4, -1, 2, -1, -2], ![3, -1, -4, 9, 0, -3],
    ![2, 2, -2, 2, -2, 2], ![1, -3, 0, 3, 0, -1], ![3, -5, 1, -1, 1, -1]] := by rfl

/-- Explicit matrix unfolding of `ex2QVerts`. -/
theorem ex2QVerts_def : ex2QVerts = Matrix.of ![![-2, -1, 0, 1, 1, 1], ![0, 1, 0, -1, 0, 0],
    ![1, -1, 0, 0, 0, 1], ![0, -2, 2, 2, -1, -1], ![-1, 0, -1, 0, 0, 2]] := by rfl

/-- Definitional unfolding of `ex2Δ`. -/
theorem ex2Δ_def : ex2Δ = polytopeOfMatrix ex2V := by rfl

/-- Definitional unfolding of `ex2P`. -/
theorem ex2P_def : ex2P = primalPolytopeOfMatrix ex2V := by rfl

/-- Definitional unfolding of `ex2Q`. -/
theorem ex2Q_def : ex2Q = primalPolytopeOfMatrix ex2QVerts := by rfl

private def ex2VT : List T5 :=
  [(0, 3, 2, 1, 3), (4, -1, 2, -3, -5), (-1, -4, -2, 0, 1),
   (2, 9, 2, 3, -1), (-1, 0, -2, 0, 1), (-2, -3, 2, -1, -1)]

private def ex2QT : List T5 :=
  [(-2, 0, 1, 0, -1), (-1, 1, -1, -2, 0), (0, 0, 0, 2, -1),
   (1, -1, 0, 2, 0), (1, 0, 0, -1, 0), (1, 0, 1, -1, 2)]

private theorem ex2VT_eq : colsT ex2V = ex2VT := by decide
private theorem ex2QT_eq : colsT ex2QVerts = ex2QT := by decide

private theorem ex2_certs_ok :
    checkCertsT ex2VT ex2QT [1, 1, 2, 1, 2, 1]
      [[1, 1, 2, 0, -2, -2], [0, 0, -2, 0, 2, 0], [1, 0, 0, 0, -2, 1],
       [-1, -1, 4, 2, -4, 0], [2, 0, 0, -1, 0, -1]] 8 [] []
      [(0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (0, 1, 2, 4, 5),
       (0, 1, 3, 4, 5), (0, 2, 3, 4, 5), (1, 2, 3, 4, 5)]
      [(0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (0, 1, 2, 4, 5),
       (0, 1, 3, 4, 5), (0, 2, 3, 4, 5), (1, 2, 3, 4, 5)] = true := by decide

private theorem ex2_master : MasterProp ex2V ex2QVerts :=
  master_of_checkT ex2VT_eq ex2QT_eq ex2_certs_ok

/-- `ex2Δ` is a five-dimensional reflexive lattice polytope. -/
theorem isReflexivePolytope_ex2Δ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) ex2Δ :=
  ex2_master.1

/-- The polar dual of `ex2Δ` equals `ex2Q`. -/
theorem dualPolar_ex2Δ : dualPolar ex2Δ = ex2Q := ex2_master.2.1

/-- The extreme points of `dualPolar ex2Δ` are the standard inclusions of the columns of
`ex2QVerts`. -/
theorem extremePoints_dualPolar_ex2Δ :
    (dualPolar ex2Δ).extremePoints ℝ =
      stdIncl 5 '' (columnFinset ex2QVerts : Set (Fin 5 → ℤ)) :=
  ex2_master.2.2.1

/-- `ex2V` is a vertex matrix (distinct columns, each an extreme point of `ex2Δ`). -/
theorem isVertexMatrix_ex2V : IsVertexMatrix ex2V := ex2_master.2.2.2.1

/-- The extreme points of `ex2Δ` are the dual dot characters of the columns of `ex2V`. -/
theorem extremePoints_ex2Δ :
    ex2Δ.extremePoints ℝ = dualCharacter (isIntegralLattice_stdIncl 5) ''
      (stdDotChar '' (columnFinset ex2V : Set (Fin 5 → ℤ))) := ex2_master.2.2.2.2.1

/-- The columns of `ex2V` are pairwise distinct. -/
theorem ex2V_injective : Function.Injective (columnVec ex2V) := ex2_master.2.2.2.2.2.1

/-- The columns of `ex2QVerts` are pairwise distinct. -/
theorem ex2QVerts_injective : Function.Injective (columnVec ex2QVerts) :=
  ex2_master.2.2.2.2.2.2.1

/-- Each column of `ex2V` has five linearly independent active facets of `ex2QVerts`. -/
theorem ex2_activeDet5_V (a : Fin 6) : ∃ comb : Fin 5 → Fin 6,
    (∀ k : Fin 5, ∑ j : Fin 5, ex2QVerts j (comb k) * columnVec ex2V a j = -1) ∧
    (Matrix.of fun k j ↦ ex2QVerts j (comb k)).det ≠ 0 := ex2_master.2.2.2.2.2.2.2.1 a

/-- Each column of `ex2QVerts` has five linearly independent active facets of `ex2V`. -/
theorem ex2_activeDet5_Q (b : Fin 6) : ∃ comb : Fin 5 → Fin 6,
    (∀ k : Fin 5, ∑ j : Fin 5, ex2V j (comb k) * columnVec ex2QVerts b j = -1) ∧
    (Matrix.of fun k j ↦ ex2V j (comb k)).det ≠ 0 := ex2_master.2.2.2.2.2.2.2.2.1 b

private def ex2QSlices (k : Fin 12) : List T5 :=
  box5 [((k.1 / 3 : ℕ) : ℤ) - 2] (fun _ ↦ [((k.1 % 3 : ℕ) : ℤ) - 1])
    (fun _ _ ↦ intRange (-1) 1)
    (fun y0 y1 y2 ↦
      intRange (max (-1) (max (y0 + 2 * y2 - 1) (y0 + 4 * y1 + 2 * y2 - 1))) 2)
    (fun y0 y1 y2 y4 ↦ intRange (max (-2) (-1 - 3 * y1 - 2 * y2 - 3 * y4))
      (min 2 (1 - 2 * y0 - 3 * y1 + 2 * y2 - y4)))
  |>.map fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.2, t.2.2.2.1)

private def ex2PSlices (k : Fin 5) : List T5 :=
  box5 (intRange (-2) 4)
    (fun x0 ↦ intRange (max (-3) ((-1 - x0 - ((k.1 : ℤ) - 2)) / 3))
      (min 3 (min (x0 + 1) ((3 * ((k.1 : ℤ) - 2) + 4 - 2 * x0) / 2))))
    (fun _ _ ↦ [((k.1 : ℤ) - 2)])
    (fun x0 x3 x2 ↦ intRange (max (-4) (x0 + x2 + 2 * x3 - 1)) (min 9 (x0 + 2 * x3 + 1)))
    (fun x0 x3 x2 _ ↦ intRange (max (-5) ((-x0 - x2 + x3) / 2))
      (min 3 (min (1 - 2 * x0 + x2) (1 + 2 * x3))))
  |>.map fun t ↦ (t.1, t.2.2.2.1, t.2.2.1, t.2.1, t.2.2.2.2)

private theorem ex2Q_bounds_check :
    checkCoordBounds ex2V ![-2, -1, -1, -2, -1] ![1, 1, 1, 2, 2]
      ![![3, 3, 6, 2, 2, 0], ![1, 1, 0, 1, 4, 1], ![2, 1, 2, 1, 0, 2],
        ![1, 1, 8, 4, 0, 2], ![3, 1, 2, 0, 2, 0]]
      ![![0, 0, 0, 1, 4, 3], ![1, 1, 4, 1, 0, 1], ![0, 1, 2, 1, 4, 0],
        ![3, 3, 0, 0, 8, 2], ![0, 2, 4, 3, 4, 3]]
      ![8, 8, 8, 8, 8] ![8, 8, 8, 8, 8] = true := by decide

private theorem ex2P_bounds_check :
    checkCoordBounds ex2QVerts ![-2, -4, -2, -3, -5] ![4, 9, 2, 3, 3]
      ![![0, 1, 2, 1, 3, 1], ![1, 8, 13, 0, 3, 7], ![1, 0, 1, 0, 1, 1],
        ![1, 3, 3, 3, 0, 2], ![1, 3, 1, 3, 0, 2]]
      ![![3, 5, 1, 5, 0, 2], ![6, 9, 0, 13, 5, 3], ![0, 1, 0, 1, 0, 0],
        ![2, 3, 0, 3, 3, 1], ![1, 1, 1, 1, 2, 0]]
      ![4, 8, 2, 4, 2] ![4, 4, 1, 4, 2] = true := by decide

private theorem ex2Q_cov (y : Fin 5 → ℤ) (hy : ∀ a : Fin 6, -1 ≤ dot5 (col5 ex2V a) y) :
    ∃ k : Fin 12, toT5 y ∈ ex2QSlices k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coordBounds5_of_check ex2Q_bounds_check hy
  have hv0 := hy 0; have hv2 := hy 2; have hv4 := hy 4; have hv5 := hy 5
  simp only [dot5_eq_sum, Fin.sum_univ_five, col5_eq_columnVec, columnVec_apply, ex2V,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hv0 hv2 hv4 hv5
  let q := (y 0 + 2).toNat; let r := (y 1 + 1).toNat
  have hr : r < 3 := by omega
  obtain ⟨hdiv, hmod⟩ := div_mod_three (q := q) hr
  refine ⟨⟨q * 3 + r, by omega⟩, List.mem_map.mpr ⟨(y 0, y 1, y 2, y 4, y 3), ?_, rfl⟩⟩
  rw [mem_box5]; dsimp only; rw [hdiv, hmod]; simp only [List.mem_singleton, mem_intRange]
  exact ⟨by omega, by omega, h2, ⟨by omega, h4.2⟩, ⟨by omega, by omega⟩⟩

private theorem ex2P_cov (z : Fin 5 → ℤ) (hz : ∀ b : Fin 6, -1 ≤ dot5 (col5 ex2QVerts b) z) :
    ∃ k : Fin 5, toT5 z ∈ ex2PSlices k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coordBounds5_of_check ex2P_bounds_check hz
  have hq0 := hz 0; have hq1 := hz 1; have hq2 := hz 2
  have hq3 := hz 3; have hq4 := hz 4; have hq5 := hz 5
  simp only [dot5_eq_sum, Fin.sum_univ_five, col5_eq_columnVec, columnVec_apply, ex2QVerts,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hq0 hq1 hq2 hq3 hq4 hq5
  let k : Fin 5 := ⟨(z 2 + 2).toNat, by omega⟩
  have hk2 : (k.1 : ℤ) - 2 = z 2 := by dsimp [k]; omega
  refine ⟨k, List.mem_map.mpr ⟨(z 0, z 3, z 2, z 1, z 4), ?_, rfl⟩⟩
  rw [mem_box5]; simp only [mem_intRange, List.mem_singleton, hk2]
  exact ⟨h0, ⟨by omega, by omega⟩, trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Every lattice point in `dualPolar ex2Δ` is either `0` or one of the six vertices of
`ex2QVerts`. -/
theorem ex2Q_lattice_mem_iff (y : Fin 5 → ℤ) :
    stdIncl 5 y ∈ dualPolar ex2Δ ↔ y = 0 ∨ y ∈ columnFinset ex2QVerts :=
  dualPolar_lattice_mem_iff_of_check ex2VT_eq ex2QT_eq ex2Δ_def (ex2Q_def ▸ dualPolar_ex2Δ)
    ex2QSlices ex2Q_cov ex2_master.2.2.2.2.2.2.2.2.2 (by decide) y

private theorem ex2_slices_counts :
    Set.ncard {y : Fin 5 → ℤ | ∀ a : Fin 6, -1 ≤ dot5 (col5 ex2V a) y} = 7 ∧
      Set.ncard {z : Fin 5 → ℤ | ∀ b : Fin 6, -1 ≤ dot5 (col5 ex2QVerts b) z} = 123 ∧
      ∑ b : Fin 6, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat ex2QVerts b z} : ℤ) = 6 := by
  have hQ_nodup : ∀ k : Fin 12, (ex2QSlices k).Nodup := fun _ ↦ nodup_box5_map
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by cases h; rfl) (List.nodup_singleton _)
    (fun _ ↦ List.nodup_singleton _) (fun _ _ ↦ nodup_intRange _ _)
    (fun _ _ _ ↦ nodup_intRange _ _) (fun _ _ _ _ ↦ nodup_intRange _ _)
  have hQ_disj := disjoint_of_proj ex2QSlices (fun t ↦ (t.1, t.2.1))
    (fun k : Fin 12 ↦ (((k.1 / 3 : ℕ) : ℤ) - 2, ((k.1 % 3 : ℕ) : ℤ) - 1))
    (fun _ _ h ↦ by rw [Prod.ext_iff] at h; exact Fin.ext (by dsimp at h; omega))
    (fun k t ht ↦ by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have hm := mem_box5.mp ht'; simp only [List.mem_singleton] at hm
      exact Prod.ext hm.1 hm.2.1)
  have hQ := (lattice_counts_of_sliceStats ex2V ex2VT_eq ex2QSlices hQ_nodup hQ_disj ex2Q_cov
    [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (2, 0), (0, 0), (1, 0), (2, 0),
     (0, 0)] (by decide)).1
  have hP_nodup : ∀ k : Fin 5, (ex2PSlices k).Nodup := fun _ ↦ nodup_box5_map
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by cases h; rfl) (nodup_intRange _ _)
    (fun _ ↦ nodup_intRange _ _) (fun _ _ ↦ List.nodup_singleton _)
    (fun _ _ _ ↦ nodup_intRange _ _) (fun _ _ _ _ ↦ nodup_intRange _ _)
  have hP_disj := disjoint_of_proj ex2PSlices (·.2.2.1) (fun k : Fin 5 ↦ (k.1 : ℤ) - 2)
    (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) (fun k t ht ↦ by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact List.mem_singleton.mp (mem_box5.mp ht').2.2.1)
  have hP := lattice_counts_of_sliceStats ex2QVerts ex2QT_eq ex2PSlices hP_nodup hP_disj ex2P_cov
    [(5, 0), (8, 0), (27, 2), (40, 4), (43, 0)] (by decide)
  exact ⟨by simpa using hQ, by simpa using hP.1, by simpa using hP.2⟩

/-- `dualPolar ex2Δ` contains exactly `7` lattice points. -/
theorem latticePointCount_ex2Q : latticePointCount (stdIncl 5) (dualPolar ex2Δ) = 7 := by
  rw [ex2Δ_def, latticePointCount_primal_eq_ncard (ex2Δ_def ▸ ex2Q_def ▸ dualPolar_ex2Δ)]
  exact ex2_slices_counts.1

/-- `ex2Δ` contains exactly `123` dual lattice points. -/
theorem numLatticePoints_ex2Δ : numLatticePoints ex2Δ = 123 := by
  rw [ex2Δ_def, latticePointCount_dual_eq_ncard (ex2Δ_def ▸ isReflexivePolytope_ex2Δ)
    (ex2Δ_def ▸ ex2Q_def ▸ dualPolar_ex2Δ)]
  exact ex2_slices_counts.2.1

/-- The sum of relative-interior lattice point counts over the six facets of `ex2Δ` equals `6`.
-/
theorem ex2_facetInterior_sum :
    ∑ b : Fin 6, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat ex2QVerts b z} : ℤ) = 6 :=
  ex2_slices_counts.2.2

end Example2

/-! ### 2. Batyrev Four-Fold Hodge Numbers, Euler Characteristic, and `h^{1,1}=1` Witness -/

section Example2Hodge

private theorem ex2Q_lattice_only_zero_or_extreme (y : Fin 5 → ℤ)
    (hy : stdIncl 5 y ∈ dualPolar ex2Δ) :
    y = 0 ∨ stdIncl 5 y ∈ (dualPolar ex2Δ).extremePoints ℝ := by
  rcases (ex2Q_lattice_mem_iff y).mp hy with rfl | hyQ
  · exact Or.inl rfl
  · exact Or.inr (extremePoints_dualPolar_ex2Δ ▸ ⟨y, Finset.mem_coe.mpr hyQ, rfl⟩)

private theorem ex2Q_face_interior_eq_zero {G : Set (Fin 5 → ℝ)}
    (hG : IsExposed ℝ (dualPolar ex2Δ) G) (hdim1 : 1 ≤ affineDim G)
    (hdim_lt : affineDim G < latticeRank (stdIncl 5)) :
    interiorLatticePointCount (stdIncl 5) G = 0 :=
  interiorLatticePointCount_eq_zero_of_only_zero_or_extreme
    isReflexivePolytope_ex2Δ.zero_mem_interior_dualPolar hG
    (fun hEq ↦ by rw [hEq, isReflexivePolytope_ex2Δ.polar.affineDim_eq] at hdim_lt; omega)
    hdim1 ex2Q_lattice_only_zero_or_extreme

/-- Batyrev's stringy Hodge number `h^{1,1}` of `ex2Δ` equals `1`. -/
theorem batyrevH11_ex2Δ : batyrevH11 (isIntegralLattice_stdIncl 5) ex2Δ = 1 := by
  obtain ⟨facets, codim2, _, _, hbat⟩ :=
    batyrevH11_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex2Δ
  have h1 : ∑ Γ ∈ facets, (interiorLatticePointCount (stdIncl 5) Γ.1 : ℤ) = 0 :=
    Finset.sum_eq_zero fun Γ _ ↦ by
      have hrank := latticeRank_stdIncl 5
      have hdim := Γ.2.2.2
      rw [ex2Q_face_interior_eq_zero Γ.2.1 (by omega) (by omega), Nat.cast_zero]
  have h2 :
      ∑ Θ ∈ codim2,
        (interiorLatticePointCount (stdIncl 5) Θ.1 : ℤ) *
          (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5))
            (primalFace ex2Δ Θ.1) : ℤ) = 0 :=
    Finset.sum_eq_zero fun Θ _ ↦ by
      have hrank := latticeRank_stdIncl 5
      have hdim := Θ.2.2.2
      rw [ex2Q_face_interior_eq_zero Θ.2.1 (by omega) (by omega), Nat.cast_zero, zero_mul]
  rw [hbat, latticePointCount_ex2Q, h1, h2, latticeRank_stdIncl 5]
  norm_num

/-- Batyrev--Dais stringy Hodge number `h^{1,2}` of `ex2Δ` equals `0`. -/
theorem batyrevH12Fourfold_ex2Δ :
    batyrevH12Fourfold (isIntegralLattice_stdIncl 5) ex2Δ = 0 := by
  obtain ⟨codim3, _, hbat⟩ :=
    batyrevH12Fourfold_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex2Δ
  rw [hbat]
  exact Finset.sum_eq_zero fun Θ _ ↦ by
    have hrank := latticeRank_stdIncl 5
    have hdim := Θ.2.2.2
    rw [ex2Q_face_interior_eq_zero Θ.2.1 (by omega) (by omega), Nat.cast_zero, zero_mul]

/-- Batyrev's stringy mirror Hodge number `h^{1,3} = h^{3,1}` of `ex2Δ` equals `111`. -/
theorem batyrevHDual1_ex2Δ : batyrevHDual1 (isIntegralLattice_stdIncl 5) ex2Δ = 111 := by
  obtain ⟨facets, codim2, hfacets, _, hbat⟩ :=
    batyrevHDual1_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex2Δ
  have h1 :
      ∑ F ∈ facets,
        (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F.1 : ℤ) =
        6 := by
    have hts :
        (∑' F : {F : Set (StrongDual ℝ (Fin 5 → ℝ)) //
            IsExposed ℝ ex2Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank (stdIncl 5)},
          (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F.1 : ℤ)) =
          ∑ F ∈ facets,
            (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F.1 : ℤ) :=
      tsum_eq_sum fun F hF ↦ absurd (hfacets F) hF
    rw [← hts]
    exact (sum_codim1_primal_eq_sum_isFacetIntLat isReflexivePolytope_ex2Δ
      (ex2Q_def ▸ dualPolar_ex2Δ) extremePoints_dualPolar_ex2Δ ex2QVerts_injective).trans
      ex2_facetInterior_sum
  have h2 :
      ∑ E ∈ codim2,
        (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) E.1 : ℤ) *
          (interiorLatticePointCount (stdIncl 5) (dualFace (dualPolar ex2Δ) E.1) : ℤ) = 0 :=
    Finset.sum_eq_zero fun E _ ↦ by
      have hΔdim : affineDim ex2Δ = 5 := by
        rw [isReflexivePolytope_ex2Δ.affineDim_eq, latticeRank_stdIncl 5]
      have hrank := latticeRank_stdIncl 5
      have hprop : E.1 ≠ ex2Δ := fun hEq ↦ by
        have hdim := E.2.2.2; rw [hEq, hΔdim, hrank] at hdim; omega
      obtain ⟨_, _, hsum⟩ :=
        affineDim_add_affineDim_dualFace_add_one isReflexivePolytope_ex2Δ E.2.1 E.2.2.1 hprop
      have hsum' : affineDim E.1 + affineDim (dualFace (dualPolar ex2Δ) E.1) + 1 =
          affineDim E.1 + 2 := hsum.trans E.2.2.2.symm
      have hG_dim : affineDim (dualFace (dualPolar ex2Δ) E.1) = 1 := by omega
      have hG0 := ex2Q_face_interior_eq_zero
        (isExposed_dualFace isReflexivePolytope_ex2Δ E.2.1) (by omega) (by omega)
      rw [hG0, Nat.cast_zero, mul_zero]
  rw [hbat, ← numLatticePoints_def, numLatticePoints_ex2Δ, h1, h2, latticeRank_stdIncl 5]
  norm_num

/-- Batyrev--Dais stringy Hodge number `h^{2,2}` of `ex2Δ` equals `492`. -/
theorem batyrevH22Fourfold_ex2Δ :
    batyrevH22Fourfold (isIntegralLattice_stdIncl 5) ex2Δ = 492 := by
  have h := (footnote8_fourfold_relations (isIntegralLattice_stdIncl 5)
    isReflexivePolytope_ex2Δ (latticeRank_stdIncl 5)).1
  rw [batyrevH11_ex2Δ, batyrevH12Fourfold_ex2Δ, batyrevHDual1_ex2Δ] at h
  exact h

/-- Stringy Euler characteristic `χ` of `ex2Δ` equals `720`. -/
theorem batyrevEulerFourfold_ex2Δ :
    batyrevEulerFourfold (isIntegralLattice_stdIncl 5) ex2Δ = 720 := by
  have h := (footnote8_fourfold_relations (isIntegralLattice_stdIncl 5)
    isReflexivePolytope_ex2Δ (latticeRank_stdIncl 5)).2.1
  rw [batyrevH11_ex2Δ, batyrevH12Fourfold_ex2Δ, batyrevHDual1_ex2Δ] at h
  exact h

/-- The unimodular equivalence class of `ex2Δ` lies in `{c | batyrevH11Class _ c = 1}`. -/
theorem ex2Δ_mem_batyrevH11One :
    (Quotient.mk (reflexivePolytopeSetoid (isIntegralLattice_stdIncl 5))
        ⟨ex2Δ, isReflexivePolytope_ex2Δ⟩ :
      ReflexivePolytopeClass (isIntegralLattice_stdIncl 5)) ∈
      {c : ReflexivePolytopeClass (isIntegralLattice_stdIncl 5) |
        batyrevH11Class (isIntegralLattice_stdIncl 5) c = 1} := by
  change batyrevH11Class (isIntegralLattice_stdIncl 5)
    (Quotient.mk (reflexivePolytopeSetoid (isIntegralLattice_stdIncl 5))
      ⟨ex2Δ, isReflexivePolytope_ex2Δ⟩) = 1
  rw [batyrevH11Class_mk]
  exact batyrevH11_ex2Δ

/-- Under mirror duality, the canonical polar polytope
`ex2Δ' = evalStrongDual _ '' dualPolar ex2Δ` is reflexive with `h^{3,1} = 1`, `h^{1,1} = 111`,
`h^{1,2} = 0`, `h^{2,2} = 492`, `χ = 720`, and its equivalence class belongs to
`{c | batyrevHDual1Class _ c = 1}`. -/
theorem ex2_polar_mem_batyrevHDual1One :
    let hi := isIntegralLattice_stdIncl 5
    let hi' := isIntegralLattice_dualCharacter hi
    let ex2Δ' := evalStrongDual (Fin 5 → ℝ) '' dualPolar ex2Δ
    batyrevHDual1 hi' ex2Δ' = 1 ∧
      batyrevH11 hi' ex2Δ' = 111 ∧
      batyrevH12Fourfold hi' ex2Δ' = 0 ∧
      batyrevH22Fourfold hi' ex2Δ' = 492 ∧
      batyrevEulerFourfold hi' ex2Δ' = 720 ∧
      IsReflexivePolytope hi' ex2Δ' ∧
      ∀ h : IsReflexivePolytope hi' ex2Δ',
        (Quotient.mk (reflexivePolytopeSetoid hi') ⟨ex2Δ', h⟩ : ReflexivePolytopeClass hi') ∈
          {c : ReflexivePolytopeClass hi' | batyrevHDual1Class hi' c = 1} := by
  have hf8 := footnote8_fourfold_relations (isIntegralLattice_stdIncl 5)
    isReflexivePolytope_ex2Δ (latticeRank_stdIncl 5)
  have h31 : batyrevHDual1 (isIntegralLattice_dualCharacter (isIntegralLattice_stdIncl 5))
      (evalStrongDual (Fin 5 → ℝ) '' dualPolar ex2Δ) = 1 :=
    hf8.2.2.2.1.trans batyrevH11_ex2Δ
  have href : IsReflexivePolytope (isIntegralLattice_dualCharacter (isIntegralLattice_stdIncl 5))
      (evalStrongDual (Fin 5 → ℝ) '' dualPolar ex2Δ) :=
    (isReflexivePolytope_evalStrongDual_iff (isIntegralLattice_stdIncl 5)
      (dualPolar ex2Δ)).mpr isReflexivePolytope_ex2Δ.polar
  refine ⟨h31, hf8.2.2.1.trans batyrevHDual1_ex2Δ, hf8.2.2.2.2.1.trans batyrevH12Fourfold_ex2Δ,
    hf8.2.2.2.2.2.1.trans batyrevH22Fourfold_ex2Δ,
    hf8.2.2.2.2.2.2.trans batyrevEulerFourfold_ex2Δ, href, fun h ↦ ?_⟩
  change batyrevHDual1Class (isIntegralLattice_dualCharacter (isIntegralLattice_stdIncl 5))
    (Quotient.mk (reflexivePolytopeSetoid _) ⟨_, h⟩) = 1
  rw [batyrevHDual1Class_mk]
  exact h31

end Example2Hodge

end Papers.arxiv_2306_06159

end
