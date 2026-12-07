module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v2), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.FiveDimHodge

/-!
# Appendix D Example 3 Reflexive Polytope and Hodge Numbers (`arXiv:2306.06159v2`)

Formalizes the second five-dimensional Calabi--Yau fourfold reflexive polytope example from
Appendix D (`ex3V`, `5 × 7`) of Berglund--He--Heyes--Hirst--Jejjala--Lukas, *New Calabi--Yau
Manifolds from Genetic Algorithms* (`arXiv:2306.06159v2`), proving reflexivity, identifying its
polar dual and extreme points, classifying its dual lattice points, counting all lattice points
(`120` primal, `8` dual, `3` facet-interior points), and establishing the exact Batyrev--Dais
Hodge and Euler numbers `(h^{1,1}, h^{1,2}, h^{1,3}, h^{2,2}, χ) = (2, 0, 111, 496, 726)` and
their polar mirror values `(111, 0, 2, 496, 726)` under standard Lean axioms.

## Main declarations

* `ex3V`, `ex3QVerts`, `ex3Δ`, `ex3P`, `ex3Q`, `isReflexivePolytope_ex3Δ`, `dualPolar_ex3Δ`,
  `extremePoints_dualPolar_ex3Δ`, `isVertexMatrix_ex3V`, `extremePoints_ex3Δ`,
  `ex3V_injective`, `ex3QVerts_injective`, `ex3_activeDet5_V`, `ex3_activeDet5_Q`.
* `ex3Q_lattice_mem_iff`, `latticePointCount_ex3Q`, `numLatticePoints_ex3Δ`,
  `ex3_facetInterior_sum`.
* `batyrevH11_ex3Δ`, `batyrevH12Fourfold_ex3Δ`, `batyrevHDual1_ex3Δ`,
  `batyrevH22Fourfold_ex3Δ`, `batyrevEulerFourfold_ex3Δ`, `ex3_hodge_and_polar`.

## Source correspondence

Formalizes Appendix D, second example (`appendices.tex:240-252`, `\label{sec:examples}`) of
`appendices.tex` (`arXiv:2306.06159v2`).
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding affineDim_add_affineDim_dualFace_add_one batyrevEulerFourfold
  batyrevEulerFourfold_def batyrevH11 batyrevH11_eq_sum batyrevH12Fourfold batyrevH12Fourfold_eq_sum
  batyrevH22Fourfold batyrevH22Fourfold_def batyrevHDual1 batyrevHDual1_eq_sum dualFace
  interiorLatticePointCount isExposed_dualFace isIntegralLattice_stdIncl latticePointCount
  primalFace stdIncl
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 1. Matrix Realizations, Reflexivity, and Lattice Counts for Appendix D Example 3 -/

section Example3

/-- Vertex matrix `ex3V` (`5 × 7`) from Appendix D, second example (`appendices.tex:243-249`). -/
def ex3V : Matrix (Fin 5) (Fin 7) ℤ :=
  Matrix.of
    ![![0, -2, -4, -1, 10, 8, -2], ![4, 0, 2, -1, -6, -4, 0],
      ![-1, 1, -3, 0, 1, 3, 1], ![2, -2, 0, 0, -2, 0, 1], ![2, 0, -2, 1, -6, -2, 3]]

/-- Dual-vertex matrix `ex3QVerts` (`5 × 7`) for the polar polytope `ex3Δ°`. -/
def ex3QVerts : Matrix (Fin 5) (Fin 7) ℤ :=
  Matrix.of
    ![![-1, -1, 0, 0, 0, 1, 1], ![0, 0, -1, 0, 1, -1, 1],
      ![1, 3, -1, 1, 1, -3, -1], ![2, 3, 0, 1, -2, -2, -1], ![-2, -2, 1, -1, 0, 2, 1]]

/-- The five-dimensional polytope `ex3Δ = polytopeOfMatrix ex3V`. -/
noncomputable def ex3Δ : Set (StrongDual ℝ (Fin 5 → ℝ)) := polytopeOfMatrix ex3V

/-- Primal realization `ex3P = primalPolytopeOfMatrix ex3V`. -/
noncomputable def ex3P : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex3V

/-- Dual realization `ex3Q = primalPolytopeOfMatrix ex3QVerts`. -/
noncomputable def ex3Q : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex3QVerts

/-- Definitional unfolding of `ex3V`. -/
theorem ex3V_def :
    ex3V = Matrix.of
      ![![0, -2, -4, -1, 10, 8, -2], ![4, 0, 2, -1, -6, -4, 0],
        ![-1, 1, -3, 0, 1, 3, 1], ![2, -2, 0, 0, -2, 0, 1], ![2, 0, -2, 1, -6, -2, 3]] := by
  rfl

/-- Definitional unfolding of `ex3QVerts`. -/
theorem ex3QVerts_def :
    ex3QVerts = Matrix.of
      ![![-1, -1, 0, 0, 0, 1, 1], ![0, 0, -1, 0, 1, -1, 1],
        ![1, 3, -1, 1, 1, -3, -1], ![2, 3, 0, 1, -2, -2, -1], ![-2, -2, 1, -1, 0, 2, 1]] := by
  rfl

/-- Definitional unfolding of `ex3Δ`. -/
theorem ex3Δ_def : ex3Δ = polytopeOfMatrix ex3V := by rfl

/-- Definitional unfolding of `ex3P`. -/
theorem ex3P_def : ex3P = primalPolytopeOfMatrix ex3V := by rfl

/-- Definitional unfolding of `ex3Q`. -/
theorem ex3Q_def : ex3Q = primalPolytopeOfMatrix ex3QVerts := by rfl

private def ex3VT : List T5 :=
  [(0, 4, -1, 2, 2), (-2, 0, 1, -2, 0), (-4, 2, -3, 0, -2), (-1, -1, 0, 0, 1),
   (10, -6, 1, -2, -6), (8, -4, 3, 0, -2), (-2, 0, 1, 1, 3)]

private def ex3QT : List T5 :=
  [(-1, 0, 1, 2, -2), (-1, 0, 3, 3, -2), (0, -1, -1, 0, 1), (0, 0, 1, 1, -1),
   (0, 1, 1, -2, 0), (1, -1, -3, -2, 2), (1, 1, -1, -1, 1)]

private theorem ex3VT_eq : colsT ex3V = ex3VT := by decide
private theorem ex3QT_eq : colsT ex3QVerts = ex3QT := by decide

private theorem ex3_certs_ok :
    checkCertsT ex3VT ex3QT [2, 2, 2, 2, 1, 1, 2]
      [[1, 0, -1, 0, 1, -1, 0], [1, 1, 0, -2, 0, 0, 0], [-1, 1, 1, -2, -2, 3, 0],
       [-1, -2, 2, 0, -2, 3, 0], [1, 0, -2, 2, 1, -2, 0]] 6
      [(1, 1, 1, 2, 1), (1, 1, 1, 1, 2), (0, -2, 1, -1, 2)] []
      [(0, 1, 3, 4, 5), (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (0, 1, 2, 3, 6),
       (0, 2, 3, 4, 5), (0, 1, 2, 5, 6), (1, 2, 3, 4, 5)]
      [(0, 1, 2, 3, 4), (0, 1, 2, 3, 6), (1, 2, 3, 4, 6), (0, 1, 3, 4, 6),
       (0, 1, 2, 4, 6), (0, 2, 4, 5, 6), (0, 3, 4, 5, 6)] = true := by decide

private theorem ex3_master : MasterProp ex3V ex3QVerts :=
  master_of_checkT ex3VT_eq ex3QT_eq ex3_certs_ok

/-- `ex3Δ` is a five-dimensional reflexive polytope with respect to `isIntegralLattice_stdIncl 5`.
-/
theorem isReflexivePolytope_ex3Δ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) ex3Δ :=
  ex3_master.1

/-- The polar dual `dualPolar ex3Δ` equals `ex3Q = primalPolytopeOfMatrix ex3QVerts`. -/
theorem dualPolar_ex3Δ : dualPolar ex3Δ = ex3Q := ex3_master.2.1

/-- The extreme points of `dualPolar ex3Δ` are precisely the columns of `ex3QVerts`. -/
theorem extremePoints_dualPolar_ex3Δ :
    (dualPolar ex3Δ).extremePoints ℝ =
      stdIncl 5 '' (columnFinset ex3QVerts : Set (Fin 5 → ℤ)) :=
  ex3_master.2.2.1

/-- The matrix `ex3V` is a vertex matrix for `ex3Δ`. -/
theorem isVertexMatrix_ex3V : IsVertexMatrix ex3V := ex3_master.2.2.2.1

/-- The extreme points of `ex3Δ` are precisely the dual characters of the columns of `ex3V`. -/
theorem extremePoints_ex3Δ :
    ex3Δ.extremePoints ℝ = dualCharacter (isIntegralLattice_stdIncl 5) ''
      (stdDotChar '' (columnFinset ex3V : Set (Fin 5 → ℤ))) := ex3_master.2.2.2.2.1

/-- The columns of `ex3V` are pairwise distinct. -/
theorem ex3V_injective : Function.Injective (columnVec ex3V) := ex3_master.2.2.2.2.2.1

/-- The columns of `ex3QVerts` are pairwise distinct. -/
theorem ex3QVerts_injective : Function.Injective (columnVec ex3QVerts) :=
  ex3_master.2.2.2.2.2.2.1

/-- Every column of `ex3V` is uniquely cut out by `5` linearly independent active dual vertices
from `ex3QVerts`. -/
theorem ex3_activeDet5_V (a : Fin 7) : ∃ comb : Fin 5 → Fin 7,
    (∀ k : Fin 5, ∑ j : Fin 5, ex3QVerts j (comb k) * columnVec ex3V a j = -1) ∧
    (Matrix.of fun k j ↦ ex3QVerts j (comb k)).det ≠ 0 := ex3_master.2.2.2.2.2.2.2.1 a

/-- Every column of `ex3QVerts` is uniquely cut out by `5` linearly independent active primal
vertices from `ex3V`. -/
theorem ex3_activeDet5_Q (b : Fin 7) : ∃ comb : Fin 5 → Fin 7,
    (∀ k : Fin 5, ∑ j : Fin 5, ex3V j (comb k) * columnVec ex3QVerts b j = -1) ∧
    (Matrix.of fun k j ↦ ex3V j (comb k)).det ≠ 0 := ex3_master.2.2.2.2.2.2.2.2.1 b

private def ex3QSlices (k : Fin 3) : List T5 :=
  box5 [(k.1 : ℤ) - 1] (fun _ ↦ intRange (-1) 1)
    (fun y0 y1 ↦ intRange (max (-2) (y0 + y1 - 1)) 2) (fun _ _ _ ↦ intRange (-2) 3)
    (fun y0 y1 y4 y3 ↦ intRange
      (max (max (-3) (2 * y0 + 2 * y3 - 1))
        (max (-1 + 2 * y0 - y3 - 3 * y4) ((-8 * y0 + 4 * y1 + 2 * y4 + 1) / 3)))
      (min 3 (min (1 + 4 * y1 + 2 * y3 + 2 * y4) ((1 - 4 * y0 + 2 * y1 - 2 * y4) / 3))))
  |>.map fun t ↦ (t.1, t.2.1, t.2.2.2.2, t.2.2.2.1, t.2.2.1)

private def ex3PSlices (k : Fin 5) : List T5 :=
  box5 [(k.1 : ℤ) - 2] (fun x3 ↦ intRange (-3) (min 3 (3 - 2 * x3)))
    (fun x3 x2 ↦ intRange (max (-6) (2 * x3 - x2 - 1)) (min 4 (2 - 2 * x2)))
    (fun x3 x2 x1 ↦
      intRange (max (-6) (x1 + x2 - 1)) (min 3 (min (1 + x2 + x3) (x1 + x3 + 2))))
    (fun x3 x2 x1 x4 ↦ intRange
      (max (-4) (max (-1 - x1 + x2 + x3 - x4) (-1 + x1 + 3 * x2 + 2 * x3 - 2 * x4)))
      (min 10 (min (1 + x2 + 2 * x3 - 2 * x4) (1 + 3 * x2 + 3 * x3 - 2 * x4))))
  |>.map fun t ↦ (t.2.2.2.2, t.2.2.1, t.2.1, t.1, t.2.2.2.1)

private theorem ex3Q_bounds_check :
    checkCoordBounds ex3V ![-1, -1, -3, -2, -2] ![1, 1, 3, 3, 2]
      ![![2, 1, 0, 2, 1, 0, 0], ![2, 2, 1, 0, 0, 1, 0], ![1, 2, 2, 0, 0, 2, 2],
        ![1, 0, 4, 0, 0, 3, 4], ![3, 2, 0, 6, 1, 0, 0]]
      ![![0, 1, 2, 0, 0, 1, 2], ![0, 0, 1, 2, 1, 0, 2], ![2, 1, 1, 4, 1, 0, 0],
        ![4, 5, 1, 6, 2, 0, 0], ![1, 2, 4, 0, 0, 3, 2]]
      ![6, 6, 3, 6, 6] ![6, 6, 3, 6, 6] = true := by decide

private theorem ex3P_bounds_check :
    checkCoordBounds ex3QVerts ![-4, -6, -3, -2, -6] ![10, 4, 3, 2, 3]
      ![![0, 0, 2, 6, 1, 1, 2], ![4, 1, 5, 0, 3, 0, 5], ![0, 1, 3, 2, 2, 0, 1],
        ![1, 1, 2, 0, 0, 0, 2], ![2, 2, 7, 0, 3, 0, 4]]
      ![![7, 1, 11, 0, 6, 0, 5], ![1, 0, 4, 4, 2, 1, 0], ![3, 0, 2, 0, 1, 1, 2],
        ![1, 1, 0, 0, 2, 2, 0], ![5, 0, 0, 5, 3, 4, 1]]
      ![3, 3, 3, 3, 3] ![3, 3, 3, 3, 6] = true := by decide

private theorem ex3Q_cov (y : Fin 5 → ℤ) (hy : ∀ a : Fin 7, -1 ≤ dot5 (col5 ex3V a) y) :
    ∃ k : Fin 3, toT5 y ∈ ex3QSlices k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coordBounds5_of_check ex3Q_bounds_check hy
  have hv0 := hy 0; have hv1 := hy 1; have hv2 := hy 2
  have hv3 := hy 3; have hv5 := hy 5; have hv6 := hy 6
  simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply, Fin.sum_univ_five, ex3V_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hv0 hv1 hv2 hv3 hv5 hv6
  let k : Fin 3 := ⟨(y 0 + 1).toNat, by omega⟩
  have hk0 : (k.1 : ℤ) - 1 = y 0 := by dsimp [k]; omega
  refine ⟨k, List.mem_map.mpr ⟨(y 0, y 1, y 4, y 3, y 2), ?_, rfl⟩⟩
  rw [mem_box5]; simp only [List.mem_singleton, mem_intRange, hk0]
  exact ⟨trivial, h1, ⟨by omega, h4.2⟩, h3, ⟨by omega, by omega⟩⟩

private theorem ex3P_cov (z : Fin 5 → ℤ) (hz : ∀ b : Fin 7, -1 ≤ dot5 (col5 ex3QVerts b) z) :
    ∃ k : Fin 5, toT5 z ∈ ex3PSlices k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coordBounds5_of_check ex3P_bounds_check hz
  have hq0 := hz 0; have hq1 := hz 1; have hq2 := hz 2; have hq3 := hz 3
  have hq4 := hz 4; have hq5 := hz 5; have hq6 := hz 6
  simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply, Fin.sum_univ_five, ex3QVerts_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hq0 hq1 hq2 hq3 hq4 hq5 hq6
  let k : Fin 5 := ⟨(z 3 + 2).toNat, by omega⟩
  have hk3 : (k.1 : ℤ) - 2 = z 3 := by dsimp [k]; omega
  refine ⟨k, List.mem_map.mpr ⟨(z 3, z 2, z 1, z 4, z 0), ?_, rfl⟩⟩
  rw [mem_box5]; simp only [List.mem_singleton, mem_intRange, hk3]
  exact ⟨trivial, ⟨h2.1, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Every lattice point in `dualPolar ex3Δ` is either `0` or a column vertex of `ex3QVerts`. -/
theorem ex3Q_lattice_mem_iff (y : Fin 5 → ℤ) :
    stdIncl 5 y ∈ dualPolar ex3Δ ↔ y = 0 ∨ y ∈ columnFinset ex3QVerts :=
  dualPolar_lattice_mem_iff_of_check ex3VT_eq ex3QT_eq ex3Δ_def (ex3Q_def ▸ dualPolar_ex3Δ)
    ex3QSlices ex3Q_cov ex3_master.2.2.2.2.2.2.2.2.2 (by decide) y

private theorem ex3_slices_counts :
    Set.ncard {y : Fin 5 → ℤ | ∀ a : Fin 7, -1 ≤ dot5 (col5 ex3V a) y} = 8 ∧
      Set.ncard {z : Fin 5 → ℤ | ∀ b : Fin 7, -1 ≤ dot5 (col5 ex3QVerts b) z} = 120 ∧
      ∑ b : Fin 7, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat ex3QVerts b z} : ℤ) = 3 := by
  have hQ_nodup : ∀ k : Fin 3, (ex3QSlices k).Nodup := fun _ ↦ nodup_box5_map
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by cases h; rfl) (List.nodup_singleton _)
    (fun _ ↦ nodup_intRange _ _) (fun _ _ ↦ nodup_intRange _ _)
    (fun _ _ _ ↦ nodup_intRange _ _) (fun _ _ _ _ ↦ nodup_intRange _ _)
  have hQ_disj := disjoint_of_proj ex3QSlices (·.1) (fun k : Fin 3 ↦ (k.1 : ℤ) - 1)
    (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) (fun k t ht ↦ by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact List.mem_singleton.mp (mem_box5.mp ht').1)
  have hQ := (lattice_counts_of_sliceStats ex3V ex3VT_eq ex3QSlices hQ_nodup hQ_disj ex3Q_cov
    [(2, 0), (4, 0), (2, 0)] (by decide)).1
  have hP_nodup : ∀ k : Fin 5, (ex3PSlices k).Nodup := fun _ ↦ nodup_box5_map
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by cases h; rfl) (List.nodup_singleton _)
    (fun _ ↦ nodup_intRange _ _) (fun _ _ ↦ nodup_intRange _ _)
    (fun _ _ _ ↦ nodup_intRange _ _) (fun _ _ _ _ ↦ nodup_intRange _ _)
  have hP_disj := disjoint_of_proj ex3PSlices (·.2.2.2.1) (fun k : Fin 5 ↦ (k.1 : ℤ) - 2)
    (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) (fun k t ht ↦ by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact List.mem_singleton.mp (mem_box5.mp ht').1)
  have hP := lattice_counts_of_sliceStats ex3QVerts ex3QT_eq ex3PSlices hP_nodup hP_disj
    ex3P_cov [(7, 0), (35, 0), (59, 3), (18, 0), (1, 0)] (by decide)
  exact ⟨by simpa using hQ, by simpa using hP.1, by simpa using hP.2⟩

/-- The dual polytope `dualPolar ex3Δ` contains precisely `8` lattice points. -/
theorem latticePointCount_ex3Q : latticePointCount (stdIncl 5) (dualPolar ex3Δ) = 8 := by
  rw [ex3Δ_def, latticePointCount_primal_eq_ncard (ex3Δ_def ▸ ex3Q_def ▸ dualPolar_ex3Δ)]
  exact ex3_slices_counts.1

/-- The primal polytope `ex3Δ` contains precisely `120` lattice points. -/
theorem numLatticePoints_ex3Δ : numLatticePoints ex3Δ = 120 := by
  rw [ex3Δ_def, latticePointCount_dual_eq_ncard (ex3Δ_def ▸ isReflexivePolytope_ex3Δ)
    (ex3Δ_def ▸ ex3Q_def ▸ dualPolar_ex3Δ)]
  exact ex3_slices_counts.2.1

/-- The sum of facet-interior lattice point counts over all `7` facets of `ex3Δ` equals `3`. -/
theorem ex3_facetInterior_sum :
    ∑ b : Fin 7, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat ex3QVerts b z} : ℤ) = 3 :=
  ex3_slices_counts.2.2

end Example3

/-! ### 2. Batyrev Four-Fold Hodge Numbers and Polar Mirror Symmetry -/

section HodgeInvariants

private theorem ex3_dualFace_interiorLatticePointCount_eq_zero
    {G : Set (Fin 5 → ℝ)} (hG : IsExposed ℝ (dualPolar ex3Δ) G)
    (hproper : G ≠ dualPolar ex3Δ) (hdim : 1 ≤ affineDim G) :
    interiorLatticePointCount (stdIncl 5) G = 0 :=
  interiorLatticePointCount_eq_zero_of_only_zero_or_extreme
    isReflexivePolytope_ex3Δ.zero_mem_interior_dualPolar hG hproper hdim fun y hy ↦ by
      rcases (ex3Q_lattice_mem_iff y).mp hy with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (extremePoints_dualPolar_ex3Δ ▸ ⟨y, Finset.mem_coe.mpr hq, rfl⟩)

private theorem ex3_dualFace_ne_of_dim_lt {G : Set (Fin 5 → ℝ)}
    (hdim : affineDim G < latticeRank (stdIncl 5)) : G ≠ dualPolar ex3Δ := fun h ↦ by
  have := isReflexivePolytope_ex3Δ.polar.affineDim_eq
  rw [h] at hdim; omega

/-- Batyrev stringy Hodge number `h^{1, 1}(Z_{ex3Δ}) = 2` (`appendices.tex:241`). -/
theorem batyrevH11_ex3Δ : batyrevH11 (isIntegralLattice_stdIncl 5) ex3Δ = 2 := by
  obtain ⟨facets, codim2, _, _, hsum⟩ :=
    batyrevH11_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex3Δ
  have h1 : ∑ Γ ∈ facets, (interiorLatticePointCount (stdIncl 5) Γ.1 : ℤ) = 0 :=
    Finset.sum_eq_zero fun Γ _ ↦ by
      have hrank := latticeRank_stdIncl 5; have hdim := Γ.2.2.2
      simp [ex3_dualFace_interiorLatticePointCount_eq_zero Γ.2.1
        (ex3_dualFace_ne_of_dim_lt (by omega)) (by omega)]
  have h2 : ∑ Θ ∈ codim2,
      (interiorLatticePointCount (stdIncl 5) Θ.1 : ℤ) *
        (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5))
          (primalFace ex3Δ Θ.1) : ℤ) = 0 :=
    Finset.sum_eq_zero fun Θ _ ↦ by
      have hrank := latticeRank_stdIncl 5; have hdim := Θ.2.2.2
      simp [ex3_dualFace_interiorLatticePointCount_eq_zero Θ.2.1
        (ex3_dualFace_ne_of_dim_lt (by omega)) (by omega)]
  rw [hsum, latticePointCount_ex3Q, h1, h2, latticeRank_stdIncl 5]
  norm_num

/-- Batyrev--Dais stringy Hodge number `h^{1, 2}(Z_{ex3Δ}) = 0` (`appendices.tex:251`). -/
theorem batyrevH12Fourfold_ex3Δ : batyrevH12Fourfold (isIntegralLattice_stdIncl 5) ex3Δ = 0 := by
  obtain ⟨codim3, _, hsum⟩ :=
    batyrevH12Fourfold_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex3Δ
  rw [hsum]
  exact Finset.sum_eq_zero fun Θ _ ↦ by
    have hrank := latticeRank_stdIncl 5; have hdim := Θ.2.2.2
    simp [ex3_dualFace_interiorLatticePointCount_eq_zero Θ.2.1
      (ex3_dualFace_ne_of_dim_lt (by omega)) (by omega)]

/-- Batyrev stringy Hodge number `h^{1, 3}(Z_{ex3Δ}) = 111` (`appendices.tex:251`). -/
theorem batyrevHDual1_ex3Δ : batyrevHDual1 (isIntegralLattice_stdIncl 5) ex3Δ = 111 := by
  obtain ⟨facets, codim2, hfacets, _, hsum⟩ :=
    batyrevHDual1_eq_sum (isIntegralLattice_stdIncl 5) isReflexivePolytope_ex3Δ
  have h1 : ∑ F ∈ facets,
      (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F.1 : ℤ) = 3 := by
    have hts := sum_codim1_primal_eq_sum_isFacetIntLat isReflexivePolytope_ex3Δ
      (ex3Q_def ▸ dualPolar_ex3Δ) extremePoints_dualPolar_ex3Δ ex3QVerts_injective
    rw [tsum_eq_sum (s := facets) (fun F hF ↦ absurd (hfacets F) hF),
      ex3_facetInterior_sum] at hts
    exact hts
  have h2 : ∑ E ∈ codim2,
      (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) E.1 : ℤ) *
        (interiorLatticePointCount (stdIncl 5) (dualFace (dualPolar ex3Δ) E.1) : ℤ) = 0 :=
    Finset.sum_eq_zero fun E _ ↦ by
      have hrank := latticeRank_stdIncl 5; have hdim := E.2.2.2
      have hE_prop : E.1 ≠ ex3Δ := fun h ↦ by
        have := isReflexivePolytope_ex3Δ.affineDim_eq; rw [h] at hdim; omega
      obtain ⟨_, hG_prop, hdim_sum⟩ :=
        affineDim_add_affineDim_dualFace_add_one isReflexivePolytope_ex3Δ E.2.1 E.2.2.1 hE_prop
      simp [ex3_dualFace_interiorLatticePointCount_eq_zero
        (isExposed_dualFace isReflexivePolytope_ex3Δ E.2.1) hG_prop (by omega)]
  rw [hsum, ← numLatticePoints_def, numLatticePoints_ex3Δ, h1, h2, latticeRank_stdIncl 5]
  norm_num

/-- Batyrev--Dais stringy Hodge number `h^{2, 2}(Z_{ex3Δ}) = 496` (`appendices.tex:251`). -/
theorem batyrevH22Fourfold_ex3Δ :
    batyrevH22Fourfold (isIntegralLattice_stdIncl 5) ex3Δ = 496 := by
  rw [batyrevH22Fourfold_def, batyrevH11_ex3Δ, batyrevH12Fourfold_ex3Δ, batyrevHDual1_ex3Δ]
  norm_num

/-- Stringy topological Euler characteristic `χ(Z_{ex3Δ}) = 726` (`appendices.tex:251`). -/
theorem batyrevEulerFourfold_ex3Δ :
    batyrevEulerFourfold (isIntegralLattice_stdIncl 5) ex3Δ = 726 := by
  rw [batyrevEulerFourfold_def, batyrevH11_ex3Δ, batyrevH12Fourfold_ex3Δ, batyrevHDual1_ex3Δ]
  norm_num

/-- Complete Batyrev four-fold Hodge invariants
`(h^{1,1}, h^{1,2}, h^{1,3}, h^{2,2}, χ) = (2, 0, 111, 496, 726)` for `ex3Δ` together with polar
mirror invariants `(111, 0, 2, 496, 726)` for `evalStrongDual (Fin 5 → ℝ) '' dualPolar ex3Δ`. -/
theorem ex3_hodge_and_polar :
    let hi := isIntegralLattice_stdIncl 5
    let Δ' := evalStrongDual (Fin 5 → ℝ) '' dualPolar ex3Δ
    let hi' := isIntegralLattice_dualCharacter hi
    (batyrevH11 hi ex3Δ = 2 ∧ batyrevH12Fourfold hi ex3Δ = 0 ∧
      batyrevHDual1 hi ex3Δ = 111 ∧ batyrevH22Fourfold hi ex3Δ = 496 ∧
      batyrevEulerFourfold hi ex3Δ = 726) ∧
    (batyrevH11 hi' Δ' = 111 ∧ batyrevH12Fourfold hi' Δ' = 0 ∧
      batyrevHDual1 hi' Δ' = 2 ∧ batyrevH22Fourfold hi' Δ' = 496 ∧
      batyrevEulerFourfold hi' Δ' = 726) := by
  have hrel := footnote8_fourfold_relations (isIntegralLattice_stdIncl 5)
    isReflexivePolytope_ex3Δ (latticeRank_stdIncl 5)
  refine ⟨⟨batyrevH11_ex3Δ, batyrevH12Fourfold_ex3Δ, batyrevHDual1_ex3Δ,
      batyrevH22Fourfold_ex3Δ, batyrevEulerFourfold_ex3Δ⟩, ?_⟩
  rw [hrel.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2]
  exact ⟨batyrevHDual1_ex3Δ, batyrevH12Fourfold_ex3Δ, batyrevH11_ex3Δ,
    batyrevH22Fourfold_ex3Δ, batyrevEulerFourfold_ex3Δ⟩

end HodgeInvariants

end Papers.arxiv_2306_06159

end
