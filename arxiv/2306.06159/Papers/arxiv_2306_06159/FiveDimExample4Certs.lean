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

public import Papers.arxiv_2306_06159.FiveDimSlices

/-!
# Appendix D Example 4 Certificates and Lattice Counts (`arXiv:2306.06159v2`)

Computable reflexivity, polar duality, active-facet extreme-point certificates, primal lattice
trichotomy, lattice point counts (`12` primal, `364` dual, `27` dual facet-interior), and face
witnesses for the third 5D reflexive polytope example from Appendix D (`ex4V`, `5 × 8`) of
Berglund--He--Heyes--Hirst--Jejjala--Lukas (`arXiv:2306.06159v2`) under standard Lean axioms
(`appendices.tex:254-266`).

## Main declarations

* `ex4V`, `ex4QVerts`, `ex4Δ`, `ex4P`, `ex4Q`.
* `isReflexivePolytope_ex4Δ`, `dualPolar_ex4Δ`, `extremePoints_dualPolar_ex4Δ`,
  `isVertexMatrix_ex4V`, `extremePoints_ex4Δ`, `ex4V_injective`, `ex4QVerts_injective`,
  `ex4_activeDet5_V`, `ex4_activeDet5_Q`.
* `ex4P_lattice_trichotomy`, `numLatticePoints_ex4Δ`, `latticePointCount_ex4Q`,
  `ex4_dualFacetInterior_sum`, `ex4_face_witnesses`.
-/

public section

open Set Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding isIntegralLattice_stdIncl latticePointCount latticePointCount_def
  stdIncl
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 1. Matrix Realizations, Reflexivity, and Lattice Counts for Appendix D Example 4 -/

section Example4

/-- Vertex matrix `ex4V` (`5 × 8`) from Appendix D, third example (`appendices.tex:257-263`). -/
@[expose] def ex4V : Matrix (Fin 5) (Fin 8) ℤ :=
  Matrix.of ![![-1, 0, 2, 0, 2, -1, 0, 1], ![0, -1, 2, 0, 2, 0, 0, 0],
    ![0, 0, 0, -1, 3, 0, 2, 2], ![0, 0, 1, 0, 0, 0, -1, 0], ![-1, 1, 0, 0, 0, 0, 0, 0]]
/-- Dual-vertex matrix `ex4QVerts` (`5 × 14`) for the polar polytope `ex4Δ°`. -/
@[expose] def ex4QVerts : Matrix (Fin 5) (Fin 14) ℤ :=
  Matrix.of ![![-3, -3, -3, -3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 5, 5, -3, -3, 0, 0, 0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1],
    ![3, 3, -5, 3, 3, 3, -3, -3, -1, -1, -5, -1, -5, 3],
    ![0, 4, 4, 4, -4, 0, -1, 0, -1, 0, 0, 0, 0, 0]]
/-- The five-dimensional polytope `ex4Δ = polytopeOfMatrix ex4V`. -/
noncomputable def ex4Δ : Set (StrongDual ℝ (Fin 5 → ℝ)) := polytopeOfMatrix ex4V
/-- Primal realization `ex4P = primalPolytopeOfMatrix ex4V`. -/
noncomputable def ex4P : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex4V
/-- Dual realization `ex4Q = primalPolytopeOfMatrix ex4QVerts`. -/
noncomputable def ex4Q : Set (Fin 5 → ℝ) := primalPolytopeOfMatrix ex4QVerts
/-- Definitional unfolding of `ex4V`. -/
theorem ex4V_def : ex4V = Matrix.of ![![-1, 0, 2, 0, 2, -1, 0, 1], ![0, -1, 2, 0, 2, 0, 0, 0],
    ![0, 0, 0, -1, 3, 0, 2, 2], ![0, 0, 1, 0, 0, 0, -1, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0]] := by rfl
/-- Definitional unfolding of `ex4QVerts`. -/
theorem ex4QVerts_def : ex4QVerts = Matrix.of ![![-3, -3, -3, -3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 5, 5, -3, -3, 0, 0, 0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1],
    ![3, 3, -5, 3, 3, 3, -3, -3, -1, -1, -5, -1, -5, 3],
    ![0, 4, 4, 4, -4, 0, -1, 0, -1, 0, 0, 0, 0, 0]] := by rfl
/-- Definitional unfolding of `ex4Δ`. -/
theorem ex4Δ_def : ex4Δ = polytopeOfMatrix ex4V := by rfl
/-- Definitional unfolding of `ex4P`. -/
theorem ex4P_def : ex4P = primalPolytopeOfMatrix ex4V := by rfl
/-- Definitional unfolding of `ex4Q`. -/
theorem ex4Q_def : ex4Q = primalPolytopeOfMatrix ex4QVerts := by rfl

private def ex4VT : List T5 := [(-1, 0, 0, 0, -1), (0, -1, 0, 0, 1), (2, 2, 0, 1, 0),
  (0, 0, -1, 0, 0), (2, 2, 3, 0, 0), (-1, 0, 0, 0, 0), (0, 0, 2, -1, 0), (1, 0, 2, 0, 0)]
private def ex4QT : List T5 := [(-3, 1, 1, 3, 0), (-3, 1, 1, 3, 4), (-3, 5, 1, -5, 4),
  (-3, 5, 1, 3, 4), (1, -3, 1, 3, -4), (1, -3, 1, 3, 0), (1, 0, -1, -3, -1), (1, 0, -1, -3, 0),
  (1, 0, -1, -1, -1), (1, 0, -1, -1, 0), (1, 1, -1, -5, 0), (1, 1, -1, -1, 0),
  (1, 1, 1, -5, 0), (1, 1, 1, 3, 0)]
private theorem ex4VT_eq : colsT ex4V = ex4VT := by decide
private theorem ex4QT_eq : colsT ex4QVerts = ex4QT := by decide
private theorem ex4_certs_ok : checkCertsT ex4VT ex4QT [6, 6, 1, 12, 2, 2, 1, 2]
    [[2, 2, 0, 3, 1, -8, 0, 0], [-6, -6, 0, 3, 1, 8, 0, 0], [2, 2, 0, -5, 1, 0, 0, 0],
     [6, 6, 8, -15, -5, 0, 0, 0], [-8, 0, 0, 0, 0, 8, 0, 0]] 8
    [(2, 2, 0, 3, 1), (2, 2, 1, 2, 1), (2, 2, 3, -2, 3), (2, 2, 3, 1, 0), (0, 0, 2, 1, 1),
     (-4, -4, -2, 3, 3), (0, 1, -1, -1, 1), (0, 2, 0, 1, 1), (0, 2, 1, 0, 1), (1, -1, -1, 0, 1),
     (1, -1, -1, 1, 0), (2, -2, 1, 2, 1), (2, 0, 1, 0, 1)] [(7, 3, (4, 4, 0, 2, -3)),
     (5, 3, (4, 4, 0, 2, -3)), (4, 2, (2, 2, 3, 0, 3)), (4, 2, (2, 2, 3, 3, 0)),
     (7, 3, (4, 4, 2, -3, 0)), (5, 3, (4, 4, 2, 0, -3)), (4, 2, (0, 2, 1, 2, 1))]
    [(1, 2, 3, 4, 7), (0, 2, 3, 4, 7), (0, 1, 2, 3, 7), (0, 1, 3, 6, 7), (1, 2, 3, 4, 5),
     (0, 2, 3, 4, 5), (1, 2, 4, 5, 7), (0, 2, 4, 5, 7), (1, 4, 5, 6, 7), (0, 4, 5, 6, 7),
     (0, 1, 2, 5, 7), (0, 1, 5, 6, 7), (0, 1, 2, 3, 5), (0, 1, 3, 5, 6)] [(1, 2, 3, 5, 7),
     (0, 2, 3, 4, 6), (0, 1, 2, 4, 6), (0, 1, 2, 3, 4), (0, 1, 4, 6, 8), (4, 5, 6, 8, 10),
     (0, 1, 3, 4, 8), (0, 1, 2, 3, 6)] = true := by decide
private theorem ex4_master : MasterProp ex4V ex4QVerts :=
  master_of_checkT ex4VT_eq ex4QT_eq ex4_certs_ok

/-- `ex4Δ` is a five-dimensional reflexive polytope for `isIntegralLattice_stdIncl 5`. -/
theorem isReflexivePolytope_ex4Δ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) ex4Δ :=
  ex4_master.1
/-- The polar dual `dualPolar ex4Δ` equals `ex4Q = primalPolytopeOfMatrix ex4QVerts`. -/
theorem dualPolar_ex4Δ : dualPolar ex4Δ = ex4Q := ex4_master.2.1
/-- The extreme points of `dualPolar ex4Δ` are precisely the columns of `ex4QVerts`. -/
theorem extremePoints_dualPolar_ex4Δ : (dualPolar ex4Δ).extremePoints ℝ =
    stdIncl 5 '' (columnFinset ex4QVerts : Set (Fin 5 → ℤ)) := ex4_master.2.2.1
/-- The matrix `ex4V` is a vertex matrix for `ex4Δ`. -/
theorem isVertexMatrix_ex4V : IsVertexMatrix ex4V := ex4_master.2.2.2.1
/-- The extreme points of `ex4Δ` are precisely the dual characters of the columns of `ex4V`. -/
theorem extremePoints_ex4Δ : ex4Δ.extremePoints ℝ = dualCharacter (isIntegralLattice_stdIncl 5) ''
    (stdDotChar '' (columnFinset ex4V : Set (Fin 5 → ℤ))) := ex4_master.2.2.2.2.1
/-- The columns of `ex4V` are pairwise distinct. -/
theorem ex4V_injective : Function.Injective (columnVec ex4V) := ex4_master.2.2.2.2.2.1
/-- The columns of `ex4QVerts` are pairwise distinct. -/
theorem ex4QVerts_injective : Function.Injective (columnVec ex4QVerts) :=
  ex4_master.2.2.2.2.2.2.1
/-- Every column of `ex4V` is cut out by `5` linearly independent active dual vertices. -/
theorem ex4_activeDet5_V (a : Fin 8) : ∃ comb : Fin 5 → Fin 14,
    (∀ k : Fin 5, ∑ j : Fin 5, ex4QVerts j (comb k) * columnVec ex4V a j = -1) ∧
    (Matrix.of fun k j ↦ ex4QVerts j (comb k)).det ≠ 0 := ex4_master.2.2.2.2.2.2.2.1 a
/-- Every column of `ex4QVerts` is cut out by `5` linearly independent active primal vertices. -/
theorem ex4_activeDet5_Q (b : Fin 14) : ∃ comb : Fin 5 → Fin 8,
    (∀ k : Fin 5, ∑ j : Fin 5, ex4V j (comb k) * columnVec ex4QVerts b j = -1) ∧
    (Matrix.of fun k j ↦ ex4V j (comb k)).det ≠ 0 := ex4_master.2.2.2.2.2.2.2.2.1 b

private def ex4PSlices (k : Fin 12) : List T5 :=
  let m := ((k.1 % 3 : ℕ) : ℤ) - 1
  box5 [((k.1 / 3 : ℕ) : ℤ) - 1] (fun z0 ↦ intRange (-1) (min 3 (z0 - 3 * m + 1)))
    (fun z0 z2 ↦ intRange (max (-1) (max (z2 + m - z0 - 1) (-1 - z2 - 3 * m - z0)))
      (min 2 ((z0 + z2 + 3 * m + 1) / 3))) (fun _ _ _ ↦ [m]) (fun _ _ _ _ ↦ intRange (-1) 1)
  |>.map fun t ↦ (t.1, t.2.2.1, t.2.1, t.2.2.2.1, t.2.2.2.2)
private def ex4QPair (k : Fin 9) : ℤ × ℤ :=
  ![(1, -1), (-1, 0), (0, 0), (1, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1)] k
private def ex4QSlices (k : Fin 9) : List T5 :=
  let y0 := (ex4QPair k).1; let y2 := (ex4QPair k).2
  box5 [y0] (fun _ ↦ intRange ((-2 * y0 - 3 * y2) / 2) (2 - y0)) (fun _ _ ↦ [y2])
    (fun _ y1 _ ↦ intRange (-1 - 2 * y0 - 2 * y1) (1 + 2 * y2))
    (fun _ y1 _ _ ↦ intRange (y1 - 1) (1 - y0))
private theorem ex4P_bounds_check : checkCoordBounds ex4QVerts ![-1, -1, -1, -1, -1]
    ![2, 2, 3, 1, 1]
    ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 1, 2], ![0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0],
      ![1, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 3, 0], ![1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0]]
    ![![2, 1, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0],
      ![3, 3, 0, 0, 0, 2, 0, 4, 12, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0],
      ![1, 0, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0]]
    ![8, 8, 8, 8, 8] ![4, 4, 8, 8, 8] = true := by decide
private theorem ex4P_cov (z : Fin 5 → ℤ) (hz : ∀ b : Fin 14, -1 ≤ dot5 (col5 ex4QVerts b) z) :
    ∃ k : Fin 12, toT5 z ∈ ex4PSlices k := by
  obtain ⟨_, _, h2, _, h4⟩ := coordBounds5_of_check ex4P_bounds_check hz
  have hq5 := hz 5; have hq7 := hz 7; have hq11 := hz 11; have hq13 := hz 13
  simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply, Fin.sum_univ_five, ex4QVerts,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hq5 hq7 hq11 hq13
  let q := (z 0 + 1).toNat; let r := (z 3 + 1).toNat
  obtain ⟨hdiv, hmod⟩ := div_mod_three (q := q) (by omega : r < 3)
  refine ⟨⟨q * 3 + r, by omega⟩, List.mem_map.mpr ⟨(z 0, z 2, z 1, z 3, z 4), ?_, rfl⟩⟩
  rw [mem_box5]; dsimp only; rw [hdiv, hmod]; simp only [List.mem_singleton, mem_intRange]
  exact ⟨by omega, ⟨h2.1, by omega⟩, ⟨by omega, by omega⟩, by omega, h4⟩
private theorem ex4Q_cov (y : Fin 5 → ℤ) (hy : ∀ a : Fin 8, -1 ≤ dot5 (col5 ex4V a) y) :
    ∃ k : Fin 9, toT5 y ∈ ex4QSlices k := by
  have hv0 := hy 0; have hv1 := hy 1; have hv2 := hy 2; have hv3 := hy 3
  have hv4 := hy 4; have hv5 := hy 5; have hv6 := hy 6; have hv7 := hy 7
  simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply, Fin.sum_univ_five, ex4V,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7
  obtain ⟨k, _, hk⟩ := List.mem_map.mp (show (y 0, y 2) ∈ (List.finRange 9).map ex4QPair by
    rw [show (List.finRange 9).map ex4QPair = [(1, -1), (-1, 0), (0, 0), (1, 0), (-3, 1),
      (-2, 1), (-1, 1), (0, 1), (1, 1)] by decide]; simp; omega)
  refine ⟨k, ?_⟩; rw [show toT5 y = (y 0, y 1, y 2, y 3, y 4) from rfl, ex4QSlices, mem_box5]
  simp only [List.mem_singleton, mem_intRange, hk]
  exact ⟨trivial, ⟨by omega, by omega⟩, trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Every lattice point in `ex4Δ` is either `0`, a column vertex of `ex4V`, or one of
`![0, 0, 1, 0, 0]`, `![1, 1, 1, 0, 0]`, `![1, 1, 2, 0, 0]`. -/
theorem ex4P_lattice_trichotomy (z : Fin 5 → ℤ)
    (hz : dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z) ∈ ex4Δ) :
    z = 0 ∨ z ∈ columnFinset ex4V ∨ z = ![0, 0, 1, 0, 0] ∨
      z = ![1, 1, 1, 0, 0] ∨ z = ![1, 1, 2, 0, 0] := by
  have hz' : ∀ b : Fin 14, -1 ≤ dot5 (col5 ex4QVerts b) z := by
    rw [← mem_primalPolytopeOfMatrix_iff_forall_dual (ex4Δ_def ▸ isReflexivePolytope_ex4Δ)
      (ex4Δ_def ▸ ex4Q_def ▸ dualPolar_ex4Δ), ex4Δ_def, polytopeOfMatrix_def,
      ← stdDotEquiv_stdIncl] at *; exact ((stdDotEquiv 5).injective.mem_set_image).mp hz
  obtain ⟨k, hk⟩ := ex4P_cov z hz'
  have hcheck : (List.finRange 12).all (fun k ↦ ((ex4PSlices k).filter (isValidT ex4QT)).all
      (fun t ↦ t == (0, 0, 0, 0, 0) || ex4VT.contains t || t == (0, 0, 1, 0, 0) ||
        t == (1, 1, 1, 0, 0) || t == (1, 1, 2, 0, 0))) = true := by decide
  simp only [← ex4QT_eq, ← ex4VT_eq, List.all_eq_true, List.mem_finRange, List.mem_filter,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, true_implies] at hcheck
  rcases hcheck k (toT5 z) ⟨hk, (isValidT_iff ex4QVerts z).mpr hz'⟩ with (((h | hv) | h) | h) | h
  · exact Or.inl (toT5_injective h)
  · obtain ⟨a, ha⟩ := (mem_colsT_iff ex4V (toT5 z)).mp hv; exact Or.inr <| Or.inl <|
      mem_columnFinset.mpr ⟨a, by rw [← col5_eq_columnVec, toT5_injective ha]⟩
  · exact Or.inr <| Or.inr <| Or.inl (toT5_injective h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (toT5_injective h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr (toT5_injective h)

private theorem ex4Q_stat0 : sliceStats ex4VT (ex4QSlices 0) = (11, 0) := by decide
private theorem ex4Q_stat1 : sliceStats ex4VT (ex4QSlices 1) = (26, 1) := by decide
private theorem ex4Q_stat2 : sliceStats ex4VT (ex4QSlices 2) = (26, 10) := by decide
private theorem ex4Q_stat3 : sliceStats ex4VT (ex4QSlices 3) = (26, 1) := by decide
private theorem ex4Q_stat4 : sliceStats ex4VT (ex4QSlices 4) = (55, 0) := by decide
private theorem ex4Q_stat5 : sliceStats ex4VT (ex4QSlices 5) = (55, 5) := by decide
private theorem ex4Q_stat6 : sliceStats ex4VT (ex4QSlices 6) = (55, 5) := by decide
private theorem ex4Q_stat7 : sliceStats ex4VT (ex4QSlices 7) = (55, 5) := by decide
private theorem ex4Q_stat8 : sliceStats ex4VT (ex4QSlices 8) = (55, 0) := by decide
private theorem ex4_slices_counts :
    Set.ncard {z : Fin 5 → ℤ | ∀ b : Fin 14, -1 ≤ dot5 (col5 ex4QVerts b) z} = 12 ∧
      Set.ncard {y : Fin 5 → ℤ | ∀ a : Fin 8, -1 ≤ dot5 (col5 ex4V a) y} = 364 ∧
      ∑ a : Fin 8, (Set.ncard {y : Fin 5 → ℤ | IsFacetIntLat ex4V a y} : ℤ) = 27 := by
  have hP := (lattice_counts_of_sliceStats ex4QVerts ex4QT_eq ex4PSlices (fun _ ↦ nodup_box5_map
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by cases h; rfl) (List.nodup_singleton _)
    (fun _ ↦ nodup_intRange _ _) (fun _ _ ↦ nodup_intRange _ _)
    (fun _ _ _ ↦ List.nodup_singleton _) (fun _ _ _ _ ↦ nodup_intRange _ _)) (disjoint_of_proj
    ex4PSlices (fun t ↦ (t.1, t.2.2.2.1)) (fun k : Fin 12 ↦ (((k.1 / 3 : ℕ) : ℤ) - 1,
      ((k.1 % 3 : ℕ) : ℤ) - 1)) (fun _ _ h ↦ by
        rw [Prod.ext_iff] at h; exact Fin.ext (by dsimp at h; omega))
    fun k t ht ↦ by
      obtain ⟨_, ht', rfl⟩ := List.mem_map.mp ht; have hm := mem_box5.mp ht'
      exact Prod.ext (List.mem_singleton.mp hm.1) (List.mem_singleton.mp hm.2.2.2.1))
    ex4P_cov [(0, 0), (2, 0), (0, 0), (1, 0), (4, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0),
      (1, 0), (1, 0)] (by decide)).1
  have hQ_stats : (List.finRange 9).map (fun k ↦ sliceStats ex4VT (ex4QSlices k)) =
      [(11, 0), (26, 1), (26, 10), (26, 1), (55, 0), (55, 5), (55, 5), (55, 5), (55, 0)] := by
    change [sliceStats ex4VT (ex4QSlices 0), sliceStats ex4VT (ex4QSlices 1),
      sliceStats ex4VT (ex4QSlices 2), sliceStats ex4VT (ex4QSlices 3),
      sliceStats ex4VT (ex4QSlices 4), sliceStats ex4VT (ex4QSlices 5),
      sliceStats ex4VT (ex4QSlices 6), sliceStats ex4VT (ex4QSlices 7),
      sliceStats ex4VT (ex4QSlices 8)] = _
    rw [ex4Q_stat0, ex4Q_stat1, ex4Q_stat2, ex4Q_stat3, ex4Q_stat4, ex4Q_stat5, ex4Q_stat6,
      ex4Q_stat7, ex4Q_stat8]
  have hQ := lattice_counts_of_sliceStats ex4V ex4VT_eq ex4QSlices (fun _ ↦ nodup_box5
    (List.nodup_singleton _) (fun _ ↦ nodup_intRange _ _) (fun _ _ ↦ List.nodup_singleton _)
    (fun _ _ _ ↦ nodup_intRange _ _) (fun _ _ _ _ ↦ nodup_intRange _ _)) (disjoint_of_proj
    ex4QSlices (fun t ↦ (t.1, t.2.2.1)) ex4QPair (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [ex4QPair]) fun k t ht ↦
        Prod.ext (List.mem_singleton.mp (mem_box5.mp ht).1)
          (List.mem_singleton.mp (mem_box5.mp ht).2.2.1))
    ex4Q_cov [(11, 0), (26, 1), (26, 10), (26, 1), (55, 0), (55, 5), (55, 5), (55, 5), (55, 0)]
    hQ_stats
  exact ⟨by simpa using hP, by simpa using hQ.1, by simpa using hQ.2⟩

/-- The primal polytope `ex4Δ` contains precisely `12` lattice points. -/
theorem numLatticePoints_ex4Δ : numLatticePoints ex4Δ = 12 := by
  rw [ex4Δ_def, latticePointCount_dual_eq_ncard (ex4Δ_def ▸ isReflexivePolytope_ex4Δ)
    (ex4Δ_def ▸ ex4Q_def ▸ dualPolar_ex4Δ)]; exact ex4_slices_counts.1
/-- The dual polytope `dualPolar ex4Δ` contains precisely `364` lattice points. -/
theorem latticePointCount_ex4Q : latticePointCount (stdIncl 5) (dualPolar ex4Δ) = 364 := by
  rw [ex4Δ_def, latticePointCount_primal_eq_ncard (ex4Δ_def ▸ ex4Q_def ▸ dualPolar_ex4Δ)]
  exact ex4_slices_counts.2.1
/-- Sum of facet-interior lattice counts over all `8` facets of `dualPolar ex4Δ` is `27`. -/
theorem ex4_dualFacetInterior_sum :
    ∑ a : Fin 8, (Set.ncard {y : Fin 5 → ℤ | IsFacetIntLat ex4V a y} : ℤ) = 27 :=
  ex4_slices_counts.2.2

/-- Explicit columns of `ex4V` and `ex4QVerts`, barycentric relations for the three non-vertex
lattice points of `ex4Δ`, and nonnegativity witnesses outside `{0, 1, 4, 5}` for `![1,1,1,0,0]`. -/
theorem ex4_face_witnesses :
    (columnVec ex4V 0 = ![-1, 0, 0, 0, -1] ∧ columnVec ex4V 1 = ![0, -1, 0, 0, 1] ∧
      columnVec ex4V 2 = ![2, 2, 0, 1, 0] ∧ columnVec ex4V 3 = ![0, 0, -1, 0, 0] ∧
      columnVec ex4V 4 = ![2, 2, 3, 0, 0] ∧ columnVec ex4V 5 = ![-1, 0, 0, 0, 0] ∧
      columnVec ex4V 6 = ![0, 0, 2, -1, 0] ∧ columnVec ex4V 7 = ![1, 0, 2, 0, 0]) ∧
    (columnVec ex4QVerts 0 = ![-3, 1, 1, 3, 0] ∧ columnVec ex4QVerts 1 = ![-3, 1, 1, 3, 4] ∧
      columnVec ex4QVerts 4 = ![1, -3, 1, 3, -4] ∧ columnVec ex4QVerts 5 = ![1, -3, 1, 3, 0] ∧
      columnVec ex4QVerts 6 = ![1, 0, -1, -3, -1] ∧ columnVec ex4QVerts 7 = ![1, 0, -1, -3, 0] ∧
      columnVec ex4QVerts 8 = ![1, 0, -1, -1, -1] ∧ columnVec ex4QVerts 10 = ![1, 1, -1, -5, 0]) ∧
    (columnVec ex4V 5 + columnVec ex4V 7 = (2 : ℤ) • ![0, 0, 1, 0, 0] ∧
      (2 : ℤ) • columnVec ex4V 4 + columnVec ex4V 5 + columnVec ex4V 7 =
        (4 : ℤ) • ![1, 1, 2, 0, 0] ∧
      columnVec ex4V 2 + columnVec ex4V 3 + columnVec ex4V 4 + columnVec ex4V 6 =
        (4 : ℤ) • ![1, 1, 1, 0, 0]) ∧
    (∀ b : Fin 14, b ≠ 0 → b ≠ 1 → b ≠ 4 → b ≠ 5 →
      0 ≤ ∑ j : Fin 5, ex4QVerts j b * ![1, 1, 1, 0, 0] j) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals first | (simp only [← col5_eq_columnVec]; exact toT5_injective (by decide)) | decide

end Example4

end Papers.arxiv_2306_06159

end
