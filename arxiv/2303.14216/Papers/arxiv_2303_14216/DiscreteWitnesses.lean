/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14216.LogDensitySolvability
public import Papers.arxiv_2303_14216.MixedRT0Scheme
public import Papers.arxiv_2303_14216.SimplexEdgeWeights

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Concrete Mesh Witnesses and Erratum Counterexamples for `arXiv:2303.14216`

Concrete non-degenerate simplicial triangulations (`SimplicialMesh`) in dimensions $d = 1$ and
$d = 2$, joint satisfaction of the discrete scheme and Delaunay/CFL hypotheses, and a compiling 2D
obtuse Delaunay boundary-edge counterexample for Arjun Vijaywargiya and Guosheng Fu, *Two Finite
Element Approaches for the Porous Medium Equation that are Positivity Preserving and Energy Stable*
(`arXiv:2303.14216`, `main.tex`).

## Main declarations

All declarations reside in `Papers.«arxiv-2303.14216»`:

- **1D unit-interval mesh & log-density witnesses**: `unitIntervalPt0`, `unitIntervalPt1`,
  `unitIntervalSimplex1D`, `unitIntervalMesh1D`, `unitIntervalMesh1D_isDelaunay`,
  `unitIntervalMesh1D_totalEdgeWeight_pos`, `unitIntervalMesh1D_isLogDensityInitial`,
  `unitIntervalMesh1D_isLogDensityStep`, `unitIntervalMesh1D_existsUnique_logDensityStep`.
- **2D two-triangle Delaunay square mesh & joint scheme witnesses**: `squarePt00`, `squarePt10`,
  `squarePt01`, `squarePt11`, `lowerUnitTriangle2D`, `upperUnitTriangle2D`,
  `unitSquareDomain2D`, `unitSquareMesh2D`, `unitSquareMesh2D_card_elems`,
  `unitSquareMesh2D_isDelaunay`, `unitSquareMesh2D_totalEdgeWeight_nonneg`,
  `unitSquareMesh2D_isSemiDiscreteLogDensity`, `unitSquareMesh2D_isLogDensityInitial`,
  `unitSquareMesh2D_isLogDensityStep`, `unitSquareMesh2D_isSemiDiscreteMixedRT0`,
  `unitSquareMesh2D_isMixedRT0Step`, `unitSquareMesh2D_satisfiesMixedCFL`.
- **2D obtuse Delaunay counterexample (`\label{thm:bdd}` erratum)**: `obtusePt0`, `obtusePt1`,
  `obtusePt2`, `obtuseTriangle2D`, `obtuseMesh2D`, `obtuseMesh2D_isDelaunay`,
  `obtuseMesh2D_totalEdgeWeight_neg`, `obtuseMesh2D_not_forall_totalEdgeWeight_nonneg`.

## Source correspondence

- `main.tex`, Sections 2–3 (Section 2.1, (5), (6), (7), Theorem 2.3, (28), (30),
  Theorem 3.1, Theorem 3.2).

## Formalization notes

- **Uniform boundedness hypothesis (Theorem 2.3, lines 385–425)**: `obtuseMesh2D` is a
  single-triangle 2D mesh satisfying `obtuseMesh2D.IsDelaunay`, while its longest boundary edge
  `s(obtusePt0, obtusePt1)` has strictly negative assembled weight
  `obtuseMesh2D.totalEdgeWeight s(obtusePt0, obtusePt1) < 0`.
- `main.tex` line 597 prints $\varphi_E(\boldsymbol{\alpha})$ instead
  of $\hat{\rho}_h^{n-1}$ in (35b), and omits $1 < m$, $0 < \Delta t$, and
  nonnegativity hypotheses in Theorem 3.1 (`unitSquareMesh2D_isMixedRT0Step` and
  `unitSquareMesh2D_satisfiesMixedCFL` jointly instantiate the repaired theorem hypotheses).
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ### 1. Concrete 1D Unit-Interval Mesh and Log-Density Witnesses -/

section UnitInterval1D

/-- Left endpoint `0` in `ℝ^1`. -/
noncomputable def unitIntervalPt0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]

/-- Right endpoint `1` in `ℝ^1`. -/
noncomputable def unitIntervalPt1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private lemma affineIndependent_unitInterval1D :
    AffineIndependent ℝ ![unitIntervalPt0, unitIntervalPt1] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2), Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g ⟨1, by decide⟩ • (unitIntervalPt1 -ᵥ unitIntervalPt0) = 0 := by
    have h1 : (∑ j : {x : Fin 2 // x ≠ 0},
        g j • (![unitIntervalPt0, unitIntervalPt1] j.1 -ᵥ ![unitIntervalPt0, unitIntervalPt1] 0)) =
        g ⟨1, by decide⟩ • (unitIntervalPt1 -ᵥ unitIntervalPt0) := by
      refine Finset.sum_eq_single (⟨1, by decide⟩ : {x : Fin 2 // x ≠ 0}) ?_
        (fun h ↦ absurd (Finset.mem_univ _) h)
      intro b _ hb
      exfalso; apply hb; ext
      rcases b with ⟨val, prop⟩
      fin_cases val
      · exact absurd rfl prop
      · rfl
    rwa [h1] at hg
  have h0 : (g ⟨1, by decide⟩ • (unitIntervalPt1 -ᵥ unitIntervalPt0)) 0 = 0 := by rw [hsum]; rfl
  simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, unitIntervalPt1, unitIntervalPt0,
    Matrix.cons_val_zero, sub_zero, smul_eq_mul, mul_one] at h0
  rcases i with ⟨val, prop⟩
  fin_cases val
  · exact absurd rfl prop
  · exact h0

/-- The unit interval `[0, 1]` as a nondegenerate 1-simplex in `ℝ^1`. -/
noncomputable def unitIntervalSimplex1D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨![unitIntervalPt0, unitIntervalPt1], affineIndependent_unitInterval1D⟩

/-- Single-element conforming Delaunay mesh on `(0, 1) ⊆ ℝ^1`. -/
noncomputable def unitIntervalMesh1D :
    SimplicialMesh (interior unitIntervalSimplex1D.closedSimplex) :=
  SimplicialMesh.ofSimplex unitIntervalSimplex1D

/-- `unitIntervalMesh1D` satisfies `SimplicialMesh.IsDelaunay`. -/
theorem unitIntervalMesh1D_isDelaunay : unitIntervalMesh1D.IsDelaunay :=
  SimplicialMesh.isDelaunay_ofSimplex unitIntervalSimplex1D

/-- Every edge of `unitIntervalMesh1D` has strictly positive assembled edge weight. -/
theorem unitIntervalMesh1D_totalEdgeWeight_pos
    {e : Sym2 (EuclideanSpace ℝ (Fin 1))} (he : e ∈ unitIntervalMesh1D.edges) :
    0 < unitIntervalMesh1D.totalEdgeWeight e := by
  obtain ⟨K, hK, i, j, hij, rfl⟩ := (unitIntervalMesh1D.mem_edges_iff e).mp he
  have hKeq : K = unitIntervalSimplex1D := by
    simpa [unitIntervalMesh1D] using hK
  subst hKeq
  have htot : unitIntervalMesh1D.totalEdgeWeight
      s(unitIntervalSimplex1D.points i, unitIntervalSimplex1D.points j) =
      localEdgeWeight unitIntervalSimplex1D
        s(unitIntervalSimplex1D.points i, unitIntervalSimplex1D.points j) := by
    rw [SimplicialMesh.totalEdgeWeight_def, unitIntervalMesh1D, SimplicialMesh.elems_ofSimplex,
      Finset.sum_singleton]
  rw [htot]
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · change 0 < localEdgeWeight unitIntervalSimplex1D
      s(unitIntervalSimplex1D.points 0, unitIntervalSimplex1D.points 1)
    rw [localEdgeWeight_dim_one]
    exact inv_pos.mpr unitIntervalSimplex1D.volume_pos
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

/-- The uniform density `ρ₀ ≡ 1` and `u₀ ≡ 0` satisfy `IsLogDensityInitial` on
`unitIntervalMesh1D`. -/
theorem unitIntervalMesh1D_isLogDensityInitial :
    IsLogDensityInitial unitIntervalMesh1D (fun _ ↦ 1) (fun _ ↦ 0) :=
  ⟨unitIntervalMesh1D.p1Space.zero_mem, fun _ _ ↦ ⟨zero_lt_one, Real.log_one.symm⟩⟩

/-- Constant `u ≡ 0` is a fixed-point step of the mass-lumped, edge-stiffness log-density scheme
on `unitIntervalMesh1D`. -/
theorem unitIntervalMesh1D_isLogDensityStep :
    IsLogDensityStep unitIntervalMesh1D unitIntervalMesh1D.lumpedMass
      unitIntervalMesh1D.edgeStiffness 2 1 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨unitIntervalMesh1D.p1Space.zero_mem, unitIntervalMesh1D.p1Space.zero_mem, fun v _ ↦ ?_⟩
  have hM : unitIntervalMesh1D.lumpedMass
      (fun x ↦ (Real.exp ((fun _ ↦ (0 : ℝ)) x) - Real.exp ((fun _ ↦ (0 : ℝ)) x)) / 1) v = 0 := by
    rw [SimplicialMesh.lumpedMass_def]; simp
  have hA : unitIntervalMesh1D.edgeStiffness
      (fun x ↦ (2 : ℝ) * Real.exp (2 * (fun _ ↦ (0 : ℝ)) x)) (fun _ ↦ 0) v = 0 := by
    rw [SimplicialMesh.edgeStiffness_def]; simp
  rw [hM, hA, add_zero]

/-- Jointly instantiated unique solvability witness for `unitIntervalMesh1D`. -/
theorem unitIntervalMesh1D_existsUnique_logDensityStep :
    ∃! uNext, IsLogDensityStep unitIntervalMesh1D unitIntervalMesh1D.lumpedMass
      unitIntervalMesh1D.edgeStiffness 2 1 (fun _ ↦ 0) uNext :=
  existsUnique_logDensityStep_edgeStiffness unitIntervalMesh1D zero_le_two zero_lt_one
    (fun _ he ↦ (unitIntervalMesh1D_totalEdgeWeight_pos he).le)
    unitIntervalMesh1D.p1Space.zero_mem

end UnitInterval1D

/-! ### 2. Concrete 2D Two-Triangle Delaunay Mesh and Joint Scheme Witnesses -/

section UnitSquare2D

/-- Corner `(0, 0)` of the unit square in `ℝ^2`. -/
noncomputable def squarePt00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Corner `(1, 0)` of the unit square in `ℝ^2`. -/
noncomputable def squarePt10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Corner `(0, 1)` of the unit square in `ℝ^2`. -/
noncomputable def squarePt01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Corner `(1, 1)` of the unit square in `ℝ^2`. -/
noncomputable def squarePt11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private lemma sum_fin3_ne_zero {M : Type*} [AddCommMonoid M] (f : {x : Fin 3 // x ≠ 0} → M) :
    (∑ j : {x : Fin 3 // x ≠ 0}, f j) = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  have heq : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨val, prop⟩
    fin_cases val
    · exact absurd rfl prop
    · simp
    · simp
  rw [heq, Finset.sum_pair (by decide)]

private lemma affineIndependent_fin3_2d (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hdet : ∀ a b : ℝ,
      a * (p₁ 0 - p₀ 0) + b * (p₂ 0 - p₀ 0) = 0 →
      a * (p₁ 1 - p₀ 1) + b * (p₂ 1 - p₀ 1) = 0 → a = 0 ∧ b = 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  rw [sum_fin3_ne_zero] at hg
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hg
  have h0 : (g ⟨1, by decide⟩ • (p₁ -ᵥ p₀) + g ⟨2, by decide⟩ • (p₂ -ᵥ p₀)) 0 = 0 := by
    rw [hg]; rfl
  have h1 : (g ⟨1, by decide⟩ • (p₁ -ᵥ p₀) + g ⟨2, by decide⟩ • (p₂ -ᵥ p₀)) 1 = 0 := by
    rw [hg]; rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul] at h0 h1
  obtain ⟨hg1, hg2⟩ := hdet _ _ h0 h1
  rcases i with ⟨val, prop⟩
  fin_cases val
  · exact absurd rfl prop
  · exact hg1
  · exact hg2

private lemma affineIndependent_lower2D :
    AffineIndependent ℝ ![squarePt00, squarePt10, squarePt01] :=
  affineIndependent_fin3_2d squarePt00 squarePt10 squarePt01 fun a b h0 h1 ↦ by
    simp only [squarePt10, squarePt01, squarePt00, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩

private lemma affineIndependent_upper2D :
    AffineIndependent ℝ ![squarePt11, squarePt01, squarePt10] :=
  affineIndependent_fin3_2d squarePt11 squarePt01 squarePt10 fun a b h0 h1 ↦ by
    simp only [squarePt11, squarePt01, squarePt10, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, sub_self, mul_neg, mul_one, mul_zero, add_zero, zero_add,
      neg_eq_zero] at h0 h1
    exact ⟨h0, h1⟩

/-- Lower-left right triangle `conv{(0,0), (1,0), (0,1)}` in `ℝ^2`. -/
noncomputable def lowerUnitTriangle2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![squarePt00, squarePt10, squarePt01], affineIndependent_lower2D⟩

/-- Upper-right right triangle `conv{(1,1), (0,1), (1,0)}` in `ℝ^2`. -/
noncomputable def upperUnitTriangle2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![squarePt11, squarePt01, squarePt10], affineIndependent_upper2D⟩

private lemma lowerUnitTriangle2D_ne_upper : lowerUnitTriangle2D ≠ upperUnitTriangle2D := by
  intro h
  have h0 : lowerUnitTriangle2D.points 0 = upperUnitTriangle2D.points 0 :=
    congrFun (congrArg Affine.Simplex.points h) 0
  have hc : (0 : ℝ) = 1 := congrFun (congrArg WithLp.ofLp h0) 0
  norm_num at hc

private lemma lower_barycentric_eq (x : EuclideanSpace ℝ (Fin 2)) :
    lowerUnitTriangle2D.barycentricAffine 0 x = 1 - x 0 - x 1 ∧
    lowerUnitTriangle2D.barycentricAffine 1 x = x 0 ∧
    lowerUnitTriangle2D.barycentricAffine 2 x = x 1 := by
  have hw := lowerUnitTriangle2D.sum_barycentricAffine x
  have hpt := eq_sum_barycentricAffine_smul lowerUnitTriangle2D x
  have hx0 : x 0 = lowerUnitTriangle2D.barycentricAffine 1 x := by
    have h := congrFun (congrArg WithLp.ofLp hpt) 0
    rw [Fin.sum_univ_three] at h
    simpa [lowerUnitTriangle2D, squarePt00, squarePt10, squarePt01] using h.symm
  have hx1 : x 1 = lowerUnitTriangle2D.barycentricAffine 2 x := by
    have h := congrFun (congrArg WithLp.ofLp hpt) 1
    rw [Fin.sum_univ_three] at h
    simpa [lowerUnitTriangle2D, squarePt00, squarePt10, squarePt01] using h.symm
  rw [Fin.sum_univ_three] at hw
  exact ⟨by linarith, hx0.symm, hx1.symm⟩

private lemma upper_barycentric_eq (x : EuclideanSpace ℝ (Fin 2)) :
    upperUnitTriangle2D.barycentricAffine 0 x = x 0 + x 1 - 1 ∧
    upperUnitTriangle2D.barycentricAffine 1 x = 1 - x 0 ∧
    upperUnitTriangle2D.barycentricAffine 2 x = 1 - x 1 := by
  have hw := upperUnitTriangle2D.sum_barycentricAffine x
  have hpt := eq_sum_barycentricAffine_smul upperUnitTriangle2D x
  have hx0 : x 0 = upperUnitTriangle2D.barycentricAffine 0 x +
      upperUnitTriangle2D.barycentricAffine 2 x := by
    have h := congrFun (congrArg WithLp.ofLp hpt) 0
    rw [Fin.sum_univ_three] at h
    simpa [upperUnitTriangle2D, squarePt11, squarePt01, squarePt10] using h.symm
  have hx1 : x 1 = upperUnitTriangle2D.barycentricAffine 0 x +
      upperUnitTriangle2D.barycentricAffine 1 x := by
    have h := congrFun (congrArg WithLp.ofLp hpt) 1
    rw [Fin.sum_univ_three] at h
    simpa [upperUnitTriangle2D, squarePt11, squarePt01, squarePt10] using h.symm
  rw [Fin.sum_univ_three] at hw
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_lowerClosedSimplex_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lowerUnitTriangle2D.closedSimplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [mem_closedSimplex_iff_barycentricAffine_nonneg]
  obtain ⟨hb0, hb1, hb2⟩ := lower_barycentric_eq x
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩ i
    fin_cases i
    · change 0 ≤ lowerUnitTriangle2D.barycentricAffine 0 x; linarith
    · change 0 ≤ lowerUnitTriangle2D.barycentricAffine 1 x; linarith
    · change 0 ≤ lowerUnitTriangle2D.barycentricAffine 2 x; linarith

private lemma mem_upperClosedSimplex_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ upperUnitTriangle2D.closedSimplex ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
  rw [mem_closedSimplex_iff_barycentricAffine_nonneg]
  obtain ⟨hb0, hb1, hb2⟩ := upper_barycentric_eq x
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩ i
    fin_cases i
    · change 0 ≤ upperUnitTriangle2D.barycentricAffine 0 x; linarith
    · change 0 ≤ upperUnitTriangle2D.barycentricAffine 1 x; linarith
    · change 0 ≤ upperUnitTriangle2D.barycentricAffine 2 x; linarith

private lemma union_closedSimplex_eq_unitSquare :
    lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  ext x
  simp only [Set.mem_union, mem_lowerClosedSimplex_iff, mem_upperClosedSimplex_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩) <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h01, h10, h11⟩
    by_cases hsum : x 0 + x 1 ≤ 1
    · exact Or.inl ⟨h00, h10, hsum⟩
    · exact Or.inr ⟨h01, h11, le_of_not_ge hsum⟩

private lemma interior_lower_subset :
    interior lowerUnitTriangle2D.closedSimplex ⊆ {x | x 0 + x 1 < 1} := by
  intro x hx
  rw [mem_interior_closedSimplex_iff_barycentricAffine_pos] at hx
  obtain ⟨hb0, _, _⟩ := lower_barycentric_eq x
  have h0 := hx 0
  change x 0 + x 1 < 1
  linarith

private lemma interior_upper_subset :
    interior upperUnitTriangle2D.closedSimplex ⊆ {x | 1 < x 0 + x 1} := by
  intro x hx
  rw [mem_interior_closedSimplex_iff_barycentricAffine_pos] at hx
  obtain ⟨hb0, _, _⟩ := upper_barycentric_eq x
  have h0 := hx 0
  change 1 < x 0 + x 1
  linarith

private lemma range_inter_unitTriangles :
    Set.range lowerUnitTriangle2D.points ∩ Set.range upperUnitTriangle2D.points =
      {squarePt10, squarePt01} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
    lowerUnitTriangle2D, upperUnitTriangle2D, Matrix.cons_val_zero,
    IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h00_11 : squarePt11 ≠ squarePt00 := by
    intro h; have hc := congrFun (congrArg WithLp.ofLp h) 0; simp [squarePt00, squarePt11] at hc
  have h00_01 : ![squarePt11, squarePt01, squarePt10] (Fin.succ 0) ≠ squarePt00 := by
    intro h; have hc := congrFun (congrArg WithLp.ofLp h) 1; simp [squarePt00, squarePt01] at hc
  have h00_10 : ![squarePt11, squarePt01, squarePt10] (Fin.succ 0).succ ≠ squarePt00 := by
    intro h; have hc := congrFun (congrArg WithLp.ofLp h) 0; simp [squarePt00, squarePt10] at hc
  constructor
  · rintro ⟨rfl | rfl | rfl, h | h | h⟩
    · exact absurd h h00_11
    · exact absurd h h00_01
    · exact absurd h h00_10
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

private lemma inter_closedSimplex_eq_convexHull :
    lowerUnitTriangle2D.closedSimplex ∩ upperUnitTriangle2D.closedSimplex =
      convexHull ℝ {squarePt10, squarePt01} := by
  ext x
  simp only [Set.mem_inter_iff, mem_lowerClosedSimplex_iff, mem_upperClosedSimplex_iff,
    convexHull_pair]
  constructor
  · rintro ⟨⟨h0, h1, hle⟩, ⟨_, _, hge⟩⟩
    have hsum : x 0 + x 1 = 1 := le_antisymm hle hge
    refine ⟨x 0, x 1, h0, h1, hsum, ?_⟩
    ext i; fin_cases i <;> simp [squarePt10, squarePt01]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, squarePt10, squarePt01, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    refine ⟨⟨ha, hb, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- Open unit square `(0, 1)^2 ⊆ ℝ^2` formed as the interior of the two-triangle union. -/
noncomputable def unitSquareDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex)

private lemma closure_unitSquareDomain2D :
    closure unitSquareDomain2D =
      lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex := by
  have hconv : Convex ℝ
      (lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex) := by
    rw [union_closedSimplex_eq_unitSquare]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hne : (interior
      (lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    refine ⟨p, interior_mono Set.subset_union_left ?_⟩
    rw [mem_interior_closedSimplex_iff_barycentricAffine_pos]
    obtain ⟨hb0, hb1, hb2⟩ := lower_barycentric_eq p
    have hp0 : p 0 = 1 / 4 := rfl
    have hp1 : p 1 = 1 / 4 := rfl
    intro i; fin_cases i
    · change 0 < lowerUnitTriangle2D.barycentricAffine 0 p; linarith
    · change 0 < lowerUnitTriangle2D.barycentricAffine 1 p; linarith
    · change 0 < lowerUnitTriangle2D.barycentricAffine 2 p; linarith
  have hcl : IsClosed (lowerUnitTriangle2D.closedSimplex ∪ upperUnitTriangle2D.closedSimplex) :=
    lowerUnitTriangle2D.isClosed_closedSimplex.union upperUnitTriangle2D.isClosed_closedSimplex
  exact (Convex.closure_interior_eq_closure_of_nonempty_interior hconv hne).trans hcl.closure_eq

/-- Conforming two-triangle Delaunay triangulation of the unit square `(0, 1)^2 ⊆ ℝ^2`. -/
noncomputable def unitSquareMesh2D : SimplicialMesh unitSquareDomain2D where
  elems := by classical exact {lowerUnitTriangle2D, upperUnitTriangle2D}
  elems_nonempty := by classical exact Finset.insert_nonempty _ _
  cover := by
    classical
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, closure_unitSquareDomain2D]
  disjoint_interiors := by
    classical
    intro K₁ h₁ K₂ h₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact hne rfl
    · have ha := interior_lower_subset hx₁
      have hb := interior_upper_subset hx₂
      change x 0 + x 1 < 1 at ha
      change 1 < x 0 + x 1 at hb
      linarith
    · have ha := interior_upper_subset hx₁
      have hb := interior_lower_subset hx₂
      change 1 < x 0 + x 1 at ha
      change x 0 + x 1 < 1 at hb
      linarith
    · exact hne rfl
  inter_eq_convexHull := by
    classical
    intro K₁ h₁ K₂ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rw [Set.inter_self, Set.inter_self, Affine.Simplex.closedSimplex_def]
    · rw [inter_closedSimplex_eq_convexHull, range_inter_unitTriangles]
    · rw [Set.inter_comm, inter_closedSimplex_eq_convexHull, Set.inter_comm,
        range_inter_unitTriangles]
    · rw [Set.inter_self, Set.inter_self, Affine.Simplex.closedSimplex_def]

private lemma unitSquareMesh2D_elems :
    unitSquareMesh2D.elems = by classical exact {lowerUnitTriangle2D, upperUnitTriangle2D} := by
  classical rfl

/-- `unitSquareMesh2D` has 2 triangular elements. -/
theorem unitSquareMesh2D_card_elems : unitSquareMesh2D.elems.card = 2 := by
  classical
  rw [unitSquareMesh2D_elems]
  exact Finset.card_pair lowerUnitTriangle2D_ne_upper

private noncomputable def squareMidpoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

private lemma dist_squareMidpoint_corners :
    dist squareMidpoint squarePt00 = Real.sqrt (1 / 2) ∧
    dist squareMidpoint squarePt10 = Real.sqrt (1 / 2) ∧
    dist squareMidpoint squarePt01 = Real.sqrt (1 / 2) ∧
    dist squareMidpoint squarePt11 = Real.sqrt (1 / 2) := by
  have hsq : ∀ p : EuclideanSpace ℝ (Fin 2),
      (squareMidpoint 0 - p 0) ^ 2 + (squareMidpoint 1 - p 1) ^ 2 = 1 / 2 →
      dist squareMidpoint p = Real.sqrt (1 / 2) := by
    intro p hp
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hp]
  refine ⟨hsq _ ?_, hsq _ ?_, hsq _ ?_, hsq _ ?_⟩ <;>
    simp [squareMidpoint, squarePt00, squarePt10, squarePt01, squarePt11] <;> norm_num

private lemma lowerUnitTriangle2D_circum :
    lowerUnitTriangle2D.circumcenter = squareMidpoint ∧
    lowerUnitTriangle2D.circumradius = Real.sqrt (1 / 2) := by
  have hmem : squareMidpoint ∈ affineSpan ℝ (Set.range lowerUnitTriangle2D.points) := by
    have hline : AffineMap.lineMap (lowerUnitTriangle2D.points 1)
        (lowerUnitTriangle2D.points 2) (1 / 2 : ℝ) = squareMidpoint := by
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply, lowerUnitTriangle2D, squarePt10, squarePt01, squareMidpoint]
        norm_num
      · simp [AffineMap.lineMap_apply, lowerUnitTriangle2D, squarePt10, squarePt01, squareMidpoint]
    rw [← hline]
    exact affineSpan_pair_le_of_mem_of_mem
      (subset_affineSpan ℝ _ (Set.mem_range_self 1))
      (subset_affineSpan ℝ _ (Set.mem_range_self 2))
      (AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) _ _)
  have hdist : ∀ i : Fin 3,
      dist (lowerUnitTriangle2D.points i) squareMidpoint = Real.sqrt (1 / 2) := by
    intro i; rw [dist_comm]
    fin_cases i
    · exact dist_squareMidpoint_corners.1
    · exact dist_squareMidpoint_corners.2.1
    · exact dist_squareMidpoint_corners.2.2.1
  have hcc : squareMidpoint = lowerUnitTriangle2D.circumcenter :=
    lowerUnitTriangle2D.eq_circumcenter_of_dist_eq hmem hdist
  refine ⟨hcc.symm, ?_⟩
  have hr := lowerUnitTriangle2D.dist_circumcenter_eq_circumradius' 0
  rw [← hcc, dist_comm] at hr
  exact hr.symm.trans (hdist 0)

private lemma upperUnitTriangle2D_circum :
    upperUnitTriangle2D.circumcenter = squareMidpoint ∧
    upperUnitTriangle2D.circumradius = Real.sqrt (1 / 2) := by
  have hmem : squareMidpoint ∈ affineSpan ℝ (Set.range upperUnitTriangle2D.points) := by
    have hline : AffineMap.lineMap (upperUnitTriangle2D.points 1)
        (upperUnitTriangle2D.points 2) (1 / 2 : ℝ) = squareMidpoint := by
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply, upperUnitTriangle2D, squarePt10, squarePt01, squareMidpoint]
      · simp [AffineMap.lineMap_apply, upperUnitTriangle2D, squarePt10, squarePt01, squareMidpoint]
        norm_num
    rw [← hline]
    exact affineSpan_pair_le_of_mem_of_mem
      (subset_affineSpan ℝ _ (Set.mem_range_self 1))
      (subset_affineSpan ℝ _ (Set.mem_range_self 2))
      (AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) _ _)
  have hdist : ∀ i : Fin 3,
      dist (upperUnitTriangle2D.points i) squareMidpoint = Real.sqrt (1 / 2) := by
    intro i; rw [dist_comm]
    fin_cases i
    · exact dist_squareMidpoint_corners.2.2.2
    · exact dist_squareMidpoint_corners.2.2.1
    · exact dist_squareMidpoint_corners.2.1
  have hcc : squareMidpoint = upperUnitTriangle2D.circumcenter :=
    upperUnitTriangle2D.eq_circumcenter_of_dist_eq hmem hdist
  refine ⟨hcc.symm, ?_⟩
  have hr := upperUnitTriangle2D.dist_circumcenter_eq_circumradius' 0
  rw [← hcc, dist_comm] at hr
  exact hr.symm.trans (hdist 0)

/-- The two-triangle unit square triangulation `unitSquareMesh2D` is Delaunay. -/
theorem unitSquareMesh2D_isDelaunay : unitSquareMesh2D.IsDelaunay := by
  classical
  intro K hK v hv
  obtain ⟨K', hK', j, rfl⟩ := (unitSquareMesh2D.mem_vertices_iff v).mp hv
  rw [unitSquareMesh2D_elems, Finset.mem_insert, Finset.mem_singleton] at hK hK'
  have hv_dist : dist squareMidpoint (K'.points j) = Real.sqrt (1 / 2) := by
    rcases hK' with rfl | rfl <;> fin_cases j
    · exact dist_squareMidpoint_corners.1
    · exact dist_squareMidpoint_corners.2.1
    · exact dist_squareMidpoint_corners.2.2.1
    · exact dist_squareMidpoint_corners.2.2.2
    · exact dist_squareMidpoint_corners.2.2.1
    · exact dist_squareMidpoint_corners.2.1
  rcases hK with rfl | rfl
  · rw [lowerUnitTriangle2D_circum.1, lowerUnitTriangle2D_circum.2, hv_dist]
  · rw [upperUnitTriangle2D_circum.1, upperUnitTriangle2D_circum.2, hv_dist]

private lemma localEdgeWeight_nonneg_unitTriangles
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    (hK : K ∈ unitSquareMesh2D.elems) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ localEdgeWeight K e := by
  classical
  by_cases he : e ∈ elemEdges K
  · obtain ⟨i, j, hij, rfl⟩ := (mem_elemEdges_iff_exists_lt K e).mp he
    have hk_exists : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ⟨0, by decide, by decide⟩
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    obtain ⟨k, hik, hjk⟩ := hk_exists
    rw [localEdgeWeight_pair_eq_inner_div K hij.ne hik hjk]
    refine div_nonneg ?_ (mul_nonneg (by norm_num) K.volume_pos.le)
    rw [unitSquareMesh2D_elems, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        PiLp.sub_apply, lowerUnitTriangle2D, upperUnitTriangle2D, squarePt00, squarePt10,
        squarePt01, squarePt11, Fin.isValue, star_trivial] at hij hik hjk ⊢ <;> norm_num
  · rw [localEdgeWeight_eq_zero_of_not_edge K fun i j hij h ↦
      he ((mem_elemEdges_iff_exists_lt K e).mpr (by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j, hlt, h⟩
        · exact ⟨j, i, hgt, Sym2.eq_swap.trans h⟩))]

/-- All assembled edge weights on `unitSquareMesh2D` (both interior and boundary) are
nonnegative. -/
theorem unitSquareMesh2D_totalEdgeWeight_nonneg
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ unitSquareMesh2D.totalEdgeWeight e := by
  rw [SimplicialMesh.totalEdgeWeight_def]
  exact Finset.sum_nonneg fun K hK ↦ localEdgeWeight_nonneg_unitTriangles hK e

/-- Constant `u ≡ 0` solves the semi-discrete log-density ODE on `unitSquareMesh2D`. -/
theorem unitSquareMesh2D_isSemiDiscreteLogDensity :
    IsSemiDiscreteLogDensity unitSquareMesh2D 2 (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ unitSquareMesh2D.p1Space.zero_mem,
    fun _ _ _ _ ↦ differentiableAt_const _, fun t _ v _ ↦ ?_⟩
  have hM : unitSquareMesh2D.mass
      (fun x ↦ deriv (fun s : ℝ ↦ Real.exp ((fun _ _ ↦ (0 : ℝ)) s x)) t) v = 0 := by
    rw [SimplicialMesh.mass_def]; simp [deriv_const]
  have hA : unitSquareMesh2D.stiffness
      (fun x ↦ (2 : ℝ) * Real.exp (2 * (fun _ _ ↦ (0 : ℝ)) t x)) (fun _ ↦ 0) v = 0 := by
    rw [SimplicialMesh.stiffness_def]; simp
  rw [hM, hA, add_zero]

/-- Uniform initial data `ρ₀ ≡ 1, u₀ ≡ 0` satisfies `IsLogDensityInitial` on
`unitSquareMesh2D`. -/
theorem unitSquareMesh2D_isLogDensityInitial :
    IsLogDensityInitial unitSquareMesh2D (fun _ ↦ 1) (fun _ ↦ 0) :=
  ⟨unitSquareMesh2D.p1Space.zero_mem, fun _ _ ↦ ⟨zero_lt_one, Real.log_one.symm⟩⟩

/-- Uniform `u ≡ 0` solves the fully discrete mass-lumped, edge-stiffness log-density step on
`unitSquareMesh2D`. -/
theorem unitSquareMesh2D_isLogDensityStep :
    IsLogDensityStep unitSquareMesh2D unitSquareMesh2D.lumpedMass
      unitSquareMesh2D.edgeStiffness 2 (1 / 10) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨unitSquareMesh2D.p1Space.zero_mem, unitSquareMesh2D.p1Space.zero_mem, fun v _ ↦ ?_⟩
  have hM : unitSquareMesh2D.lumpedMass
      (fun x ↦ (Real.exp ((fun _ ↦ (0 : ℝ)) x) - Real.exp ((fun _ ↦ (0 : ℝ)) x)) /
        (1 / 10)) v = 0 := by
    rw [SimplicialMesh.lumpedMass_def]; simp
  have hA : unitSquareMesh2D.edgeStiffness
      (fun x ↦ (2 : ℝ) * Real.exp (2 * (fun _ ↦ (0 : ℝ)) x)) (fun _ ↦ 0) v = 0 := by
    rw [SimplicialMesh.edgeStiffness_def]; simp
  rw [hM, hA, add_zero]

private lemma unitSquareMesh2D_mixedGradDiv_two_oneP0_eq_zero
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ unitSquareMesh2D.rt0Space) :
    unitSquareMesh2D.mixedGradDiv ((2 : ℝ) • unitSquareMesh2D.oneP0) v = 0 := by
  have heq1 : unitSquareMesh2D.mixedGradDiv unitSquareMesh2D.oneP0 v =
      unitSquareMesh2D.mixedAdvStiff
        (unitSquareMesh2D.upwindDensity v unitSquareMesh2D.oneP0) v unitSquareMesh2D.oneP0 := by
    refine (unitSquareMesh2D.mixedGradDiv_eq_mixedAdvStiff_of_flux hv hv
      unitSquareMesh2D.oneP0 unitSquareMesh2D.oneP0 fun e he ↦ ?_).symm
    have hedge : e ∈ unitSquareMesh2D.edges := unitSquareMesh2D.interiorEdges_subset he
    have hK1 : unitSquareMesh2D.edgeOrientElem e ∈ unitSquareMesh2D.elems :=
      ((unitSquareMesh2D.mem_edgeElems_iff e _).mp
        (unitSquareMesh2D.edgeOrientElem_mem_edgeElems hedge)).1
    have hK2 : unitSquareMesh2D.edgeNeighbor (unitSquareMesh2D.edgeOrientElem e) e ∈
        unitSquareMesh2D.elems := by
      rw [SimplicialMesh.edgeNeighbor_def]
      split_ifs with h
      · exact ((unitSquareMesh2D.mem_edgeElems_iff e _).mp h.choose_spec.1).1
      · exact hK1
    have hup : unitSquareMesh2D.edgeUpwindDensity v unitSquareMesh2D.oneP0 e = 1 := by
      rw [SimplicialMesh.edgeUpwindDensity_def, SimplicialMesh.upwindDensity_def,
        FiniteElement.upwindTrace_def]
      split_ifs <;> simp [unitSquareMesh2D.p0ElemVal_oneP0, hK1, hK2]
    rw [hup, one_mul]
  have hzero : unitSquareMesh2D.mixedGradDiv unitSquareMesh2D.oneP0 v = 0 :=
    heq1.trans (unitSquareMesh2D.mixedAdvStiff_oneP0_right hv _)
  rw [SimplicialMesh.mixedGradDiv_def] at hzero ⊢
  calc ∑ K ∈ unitSquareMesh2D.elems, ∑ e ∈ elemEdges K,
        p0ElemVal K ((2 : ℝ) • unitSquareMesh2D.oneP0) *
          unitSquareMesh2D.edgeNormalFlux K e v
      = 2 * ∑ K ∈ unitSquareMesh2D.elems, ∑ e ∈ elemEdges K,
          p0ElemVal K unitSquareMesh2D.oneP0 * unitSquareMesh2D.edgeNormalFlux K e v := by
        simp only [p0ElemVal_smul, mul_assoc, ← Finset.mul_sum]
    _ = 2 * 0 := by rw [hzero]
    _ = 0 := mul_zero 2

/-- Uniform unit density `ρ = oneP0`, `μ = 2 • oneP0`, `vel = 0` solves the semi-discrete mixed
$P_0 \times RT_0$ system on `unitSquareMesh2D` for `m = 2`. -/
theorem unitSquareMesh2D_isSemiDiscreteMixedRT0 :
    IsSemiDiscreteMixedRT0 unitSquareMesh2D 2
      (fun _ ↦ unitSquareMesh2D.oneP0)
      (fun _ ↦ (2 : ℝ) • unitSquareMesh2D.oneP0)
      (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ ⟨unitSquareMesh2D.oneP0_mem_p0Space,
      unitSquareMesh2D.p0Space.smul_mem 2 unitSquareMesh2D.oneP0_mem_p0Space,
      unitSquareMesh2D.rt0Space.zero_mem⟩,
    fun _ _ _ _ ↦ differentiableAt_const _,
    fun t _ q _ ↦ ?_, fun _ _ v hv ↦ ?_, fun _ _ r _ ↦ ?_⟩
  · have hM : unitSquareMesh2D.mixedMass
        (fun x ↦ deriv (fun _ : ℝ ↦ unitSquareMesh2D.oneP0 x) t) q = 0 := by
      rw [SimplicialMesh.mixedMass_def]; simp [deriv_const]
    have hA : unitSquareMesh2D.mixedAdvStiff
        (unitSquareMesh2D.upwindDensity (fun _ ↦ 0) unitSquareMesh2D.oneP0)
        (fun _ ↦ 0) q = 0 := by
      rw [SimplicialMesh.mixedAdvStiff_def]; simp
    rw [hM, hA, add_zero]
  · have hV : unitSquareMesh2D.exactVelMass (fun _ ↦ 0) v = 0 := by
      rw [SimplicialMesh.exactVelMass_def]; simp
    have hG := unitSquareMesh2D_mixedGradDiv_two_oneP0_eq_zero hv
    rw [hV, hG, sub_zero]
  · rw [SimplicialMesh.mixedMass_def]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have hdiff : p0ElemVal K
        (fun x ↦ ((2 : ℝ) • unitSquareMesh2D.oneP0) x -
          PorousMedium.pmePressure 2 (unitSquareMesh2D.oneP0 x)) = 0 := by
      rw [p0ElemVal_def, Pi.smul_apply, smul_eq_mul, ← p0ElemVal_def K unitSquareMesh2D.oneP0,
        unitSquareMesh2D.p0ElemVal_oneP0 hK, PorousMedium.pmePressure_def]
      norm_num
    change K.volume * (p0ElemVal K
      (fun x ↦ ((2 : ℝ) • unitSquareMesh2D.oneP0) x -
        PorousMedium.pmePressure 2 (unitSquareMesh2D.oneP0 x)) * p0ElemVal K r) = 0
    rw [hdiff, zero_mul, mul_zero]

/-- Uniform unit density `ρPrev = ρNext = oneP0`, `μNext = 2 • oneP0`, `velNext = 0` solves the
fully discrete mixed $P_0 \times RT_0$ step on `unitSquareMesh2D` for `m = 2`, `Δt = 1 / 10`. -/
theorem unitSquareMesh2D_isMixedRT0Step :
    IsMixedRT0Step unitSquareMesh2D 2 (1 / 10)
      unitSquareMesh2D.oneP0 unitSquareMesh2D.oneP0
      ((2 : ℝ) • unitSquareMesh2D.oneP0) 0 := by
  refine ⟨unitSquareMesh2D.oneP0_mem_p0Space, unitSquareMesh2D.oneP0_mem_p0Space,
    unitSquareMesh2D.p0Space.smul_mem 2 unitSquareMesh2D.oneP0_mem_p0Space,
    unitSquareMesh2D.rt0Space.zero_mem,
    fun q _ ↦ ?_, fun v hv ↦ ?_, fun r _ ↦ ?_⟩
  · have hM : unitSquareMesh2D.mixedMass
        (fun x ↦ (unitSquareMesh2D.oneP0 x - unitSquareMesh2D.oneP0 x) / (1 / 10)) q = 0 := by
      rw [SimplicialMesh.mixedMass_def]; simp
    have hA : unitSquareMesh2D.mixedAdvStiff
        (unitSquareMesh2D.upwindDensity 0 unitSquareMesh2D.oneP0) 0 q = 0 := by
      rw [SimplicialMesh.mixedAdvStiff_def]; simp
    rw [hM, hA, add_zero]
  · have hV : unitSquareMesh2D.velMass 0 v = 0 := by
      rw [SimplicialMesh.velMass_def]; simp
    have hG := unitSquareMesh2D_mixedGradDiv_two_oneP0_eq_zero hv
    rw [hV, hG, sub_zero]
  · rw [SimplicialMesh.mixedMass_def]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have hdiff : p0ElemVal K
        (fun x ↦ ((2 : ℝ) • unitSquareMesh2D.oneP0) x -
          PorousMedium.pmePressure 2 (unitSquareMesh2D.oneP0 x)) = 0 := by
      rw [p0ElemVal_def, Pi.smul_apply, smul_eq_mul, ← p0ElemVal_def K unitSquareMesh2D.oneP0,
        unitSquareMesh2D.p0ElemVal_oneP0 hK, PorousMedium.pmePressure_def]
      norm_num
    change K.volume * (p0ElemVal K
      (fun x ↦ ((2 : ℝ) • unitSquareMesh2D.oneP0) x -
        PorousMedium.pmePressure 2 (unitSquareMesh2D.oneP0 x)) * p0ElemVal K r) = 0
    rw [hdiff, zero_mul, mul_zero]

/-- `SatisfiesMixedCFL` holds jointly on `unitSquareMesh2D` for `Δt = 1 / 10` and `vel = 0`. -/
theorem unitSquareMesh2D_satisfiesMixedCFL :
    SatisfiesMixedCFL unitSquareMesh2D (1 / 10) 0 := by
  intro K _
  simp

end UnitSquare2D

/-! ### 3. Concrete 2D Obtuse Delaunay Counterexample (`\label{thm:bdd}` Erratum) -/

section ObtuseDelaunayCounterexample

/-- First base vertex `(0, 0)` of the obtuse 2D triangle. -/
noncomputable def obtusePt0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Second base vertex `(2, 0)` of the obtuse 2D triangle. -/
noncomputable def obtusePt1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]

/-- Obtuse apex `(1, 1 / 2)` with interior angle `> π / 2` opposite `s(obtusePt0, obtusePt1)`. -/
noncomputable def obtusePt2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]

private lemma affineIndependent_obtuse2D :
    AffineIndependent ℝ ![obtusePt0, obtusePt1, obtusePt2] :=
  affineIndependent_fin3_2d obtusePt0 obtusePt1 obtusePt2 fun a b h0 h1 ↦ by
    simp only [obtusePt1, obtusePt2, obtusePt0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, mul_zero, zero_add] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- Single obtuse triangle `conv{(0,0), (2,0), (1, 1/2)}` in `ℝ^2`. -/
noncomputable def obtuseTriangle2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![obtusePt0, obtusePt1, obtusePt2], affineIndependent_obtuse2D⟩

/-- Single-simplex conforming mesh `SimplicialMesh.ofSimplex obtuseTriangle2D`. -/
noncomputable def obtuseMesh2D : SimplicialMesh (interior obtuseTriangle2D.closedSimplex) :=
  SimplicialMesh.ofSimplex obtuseTriangle2D

/-- `obtuseMesh2D` is trivially Delaunay because every single-simplex mesh is Delaunay. -/
theorem obtuseMesh2D_isDelaunay : obtuseMesh2D.IsDelaunay :=
  SimplicialMesh.isDelaunay_ofSimplex obtuseTriangle2D

/-- On `obtuseMesh2D`, the longest edge `s(obtusePt0, obtusePt1)` has strictly negative assembled
edge weight `ω_E < 0`, refuting the claim in `\label{thm:bdd}` (lines 387, 424) that
`∀ e ∈ mesh.edges, 0 < mesh.totalEdgeWeight e` is equivalent to `mesh.IsDelaunay`. -/
theorem obtuseMesh2D_totalEdgeWeight_neg :
    obtuseMesh2D.totalEdgeWeight s(obtusePt0, obtusePt1) < 0 := by
  have htot : obtuseMesh2D.totalEdgeWeight s(obtusePt0, obtusePt1) =
      localEdgeWeight obtuseTriangle2D
        s(obtuseTriangle2D.points 0, obtuseTriangle2D.points 1) := by
    rw [SimplicialMesh.totalEdgeWeight_def, obtuseMesh2D, SimplicialMesh.elems_ofSimplex,
      Finset.sum_singleton]
    rfl
  rw [htot, localEdgeWeight_pair_eq_inner_div obtuseTriangle2D
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (by norm_num) obtuseTriangle2D.volume_pos)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.sub_apply, obtuseTriangle2D, obtusePt0, obtusePt1, obtusePt2, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, star_trivial]
  norm_num

/-- `obtuseMesh2D` satisfies `IsDelaunay` yet fails
`∀ e ∈ obtuseMesh2D.edges, 0 ≤ totalEdgeWeight e`. -/
theorem obtuseMesh2D_not_forall_totalEdgeWeight_nonneg :
    ¬ ∀ e ∈ obtuseMesh2D.edges, 0 ≤ obtuseMesh2D.totalEdgeWeight e := by
  intro hall
  have he : s(obtusePt0, obtusePt1) ∈ obtuseMesh2D.edges :=
    (obtuseMesh2D.mem_edges_iff _).mpr
      ⟨obtuseTriangle2D, by simp [obtuseMesh2D], 0, 1, by decide, rfl⟩
  linarith [hall _ he, obtuseMesh2D_totalEdgeWeight_neg]

end ObtuseDelaunayCounterexample

end Papers.arxiv_2303_14216
