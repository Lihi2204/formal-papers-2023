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

public import PaperLib.Geometry.Toric.ReflexivePolytope.Examples
public import PaperLib.LinearAlgebra.Matrix.HermiteNormalForm

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shared Definitions for `arXiv:2306.06159v2`

Canonical definitions in `namespace Papers.«arxiv-2306.06159»` bridging matrix encodings of lattice
polytopes, polar duality, valid primitive facet hyperplanes, fitness functions, genetic-algorithm
operators, and `GL_n` environment estimates from Berglund–He–Heyes–Hirst–Jejjala–Lukas,
*New Calabi--Yau Manifolds from Genetic Algorithms* (`arXiv:2306.06159v2`), to the canonical toric
polytope and Hermite normal form carriers of `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

* `columnVec`, `columnFinset`, `stdDotChar`, `stdDotEquiv`, `stdDotCharEquiv`,
  `primalPolytopeOfMatrix`, `polytopeOfMatrix`, `polytopeOfMatrix_eq_convexHull`,
  `isLatticePolytope_polytopeOfMatrix`, `IsVertexMatrix`, `MatrixEquiv`.
* `numLatticePoints`, `numVertices`, `facetsOf`, `IsValidPrimitiveHyperplane`, `facetDistance`,
  `HasIP`, `ipIndicator`.
* `basicFitness`, `modifiedFitness`, `fluxFitness`.
* `EnvMatrix`, `Genotype`, `popAvgFitness`, `popMaxFitness`, `rouletteProb`, `crossover`, `mutate`,
  `glCountFormula`.

## Source correspondence

Formalizes the core definitions from `main.tex` (Sections 2.1, 2.2,
4.4) and `appendices.tex` (Appendices A, C) of `arXiv:2306.06159v2`:
* Section 2.1 & Appendix A (`\label{sec:refpol}`, `\label{sec:appa}`): `primalPolytopeOfMatrix`,
  `polytopeOfMatrix`, `IsVertexMatrix`, `MatrixEquiv`, `numLatticePoints`, `numVertices`,
  `facetsOf`, `IsValidPrimitiveHyperplane`, `facetDistance`, `HasIP`.
* Section 2.2 & Section 4.4 (`\label{sec:GA}`, `\label{sec:targeted_search}`): `ipIndicator`,
  `basicFitness`, `modifiedFitness`, `fluxFitness`, `rouletteProb`, `crossover`, `mutate`.
* Appendix C (`\label{sec:env}`, `\label{sec:GLnZ}`): `EnvMatrix`, `Genotype`, `glCountFormula`.

## Formalization notes

See `Papers/arxiv-2306.06159/README.md` (`## Formalization Notes`) for Sections 3–4,
Appendix B, and Appendix C source discrepancies verified in `EnvironmentAnd1D.lean`,
`FitnessAndGA.lean`, `NormalFormCounterexample.lean`, and `NormalFormExample1.lean`.
-/

public section

open Set Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding stdIncl stdIncl_apply isIntegralLattice_stdIncl
  latticePointCount latticePointCount_def interiorLatticePointCount
  interiorLatticePointCount_def batyrevEulerFourfold batyrevEulerFourfold_def
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 1. Generator Matrices, Vertex Matrices, and Polarity Bridges -/

section MatrixPolytopes

/-- The `a`-th column vector of an `n × m` integer matrix `X` as a lattice point in `Fin n → ℤ`. -/
def columnVec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (a : Fin m) : Fin n → ℤ :=
  fun i ↦ X i a

theorem columnVec_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (a : Fin m) :
    columnVec X a = fun i ↦ X i a := by rfl

@[simp]
theorem columnVec_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (a : Fin m) (i : Fin n) :
    columnVec X a i = X i a := by rfl

/-- The finite set of columns of an `n × m` integer matrix `X`. -/
def columnFinset {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) : Finset (Fin n → ℤ) :=
  Finset.univ.image (columnVec X)

theorem columnFinset_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    columnFinset X = Finset.univ.image (columnVec X) := by rfl

@[simp]
theorem mem_columnFinset {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℤ} {v : Fin n → ℤ} :
    v ∈ columnFinset X ↔ ∃ a : Fin m, columnVec X a = v := by
  rw [columnFinset_def, Finset.mem_image]; simp

/-- Coordinate dot-product character `(Fin n → ℤ) →+ ℤ` paired with `w : Fin n → ℤ`. -/
def stdDotChar {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun z := ∑ j : Fin n, w j * z j
  map_zero' := by simp
  map_add' z₁ z₂ := by simp [mul_add, Finset.sum_add_distrib]

theorem stdDotChar_def {n : ℕ} (w : Fin n → ℤ) :
    stdDotChar w =
      { toFun := fun z ↦ ∑ j : Fin n, w j * z j
        map_zero' := by simp
        map_add' := fun z₁ z₂ ↦ by simp [mul_add, Finset.sum_add_distrib] } := by rfl

@[simp]
theorem stdDotChar_apply {n : ℕ} (w z : Fin n → ℤ) :
    stdDotChar w z = ∑ j : Fin n, w j * z j := by rfl

private def stdDotPairLin (n : ℕ) (y : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin n, y j * x j
  map_add' x₁ x₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def stdDotLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] StrongDual ℝ (Fin n → ℝ) where
  toFun y := ⟨stdDotPairLin n y, (stdDotPairLin n y).continuous_of_finiteDimensional⟩
  map_add' y₁ y₂ := by ext x; simp [stdDotPairLin, add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    ext x
    simp only [stdDotPairLin, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def stdDotInvLin (n : ℕ) : StrongDual ℝ (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f j := f (Pi.basisFun ℝ (Fin n) j)
  map_add' f₁ f₂ := by ext j; simp
  map_smul' r f := by ext j; simp

/-- Canonical continuous linear equivalence `(Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ)` via
standard coordinate dot product. -/
noncomputable def stdDotEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) where
  toLinearEquiv :=
    { stdDotLin n with
      invFun := stdDotInvLin n
      left_inv := fun y ↦ by
        ext j
        change ∑ k : Fin n, y k * (Pi.basisFun ℝ (Fin n) j) k = y j
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.basisFun_apply, hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [Pi.basisFun_apply]
      right_inv := fun f ↦ by
        ext x
        change ∑ j : Fin n, f (Pi.basisFun ℝ (Fin n) j) * x j = f x
        conv_rhs => rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] }
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (f := stdDotLin n)
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (f := stdDotInvLin n)

@[simp]
theorem stdDotEquiv_apply (n : ℕ) (y x : Fin n → ℝ) :
    stdDotEquiv n y x = ∑ j : Fin n, y j * x j := by rfl

/-- Compatibility of `stdDotEquiv` on integer lattice vectors with `dualCharacter` and
`stdDotChar`. -/
theorem stdDotEquiv_stdIncl (n : ℕ) (w : Fin n → ℤ) :
    stdDotEquiv n (stdIncl n w) =
      dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar w) := by
  ext x
  refine LinearMap.congr_fun
    ((isIntegralLattice_stdIncl n).isBaseChange.algHom_ext _ _ fun z ↦ ?_) x
  change stdDotEquiv n (stdIncl n w) (stdIncl n z) =
    dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar w) (stdIncl n z)
  rw [stdDotEquiv_apply, dualCharacter_apply_lattice]
  simp

/-- `stdDotChar` is an additive equivalence `(Fin n → ℤ) ≃+ ((Fin n → ℤ) →+ ℤ)`. -/
noncomputable def stdDotCharEquiv (n : ℕ) : (Fin n → ℤ) ≃+ ((Fin n → ℤ) →+ ℤ) where
  toFun := stdDotChar
  invFun m j := m (Pi.basisFun ℤ (Fin n) j)
  left_inv w := by
    ext j
    simp only [stdDotChar_apply, Pi.basisFun_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  right_inv m := by
    refine AddMonoidHom.ext fun z ↦ ?_
    have hz : z = ∑ j : Fin n, z j • Pi.basisFun ℤ (Fin n) j := by
      ext k; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
    change (stdDotChar (fun j ↦ m (Pi.basisFun ℤ (Fin n) j))) z = m z
    conv_rhs => rw [hz]
    rw [map_sum, stdDotChar_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
  map_add' w₁ w₂ := by ext z; simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem stdDotCharEquiv_apply (n : ℕ) (w : Fin n → ℤ) :
    stdDotCharEquiv n w = stdDotChar w := by rfl

@[simp]
theorem stdDotCharEquiv_symm_apply (n : ℕ) (m : (Fin n → ℤ) →+ ℤ) (j : Fin n) :
    (stdDotCharEquiv n).symm m j = m (Pi.basisFun ℤ (Fin n) j) := by rfl

/-- The primal lattice polytope in `Fin n → ℝ` spanned by the columns of `X`. -/
noncomputable def primalPolytopeOfMatrix {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    Set (Fin n → ℝ) :=
  latticePolytope (stdIncl n) (columnFinset X)

theorem primalPolytopeOfMatrix_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    primalPolytopeOfMatrix X = latticePolytope (stdIncl n) (columnFinset X) := by rfl

/-- The character-lattice polytope `Δ ⊆ StrongDual ℝ (Fin n → ℝ)` spanned by the columns of `X`.
-/
noncomputable def polytopeOfMatrix {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    Set (StrongDual ℝ (Fin n → ℝ)) :=
  stdDotEquiv n '' primalPolytopeOfMatrix X

theorem polytopeOfMatrix_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    polytopeOfMatrix X = stdDotEquiv n '' primalPolytopeOfMatrix X := by rfl

/-- `polytopeOfMatrix X` is the convex hull in `StrongDual ℝ (Fin n → ℝ)` of the dot-product
characters of the columns of `X`. -/
theorem polytopeOfMatrix_eq_convexHull {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    polytopeOfMatrix X =
      convexHull ℝ
        ((fun v ↦ dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar v)) ''
          (columnFinset X : Set (Fin n → ℤ))) := by
  rw [polytopeOfMatrix_def, primalPolytopeOfMatrix_def, latticePolytope_def]
  change (stdDotEquiv n).toLinearEquiv.toLinearMap '' convexHull ℝ _ = _
  rw [(stdDotEquiv n).toLinearEquiv.toLinearMap.image_convexHull, Set.image_image]
  congr 1
  refine Set.image_congr fun w _ ↦ ?_
  exact stdDotEquiv_stdIncl n w

/-- `polytopeOfMatrix X` is a lattice polytope with respect to
`dualCharacter (isIntegralLattice_stdIncl n)`. -/
theorem isLatticePolytope_polytopeOfMatrix {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) (polytopeOfMatrix X) := by
  classical
  refine ⟨(columnFinset X).image stdDotChar, ?_⟩
  rw [polytopeOfMatrix_eq_convexHull, latticePolytope_def, Finset.coe_image, Set.image_image]

/-- An `n × Nv` integer matrix `V` is a *vertex matrix* when its columns are pairwise distinct and
each column is an extreme point of the convex hull `polytopeOfMatrix V`. -/
def IsVertexMatrix {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) : Prop :=
  Function.Injective (columnVec V) ∧
    ∀ a : Fin Nv,
      dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar (columnVec V a)) ∈
        (polytopeOfMatrix V).extremePoints ℝ

theorem isVertexMatrix_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    IsVertexMatrix V ↔
      Function.Injective (columnVec V) ∧
        ∀ a : Fin Nv,
          dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar (columnVec V a)) ∈
            (polytopeOfMatrix V).extremePoints ℝ := by rfl

/-- Matrix equivalence relation `V₂ = G * V₁ * P` (`Eq. (2.1)`): `V₁` and `V₂` differ by a left
unimodular transformation `G ∈ GL (Fin n) ℤ` and a column permutation `π : Equiv.Perm (Fin Nv)`.
-/
def MatrixEquiv {n Nv : ℕ} (V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ) : Prop :=
  ∃ (G : GL (Fin n) ℤ) (π : Equiv.Perm (Fin Nv)), G.val * V₁ = V₂.submatrix id π

theorem matrixEquiv_def {n Nv : ℕ} (V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ) :
    MatrixEquiv V₁ V₂ ↔
      ∃ (G : GL (Fin n) ℤ) (π : Equiv.Perm (Fin Nv)), G.val * V₁ = V₂.submatrix id π := by
  rfl

@[simp]
theorem MatrixEquiv.refl {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) : MatrixEquiv V V := by
  exact ⟨1, Equiv.refl _, by ext i j; simp⟩

theorem MatrixEquiv.symm {n Nv : ℕ} {V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ}
    (h : MatrixEquiv V₁ V₂) : MatrixEquiv V₂ V₁ := by
  obtain ⟨G, π, hG⟩ := h
  refine ⟨G⁻¹, π⁻¹, ?_⟩
  have h1 : G.inv * (G.val * V₁) = G.inv * V₂.submatrix id π := congrArg (G.inv * ·) hG
  rw [← Matrix.mul_assoc, G.inv_val, Matrix.one_mul] at h1
  ext i j
  have hij := congrFun (congrFun h1 i) (π⁻¹ j)
  simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hij.symm

theorem MatrixEquiv.trans {n Nv : ℕ} {V₁ V₂ V₃ : Matrix (Fin n) (Fin Nv) ℤ}
    (h₁₂ : MatrixEquiv V₁ V₂) (h₂₃ : MatrixEquiv V₂ V₃) : MatrixEquiv V₁ V₃ := by
  obtain ⟨G₁, π₁, h1⟩ := h₁₂
  obtain ⟨G₂, π₂, h2⟩ := h₂₃
  refine ⟨G₂ * G₁, π₂ * π₁, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc, h1]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply]
  exact congrFun (congrFun h2 i) (π₁ j)

end MatrixPolytopes

/-! ### 2. Lattice Counts, Facets, Lattice Distance, and the IP Property -/

section PolytopeInvariants

/-- Number of lattice points `N_p(Δ)` in `Δ ⊆ StrongDual ℝ (Fin n → ℝ)`. -/
noncomputable def numLatticePoints {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : ℕ :=
  latticePointCount (dualCharacter (isIntegralLattice_stdIncl n)) Δ

theorem numLatticePoints_def {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    numLatticePoints Δ =
      latticePointCount (dualCharacter (isIntegralLattice_stdIncl n)) Δ := by rfl

/-- Number of vertices `N_v(Δ) = |(Δ).extremePoints ℝ|` of `Δ ⊆ StrongDual ℝ (Fin n → ℝ)`. -/
noncomputable def numVertices {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : ℕ :=
  Set.ncard (Δ.extremePoints ℝ)

theorem numVertices_def {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    numVertices Δ = Set.ncard (Δ.extremePoints ℝ) := by rfl

/-- Set of facets `F(Δ)` of `Δ ⊆ StrongDual ℝ (Fin n → ℝ)`, i.e. nonempty exposed faces of
dimension `n - 1`. -/
def facetsOf {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    Set (Set (StrongDual ℝ (Fin n → ℝ))) :=
  {F | IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = n}

theorem facetsOf_def {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    facetsOf Δ = {F | IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = n} := by rfl

@[simp]
theorem mem_facetsOf {n : ℕ} {Δ F : Set (StrongDual ℝ (Fin n → ℝ))} :
    F ∈ facetsOf Δ ↔ IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = n := by
  rw [facetsOf_def]; rfl

/-- `(u, d)` defines a valid primitive supporting hyperplane `{x | x (stdIncl n u) = d}` for a
proper exposed face `F ⊆ Δ` when `u : Fin n → ℤ` is primitive, `x (stdIncl n u) ≤ d` on `Δ`,
`F = {x ∈ Δ | x (stdIncl n u) = d}`, and some point of `Δ` satisfies strict inequality. -/
def IsValidPrimitiveHyperplane {n : ℕ}
    (Δ F : Set (StrongDual ℝ (Fin n → ℝ))) (u : Fin n → ℤ) (d : ℝ) : Prop :=
  TauCeti.IsPrimitive u ∧
    (∀ x ∈ Δ, x (stdIncl n u) ≤ d) ∧
    F = {x ∈ Δ | x (stdIncl n u) = d} ∧
    ∃ x₀ ∈ Δ, x₀ (stdIncl n u) < d

theorem isValidPrimitiveHyperplane_def {n : ℕ}
    (Δ F : Set (StrongDual ℝ (Fin n → ℝ))) (u : Fin n → ℤ) (d : ℝ) :
    IsValidPrimitiveHyperplane Δ F u d ↔
      TauCeti.IsPrimitive u ∧
        (∀ x ∈ Δ, x (stdIncl n u) ≤ d) ∧
        F = {x ∈ Δ | x (stdIncl n u) = d} ∧
        ∃ x₀ ∈ Δ, x₀ (stdIncl n u) < d := by rfl

/-- The lattice distance `d_Δ(φ)` of a facet `φ = F` of `Δ` from the origin (`0` when no valid
primitive hyperplane exists for `(Δ, F)`). -/
noncomputable def facetDistance {n : ℕ} (Δ F : Set (StrongDual ℝ (Fin n → ℝ))) : ℝ := by
  classical
  exact if h : ∃ u d, IsValidPrimitiveHyperplane Δ F u d then h.choose_spec.choose else 0

theorem facetDistance_def {n : ℕ} (Δ F : Set (StrongDual ℝ (Fin n → ℝ))) :
    facetDistance Δ F =
      by
        classical
        exact if h : ∃ u d, IsValidPrimitiveHyperplane Δ F u d
          then h.choose_spec.choose else 0 := by rfl

/-- Interior point (IP) property (Appendix A Definition 2): `0` lies in the interior of `Δ` and
is the unique interior lattice point of `Δ`. -/
def HasIP {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : Prop :=
  (0 : StrongDual ℝ V) ∈ interior Δ ∧ ∀ m : N →+ ℤ, dualCharacter hi m ∈ interior Δ → m = 0

theorem hasIP_def {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) :
    HasIP hi Δ ↔
      (0 : StrongDual ℝ V) ∈ interior Δ ∧
        ∀ m : N →+ ℤ, dualCharacter hi m ∈ interior Δ → m = 0 := by rfl

/-- Binary indicator `IP(Δ) ∈ {0, 1}` equal to `1` iff `Δ` satisfies `HasIP`. -/
noncomputable def ipIndicator {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : ℝ := by
  classical
  exact if HasIP (isIntegralLattice_stdIncl n) Δ then 1 else 0

theorem ipIndicator_def {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    ipIndicator Δ =
      by
        classical
        exact if HasIP (isIntegralLattice_stdIncl n) Δ then 1 else 0 := by
  rfl

end PolytopeInvariants

/-! ### 3. Genetic Algorithm Fitness Functions (Eqs. (2.2), (2.3), (4.1)) -/

section FitnessFunctions

/-- Basic GA fitness function `f(Δ)` (`Eq. (2.2)`):
`w₁ * (IP(Δ) - 1) - (w₂ / |F(Δ)|) * ∑_{φ ∈ F(Δ)} |d_Δ(φ) - 1|`. -/
noncomputable def basicFitness {n : ℕ} (w₁ w₂ : ℝ)
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : ℝ :=
  w₁ * (ipIndicator Δ - 1) -
    (w₂ / (Set.ncard (facetsOf Δ) : ℝ)) * ∑' F : facetsOf Δ, |facetDistance Δ F.1 - 1|

theorem basicFitness_def {n : ℕ} (w₁ w₂ : ℝ) (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    basicFitness w₁ w₂ Δ =
      w₁ * (ipIndicator Δ - 1) -
        (w₂ / (Set.ncard (facetsOf Δ) : ℝ)) *
          ∑' F : facetsOf Δ, |facetDistance Δ F.1 - 1| := by rfl

/-- Modified targeted GA fitness function `f̃(Δ)` (`Eq. (2.3)`):
`f(Δ) - w₃ * |N_p(Δ) - N_{p,0}| - w₄ * |N_v(Δ) - N_{v,0}|`. -/
noncomputable def modifiedFitness {n : ℕ} (w₁ w₂ w₃ w₄ : ℝ) (Np₀ Nv₀ : ℕ)
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : ℝ :=
  basicFitness w₁ w₂ Δ -
    w₃ * |(numLatticePoints Δ : ℝ) - (Np₀ : ℝ)| -
    w₄ * |(numVertices Δ : ℝ) - (Nv₀ : ℝ)|

theorem modifiedFitness_def {n : ℕ} (w₁ w₂ w₃ w₄ : ℝ) (Np₀ Nv₀ : ℕ)
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    modifiedFitness w₁ w₂ w₃ w₄ Np₀ Nv₀ Δ =
      basicFitness w₁ w₂ Δ -
        w₃ * |(numLatticePoints Δ : ℝ) - (Np₀ : ℝ)| -
        w₄ * |(numVertices Δ : ℝ) - (Nv₀ : ℝ)| := by rfl

/-- Flux-divisibility targeted GA fitness function (`Eq. (4.1)`):
`f(Δ) - w₅ * ∑_{δ ∈ {24, 224, 504}} (χ(Δ) mod δ)` for five-dimensional polytopes `Δ`. -/
noncomputable def fluxFitness (w₁ w₂ w₅ : ℝ)
    (Δ : Set (StrongDual ℝ (Fin 5 → ℝ))) : ℝ :=
  let chi := batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ
  basicFitness w₁ w₂ Δ -
    w₅ * (((chi % 24 : ℤ) : ℝ) + ((chi % 224 : ℤ) : ℝ) + ((chi % 504 : ℤ) : ℝ))

theorem fluxFitness_def (w₁ w₂ w₅ : ℝ) (Δ : Set (StrongDual ℝ (Fin 5 → ℝ))) :
    fluxFitness w₁ w₂ w₅ Δ =
      let chi := batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ
      basicFitness w₁ w₂ Δ -
        w₅ * (((chi % 24 : ℤ) : ℝ) + ((chi % 224 : ℤ) : ℝ) + ((chi % 504 : ℤ) : ℝ)) := by rfl

end FitnessFunctions

/-! ### 4. Genotype-Phenotype Environment, Selection, Operators, and `GL_n` Formula -/

section GAEnvironment

/-- The GA phenotype environment `E` (`Appendix C`): `n × m` integer matrices `X` with every
entry lying in `{xMin, ..., xMin + 2^ν - 1}`. -/
@[expose]
def EnvMatrix (n m ν : ℕ) (xMin : ℤ) : Type :=
  {X : Matrix (Fin n) (Fin m) ℤ // ∀ i j, xMin ≤ X i j ∧ X i j < xMin + (2 ^ ν : ℤ)}

theorem envMatrix_def (n m ν : ℕ) (xMin : ℤ) :
    EnvMatrix n m ν xMin =
      {X : Matrix (Fin n) (Fin m) ℤ // ∀ i j, xMin ≤ X i j ∧ X i j < xMin + (2 ^ ν : ℤ)} := by
  rfl

/-- Decidable equality for `EnvMatrix n m ν xMin`. -/
scoped instance instDecidableEqEnvMatrix (n m ν : ℕ) (xMin : ℤ) :
    DecidableEq (EnvMatrix n m ν xMin) :=
  inferInstanceAs <| DecidableEq
    {X : Matrix (Fin n) (Fin m) ℤ // ∀ i j, xMin ≤ X i j ∧ X i j < xMin + (2 ^ ν : ℤ)}

/-- The GA genotype space `𝔽_2^{n m ν}` represented as length-`(n × m × ν)` bit arrays. -/
@[expose]
def Genotype (n m ν : ℕ) : Type :=
  Fin n → Fin m → Fin ν → Bool

theorem genotype_def (n m ν : ℕ) :
    Genotype n m ν = (Fin n → Fin m → Fin ν → Bool) := by rfl

/-- Finite type instance for `Genotype n m ν`. -/
scoped instance instFintypeGenotype (n m ν : ℕ) : Fintype (Genotype n m ν) :=
  inferInstanceAs <| Fintype (Fin n → Fin m → Fin ν → Bool)

/-- Decidable equality for `Genotype n m ν`. -/
scoped instance instDecidableEqGenotype (n m ν : ℕ) : DecidableEq (Genotype n m ν) :=
  inferInstanceAs <| DecidableEq (Fin n → Fin m → Fin ν → Bool)

/-- Mean fitness `f̄` of a population `pop : Fin nPop → α` (`0` when `nPop = 0`). -/
noncomputable def popAvgFitness {nPop : ℕ} {α : Type*} (pop : Fin nPop → α)
    (fit : α → ℝ) : ℝ :=
  if nPop = 0 then 0 else (∑ k : Fin nPop, fit (pop k)) / (nPop : ℝ)

theorem popAvgFitness_def {nPop : ℕ} {α : Type*} (pop : Fin nPop → α) (fit : α → ℝ) :
    popAvgFitness pop fit =
      if nPop = 0 then 0 else (∑ k : Fin nPop, fit (pop k)) / (nPop : ℝ) := by rfl

/-- Maximum fitness `f_max` over a population `pop : Fin nPop → α` (`0` when `nPop = 0`). -/
noncomputable def popMaxFitness {nPop : ℕ} {α : Type*} (pop : Fin nPop → α)
    (fit : α → ℝ) : ℝ :=
  if h : 0 < nPop then
    let _ : Nonempty (Fin nPop) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin nPop ↦ fit (pop k))
  else 0

theorem popMaxFitness_def {nPop : ℕ} {α : Type*} (pop : Fin nPop → α) (fit : α → ℝ) :
    popMaxFitness pop fit =
      if h : 0 < nPop then
        let _ : Nonempty (Fin nPop) := ⟨⟨0, h⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin nPop ↦ fit (pop k))
      else 0 := by rfl

/-- Roulette wheel selection probability `p_k(s)` (`Eq. (2.5)`):
`((α - 1)(f(s) - f̄) + (f_max - f̄)) / (n_pop * (f_max - f̄))` when `f_max ≠ f̄`, falling back
to the uniform distribution `1 / n_pop` when all individuals have equal fitness (`0` if
`n_pop = 0`). -/
noncomputable def rouletteProb {nPop : ℕ} {α : Type*} (pop : Fin nPop → α)
    (fit : α → ℝ) (alpha : ℝ) (k : Fin nPop) : ℝ :=
  let fAvg := popAvgFitness pop fit
  let fMax := popMaxFitness pop fit
  if nPop = 0 then 0
  else if fMax = fAvg then (1 : ℝ) / (nPop : ℝ)
  else (1 / (nPop : ℝ)) *
    (((alpha - 1) * (fit (pop k) - fAvg) + (fMax - fAvg)) / (fMax - fAvg))

theorem rouletteProb_def {nPop : ℕ} {α : Type*} (pop : Fin nPop → α)
    (fit : α → ℝ) (alpha : ℝ) (k : Fin nPop) :
    rouletteProb pop fit alpha k =
      let fAvg := popAvgFitness pop fit
      let fMax := popMaxFitness pop fit
      if nPop = 0 then 0
      else if fMax = fAvg then (1 : ℝ) / (nPop : ℝ)
      else (1 / (nPop : ℝ)) *
        (((alpha - 1) * (fit (pop k) - fAvg) + (fMax - fAvg)) / (fMax - fAvg)) := by rfl

/-- Single-point crossover (`Section 2.2 (ii)`) at cut position `l : Fin (N + 1)`, swapping all
bits at indices `i ≥ l`. -/
def crossover {N : ℕ} (a b : Fin N → Bool) (l : Fin (N + 1)) :
    (Fin N → Bool) × (Fin N → Bool) :=
  (fun i ↦ if i.1 < l.1 then a i else b i, fun i ↦ if i.1 < l.1 then b i else a i)

theorem crossover_def {N : ℕ} (a b : Fin N → Bool) (l : Fin (N + 1)) :
    crossover a b l =
      (fun i ↦ if i.1 < l.1 then a i else b i, fun i ↦ if i.1 < l.1 then b i else a i) := by
  rfl

/-- Bit-flip mutation (`Section 2.2 (iii)`): flips bit `i` iff `mask i = true`. -/
def mutate {N : ℕ} (g mask : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ xor (g i) (mask i)

theorem mutate_def {N : ℕ} (g mask : Fin N → Bool) :
    mutate g mask = fun i ↦ xor (g i) (mask i) := by rfl

@[simp]
theorem mutate_apply {N : ℕ} (g mask : Fin N → Bool) (i : Fin N) :
    mutate g mask i = xor (g i) (mask i) := by rfl

/-- The finite-field general linear group cardinality expression (`Eq. (C.2)`):
`∏_{k=0}^{n-1} ((2L + 1)^n - (2L + 1)^k)`. -/
def glCountFormula (n L : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, ((2 * L + 1) ^ n - (2 * L + 1) ^ k)

theorem glCountFormula_def (n L : ℕ) :
    glCountFormula n L = ∏ k ∈ Finset.range n, ((2 * L + 1) ^ n - (2 * L + 1) ^ k) := by rfl

end GAEnvironment

end Papers.arxiv_2306_06159

end
