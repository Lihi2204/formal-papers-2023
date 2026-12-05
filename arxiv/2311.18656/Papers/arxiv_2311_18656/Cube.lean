module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bialas-Ciez, D. J. Kenne, A. Sommariva,
   M. Vianello, "Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex
   and ball", arXiv:2311.18656, https://arxiv.org/abs/2311.18656v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Basic
public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.ChebyshevCube
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Evaluating Lebesgue Constants by Chebyshev Polynomial Meshes on the Cube

Formalization of Section 2.1 (and Section 1 cube/box mesh properties) of Bialas-Ciez, Kenne,
Sommariva, and Vianello, "Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube,
simplex and ball" (`arXiv:2311.18656v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): Chebyshev zero/Lobatto grids, polynomial dimension
$\binom{n+d}{n}$, optimal mesh admissibility on `unitCube` and general boxes, Lebesgue constant
estimates, Lagrange interpolation, discrete weighted least-squares (including span, linear
dependence for $M > N$, and square coincidence with Lagrange interpolation), Sloan's
hyperinterpolation, and concrete witnesses.

## Main declarations

* `chebyshevPoints`, `chebyshevLobattoPoints`, `cubeChebyshevGrid`, `cubeChebyshevLobattoGrid`,
  `finrank_polyRestrictionSubmodule_cube`, `admissiblePolyMesh_cubeChebyshevGrid`,
  `admissiblePolyMesh_cubeChebyshevLobattoGrid`, `isOptimalPolyMesh_cubeChebyshevGrid`,
  `isOptimalPolyMesh_cubeChebyshevLobattoGrid`, `affine_image_cube_mesh`, `boxSet`,
  `boxAffineEquiv`, `admissiblePolyMesh_box`.
* `lebesgueConstant_eq_norm_cube`, `lebesgueConstant_bounds_cube`,
  `lebesgueConstant_bounds_cube_lobatto`, `tendsto_lebesgueMeshNorm_cube`, `relError_lebesgue_cube`,
  `asymptotic_chebyshevConstant_sub_one`, `absError_lebesgue_cube`, `midpointApprox_cube`,
  `midpointRelError_lebesgue_cube`.
* `vandermondeMatrix`, `lagrangeCardinal`, `lagrangeCardinals_eq_vandermonde_ratio`,
  `lagrangeBasis`, `discreteWeightedInner`, `reproducingKernel`, `weightedLeastSquaresCLM`,
  `weightedLeastSquares_eq_reproducingKernel`, `span_weightedLeastSquaresWeights`,
  `not_linearIndependent_weightedLeastSquaresWeights_of_lt`,
  `weightedLeastSquaresCLM_eq_lagrange_of_isUnit_vandermonde`, `fourierProjectionCLM`,
  `hyperinterpolationCLM`, `hyperinterpolation_eq_weightedLeastSquares`.

## Source correspondence

* `main.tex` (Section 1 & Section 2.1): Equation (1) and optimal
  meshes (`finrank_polyRestrictionSubmodule_cube`, `isOptimalPolyMesh_cubeChebyshevGrid`,
  `isOptimalPolyMesh_cubeChebyshevLobattoGrid`), Lemma 1 & box affine invariance
  (`admissiblePolyMesh_cubeChebyshevGrid`, `admissiblePolyMesh_cubeChebyshevLobattoGrid`,
  `affine_image_cube_mesh`, `boxSet`, `admissiblePolyMesh_box`), Proposition 1
  (`lebesgueConstant_eq_norm_cube`, `lebesgueConstant_bounds_cube*`), Remark 1
  (`tendsto_lebesgueMeshNorm_cube*`, `relError_lebesgue_cube*`,
  `asymptotic_chebyshevConstant_sub_one`, `absError_lebesgue_cube*`, `midpointApprox_cube*`,
  `midpointRelError_lebesgue_cube*`), and Remark 2 (`vandermondeMatrix`, `lagrangeCardinal`,
  `lagrangeCardinals_eq_vandermonde_ratio`, `lagrangeBasis`, `weightedLeastSquaresCLM`,
  `weightedLeastSquares_eq_reproducingKernel`, `span_weightedLeastSquaresWeights`,
  `not_linearIndependent_weightedLeastSquaresWeights_of_lt`,
  `weightedLeastSquaresCLM_eq_lagrange_of_isUnit_vandermonde`, `hyperinterpolationCLM`,
  `hyperinterpolation_eq_weightedLeastSquares`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2311_18656

/-! ### 1. Chebyshev Points, Product Grids, and Admissible Polynomial Meshes -/

section ChebyshevGrids

/-- The finite set of `k` first-kind Chebyshev zero nodes `cos((2 * j + 1) * π / (2 * k))` in
`(-1, 1)`. -/
noncomputable def chebyshevPoints (k : ℕ) : Finset ℝ := chebyshevZeroFinset k

/-- Definitional equation for `chebyshevPoints`. -/
theorem chebyshevPoints_def (k : ℕ) : chebyshevPoints k = chebyshevZeroFinset k := rfl

/-- Membership characterization for `chebyshevPoints`. -/
@[simp, grind =]
theorem mem_chebyshevPoints {k : ℕ} {x : ℝ} :
    x ∈ chebyshevPoints k ↔
      ∃ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) = x :=
  mem_chebyshevZeroFinset

/-- Exact cardinality `(chebyshevPoints k).card = k`. -/
@[simp, grind =]
theorem card_chebyshevPoints (k : ℕ) : (chebyshevPoints k).card = k := by
  rw [chebyshevPoints_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact card_chebyshevZeroFinset hk

/-- Every node in `chebyshevPoints k` lies strictly in `(-1, 1)`. -/
theorem chebyshevPoints_subset_Ioo (k : ℕ) :
    (chebyshevPoints k : Set ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := chebyshevZeroFinset_subset_Ioo k

/-- Every node in `chebyshevPoints k` lies in `[-1, 1]`. -/
theorem chebyshevPoints_subset_Icc (k : ℕ) :
    (chebyshevPoints k : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := chebyshevZeroFinset_subset_Icc k

/-- The finite set of `k + 1` Chebyshev–Lobatto extrema `cos(j * π / k)` in `[-1, 1]`. -/
noncomputable def chebyshevLobattoPoints (k : ℕ) : Finset ℝ := chebyshevLobattoFinset k

/-- Definitional equation for `chebyshevLobattoPoints`. -/
theorem chebyshevLobattoPoints_def (k : ℕ) :
    chebyshevLobattoPoints k = chebyshevLobattoFinset k := rfl

/-- Membership characterization for `chebyshevLobattoPoints`. -/
@[simp, grind =]
theorem mem_chebyshevLobattoPoints {k : ℕ} {x : ℝ} :
    x ∈ chebyshevLobattoPoints k ↔
      ∃ j ∈ Finset.range (k + 1), Real.cos ((j : ℝ) * Real.pi / (k : ℝ)) = x :=
  mem_chebyshevLobattoFinset

/-- Exact cardinality `(chebyshevLobattoPoints k).card = k + 1`. -/
@[simp, grind =]
theorem card_chebyshevLobattoPoints (k : ℕ) : (chebyshevLobattoPoints k).card = k + 1 :=
  card_chebyshevLobattoFinset k

/-- Every node in `chebyshevLobattoPoints k` lies in `[-1, 1]`. -/
theorem chebyshevLobattoPoints_subset_Icc (k : ℕ) :
    (chebyshevLobattoPoints k : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := chebyshevLobattoFinset_subset_Icc k

/-- The `d`-dimensional product Chebyshev zero grid `(chebyshevPoints (m * n))^d` on
`[-1, 1]^d`. -/
noncomputable def cubeChebyshevGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  cubeGrid d (chebyshevPoints (m * n))

/-- Definitional equation for `cubeChebyshevGrid`. -/
theorem cubeChebyshevGrid_def (d m n : ℕ) :
    cubeChebyshevGrid d m n = cubeGrid d (chebyshevPoints (m * n)) := rfl

/-- Membership characterization for `cubeChebyshevGrid`. -/
@[simp, grind =]
theorem mem_cubeChebyshevGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeChebyshevGrid d m n ↔ ∀ i : Fin d, x i ∈ chebyshevPoints (m * n) := mem_cubeGrid

/-- Exact cardinality `(cubeChebyshevGrid d m n).card = (m * n) ^ d`. -/
@[simp, grind =]
theorem card_cubeChebyshevGrid (d m n : ℕ) : (cubeChebyshevGrid d m n).card = (m * n) ^ d := by
  rw [cubeChebyshevGrid_def, card_cubeGrid, card_chebyshevPoints]

/-- Every point of `cubeChebyshevGrid d m n` belongs to `unitCube d`. -/
theorem cubeChebyshevGrid_subset_unitCube (d m n : ℕ) :
    (cubeChebyshevGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d := by
  rw [unitCube_def]; exact cubeGrid_subset_unitCube (chebyshevPoints_subset_Icc (m * n))

/-- The `d`-dimensional product Chebyshev–Lobatto grid `(chebyshevLobattoPoints (m * n))^d` on
`[-1, 1]^d`. -/
noncomputable def cubeChebyshevLobattoGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  cubeGrid d (chebyshevLobattoPoints (m * n))

/-- Definitional equation for `cubeChebyshevLobattoGrid`. -/
theorem cubeChebyshevLobattoGrid_def (d m n : ℕ) :
    cubeChebyshevLobattoGrid d m n = cubeGrid d (chebyshevLobattoPoints (m * n)) := rfl

/-- Membership characterization for `cubeChebyshevLobattoGrid`. -/
@[simp, grind =]
theorem mem_cubeChebyshevLobattoGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeChebyshevLobattoGrid d m n ↔ ∀ i : Fin d, x i ∈ chebyshevLobattoPoints (m * n) :=
  mem_cubeGrid

/-- Exact cardinality `(cubeChebyshevLobattoGrid d m n).card = (m * n + 1) ^ d`. -/
@[simp, grind =]
theorem card_cubeChebyshevLobattoGrid (d m n : ℕ) :
    (cubeChebyshevLobattoGrid d m n).card = (m * n + 1) ^ d := by
  rw [cubeChebyshevLobattoGrid_def, card_cubeGrid, card_chebyshevLobattoPoints]

/-- Every point of `cubeChebyshevLobattoGrid d m n` belongs to `unitCube d`. -/
theorem cubeChebyshevLobattoGrid_subset_unitCube (d m n : ℕ) :
    (cubeChebyshevLobattoGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d := by
  rw [unitCube_def]; exact cubeGrid_subset_unitCube (chebyshevLobattoPoints_subset_Icc (m * n))

/-- Product Chebyshev zero grids form an admissible polynomial mesh on `unitCube d` for `1 ≤ d`
and `2 ≤ m`, with constant `chebyshevConstant m = sec(π / (2 m))` and exponent `d`. -/
theorem admissiblePolyMesh_cubeChebyshevGrid {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitCube d) (cubeChebyshevGrid d m) (chebyshevConstant m) d := by
  refine ⟨fun n _ ↦ cubeChebyshevGrid_subset_unitCube d m n, fun n hn ↦
    ⟨cubeChebyshevGrid_subset_unitCube d m n, fun p hp ↦ ?_⟩,
    ⟨(m : ℝ) ^ d, by positivity, fun n _ ↦ ?_⟩⟩
  · rw [unitCube_def, cubeChebyshevGrid_def, chebyshevPoints_def]
    exact supNormOn_unitCube_le_of_isChebyshevAngleNet hd hm hn
      (chebyshevZeroFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn)) hp
  · rw [card_cubeChebyshevGrid, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.rpow_natCast]

/-- Product Chebyshev–Lobatto grids form an admissible polynomial mesh on `unitCube d` for `1 ≤ d`
and `2 ≤ m`, with constant `chebyshevConstant m = sec(π / (2 m))` and exponent `d`. -/
theorem admissiblePolyMesh_cubeChebyshevLobattoGrid {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitCube d) (cubeChebyshevLobattoGrid d m) (chebyshevConstant m) d := by
  refine ⟨fun n _ ↦ cubeChebyshevLobattoGrid_subset_unitCube d m n, fun n hn ↦
    ⟨cubeChebyshevLobattoGrid_subset_unitCube d m n, fun p hp ↦ ?_⟩,
    ⟨((m + 1 : ℕ) : ℝ) ^ d, by positivity, fun n hn ↦ ?_⟩⟩
  · rw [unitCube_def, cubeChebyshevLobattoGrid_def, chebyshevLobattoPoints_def]
    exact supNormOn_unitCube_le_of_isChebyshevAngleNet hd hm hn
      (chebyshevLobattoFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn)) hp
  · have hle : m * n + 1 ≤ (m + 1) * n := by nlinarith
    have hpow : ((cubeChebyshevLobattoGrid d m n).card : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d := by
      rw [card_cubeChebyshevLobattoGrid]
      exact_mod_cast (Nat.pow_le_pow_left hle d).trans_eq (Nat.mul_pow (m + 1) n d)
    simpa [Real.rpow_natCast] using hpow

/-- Dimension formula `dim P_n([-1, 1]^d) = Nat.choose (n + d) n` on `unitCube d`. -/
theorem finrank_polyRestrictionSubmodule_cube (d n : ℕ) :
    Module.finrank ℝ (polyRestrictionSubmodule (unitCube d) n) = (n + d).choose n :=
  finrank_polyRestrictionSubmodule_eq_choose (isPolyDetermining_unitCube d) n

/-- Product Chebyshev zero grids form an optimal polynomial mesh on `unitCube d` for `1 ≤ d` and
`2 ≤ m`, with constant `chebyshevConstant m`. -/
theorem isOptimalPolyMesh_cubeChebyshevGrid {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsOptimalPolyMesh d (unitCube d) (cubeChebyshevGrid d m) (chebyshevConstant m) :=
  admissiblePolyMesh_cubeChebyshevGrid hd hm

/-- Product Chebyshev–Lobatto grids form an optimal polynomial mesh on `unitCube d` for `1 ≤ d`
and `2 ≤ m`, with constant `chebyshevConstant m`. -/
theorem isOptimalPolyMesh_cubeChebyshevLobattoGrid {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsOptimalPolyMesh d (unitCube d) (cubeChebyshevLobattoGrid d m) (chebyshevConstant m) :=
  admissiblePolyMesh_cubeChebyshevLobattoGrid hd hm

/-- Affine transfer of `cubeChebyshevGrid d m` onto any affinely equivalent parallelepiped
`A '' unitCube d`, preserving the mesh constant `chebyshevConstant m` and exponent `d`. -/
theorem affine_image_cube_mesh {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (A '' unitCube d)
      (fun n ↦ (cubeChebyshevGrid d m n).map A.toEquiv.toEmbedding)
      (chebyshevConstant m) d :=
  (admissiblePolyMesh_cubeChebyshevGrid hd hm).image_affineEquiv A

/-- The `d`-dimensional axis-aligned box `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin d)`. -/
def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional equation for `boxSet`. -/
theorem boxSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxSet a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- Coordinate affine equivalence mapping `unitCube d` onto a non-degenerate box `boxSet a b`
via `t_i ↦ ((b i - a i) / 2) * t_i + (b i + a i) / 2`. -/
noncomputable def boxAffineEquiv {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (({ toFun := fun t ↦ WithLp.toLp 2 fun i ↦ ((b i - a i) / 2) * t i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      invFun := fun x ↦ WithLp.toLp 2 fun i ↦ (2 / (b i - a i)) * x i
      left_inv := fun _ ↦ by ext i; dsimp; field_simp [(sub_pos.mpr (hab i)).ne']
      right_inv := fun _ ↦ by ext i; dsimp; field_simp [(sub_pos.mpr (hab i)).ne'] } :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toAffineEquiv).trans
    (AffineEquiv.vaddConst ℝ (WithLp.toLp 2 fun i ↦ (b i + a i) / 2))

/-- Coordinatewise action of `boxAffineEquiv`. -/
@[simp, grind =]
theorem boxAffineEquiv_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    boxAffineEquiv hab t i = ((b i - a i) / 2) * t i + (b i + a i) / 2 := by
  simp [boxAffineEquiv, add_comm]

/-- `boxAffineEquiv` maps `unitCube d` bijectively onto `boxSet a b`. -/
theorem boxAffineEquiv_image_unitCube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    boxAffineEquiv hab '' unitCube d = boxSet a b := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩ i
    simp only [boxAffineEquiv_apply, Set.mem_Icc]
    exact ⟨by nlinarith [hab i, (ht i).1], by nlinarith [hab i, (ht i).2]⟩
  · intro hx
    refine ⟨(boxAffineEquiv hab).symm x, fun i ↦ ?_, (boxAffineEquiv hab).apply_symm_apply x⟩
    have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      ((boxAffineEquiv hab).apply_symm_apply x)
    rw [boxAffineEquiv_apply] at hi
    exact ⟨by nlinarith [hab i, (hx i).1, hi], by nlinarith [hab i, (hx i).2, hi]⟩

/-- Admissible polynomial mesh on any non-degenerate `d`-box `boxSet a b` (`∀ i, a i < b i`)
with invariant constant `chebyshevConstant m` and optimal exponent `d`. -/
theorem admissiblePolyMesh_box {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    IsAdmissiblePolyMesh d (boxSet a b)
      (fun n ↦ (cubeChebyshevGrid d m n).map (boxAffineEquiv hab).toEquiv.toEmbedding)
      (chebyshevConstant m) d :=
  boxAffineEquiv_image_unitCube hab ▸ affine_image_cube_mesh hd hm (boxAffineEquiv hab)

end ChebyshevGrids

/-! ### 2. Lebesgue Constant Estimates on the Cube -/

section LebesgueBounds

/-- Operator norm identity on `unitCube d`: `lebesgueConstant (unitCube d) φ` equals
`‖samplingOperator (unitCube d) ξ φ‖` whenever `ξ` is injective. -/
theorem lebesgueConstant_eq_norm_cube {d M : ℕ} (ξ : Fin M → unitCube d)
    (φ : Fin M → C(unitCube d, ℝ)) (hξ : Function.Injective ξ) :
    lebesgueConstant (unitCube d) φ = ‖samplingOperator (unitCube d) ξ φ‖ :=
  (norm_samplingOperator_eq_lebesgueConstant (unitCube d) ξ φ hξ).symm

/-- Two-sided Lebesgue constant estimate on `unitCube d` using product Chebyshev zero grids for
any polynomial family in `polyRestrictionSubmodule (unitCube d) n`. -/
theorem lebesgueConstant_bounds_cube {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ φ‖ ∧
    ‖samplingOperator (unitCube d) ξ φ‖ ≤
      chebyshevConstant m * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitCube d) ξ φ (cubeChebyshevGrid d m n)
    (chebyshevConstant m) hξ hφ ((admissiblePolyMesh_cubeChebyshevGrid hd hm).isPolyNormingSet hn)
    (chebyshevConstant_pos hm).le

/-- Two-sided Lebesgue constant estimate on `unitCube d` using product Chebyshev–Lobatto grids for
any polynomial family in `polyRestrictionSubmodule (unitCube d) n`. -/
theorem lebesgueConstant_bounds_cube_lobatto {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ φ‖ ∧
    ‖samplingOperator (unitCube d) ξ φ‖ ≤
      chebyshevConstant m * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitCube d) ξ φ (cubeChebyshevLobattoGrid d m n)
    (chebyshevConstant m) hξ hφ
    ((admissiblePolyMesh_cubeChebyshevLobattoGrid hd hm).isPolyNormingSet hn)
    (chebyshevConstant_pos hm).le

/-- Two-sided Lebesgue constant estimate on `unitCube d` using product Chebyshev zero grids when
`φ` spans `polyRestrictionSubmodule (unitCube d) n`. -/
theorem lebesgueConstant_bounds_cube_of_span {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule (unitCube d) n) :
    lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ φ‖ ∧
    ‖samplingOperator (unitCube d) ξ φ‖ ≤
      chebyshevConstant m * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) :=
  lebesgueConstant_bounds_cube hd hm hn ξ hξ φ
    fun i ↦ hφ ▸ Submodule.subset_span (Set.mem_range_self i)

/-- Two-sided Lebesgue constant estimate on `unitCube d` using product Chebyshev–Lobatto grids when
`φ` spans `polyRestrictionSubmodule (unitCube d) n`. -/
theorem lebesgueConstant_bounds_cube_lobatto_of_span {d M m n : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n) (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitCube d, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule (unitCube d) n) :
    lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ φ‖ ∧
    ‖samplingOperator (unitCube d) ξ φ‖ ≤
      chebyshevConstant m * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_cube_lobatto hd hm hn ξ hξ φ
    fun i ↦ hφ ▸ Submodule.subset_span (Set.mem_range_self i)

end LebesgueBounds

/-! ### 3. Convergence, Error Estimates, and Midpoint Approximation -/

section ErrorEstimates

/-- Any sampling projection onto `polyRestrictionSubmodule (unitCube d) n` has operator norm at
least `1`. -/
theorem one_le_norm_samplingOperator_of_proj {d M n : ℕ} (ξ : Fin M → unitCube d)
    (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hproj : ∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
      samplingOperator (unitCube d) ξ φ f = f) :
    1 ≤ ‖samplingOperator (unitCube d) ξ φ‖ := by
  rw [← lebesgueConstant_eq_norm_cube ξ φ hξ]
  exact one_le_lebesgueConstant_of_proj (unitCube d) (nonempty_unitCube d) ξ φ
    (hproj _ (const_mem_polyRestrictionSubmodule (unitCube d) n 1))

private lemma tendsto_lebesgueMeshNorm_of_bounds {L : ℝ} {A : ℕ → ℝ}
    (hbounds : ∀ m ≥ 2, A m ≤ L ∧ L ≤ chebyshevConstant m * A m) :
    Filter.Tendsto A Filter.atTop (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ᶠ m : ℕ in Filter.atTop, ‖A m - L‖ ≤ (chebyshevConstant m - 1) * L := by
    refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    obtain ⟨hAL, hLA⟩ := hbounds m hm
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAL)]
    calc L - A m ≤ chebyshevConstant m * A m - A m := sub_le_sub_right hLA _
      _ = (chebyshevConstant m - 1) * A m := by ring
      _ ≤ (chebyshevConstant m - 1) * L :=
          mul_le_mul_of_nonneg_left hAL (sub_nonneg.mpr (one_lt_chebyshevConstant hm).le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_chebyshevConstant_atTop.sub_const 1).mul_const L)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle

private lemma relError_le_of_bounds {c A L : ℝ} (hc : 1 ≤ c) (hL0 : 0 ≤ L)
    (hAL : A ≤ L) (hLA : L ≤ c * A) : 0 ≤ (L - A) / L ∧ (L - A) / L ≤ c - 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hAL) hL0, ?_⟩
  rcases eq_or_lt_of_le hL0 with rfl | _
  · simp [hc]
  · have hrel := lebesgue_relError_le hc hAL hLA
    rw [abs_of_nonneg (sub_nonneg.mpr hAL)] at hrel
    exact hrel.trans (div_le_self (sub_nonneg.mpr hc) hc)

/-- Convergence of the discrete mesh Lebesgue norm `‖λ_n‖_{X_n^m}` on `cubeChebyshevGrid d m n`
to `‖L_n‖` as `m → ∞` when `ξ` and `φ` are independent of `m`. -/
theorem tendsto_lebesgueMeshNorm_cube {d M n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    Filter.Tendsto (fun m : ℕ ↦ lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitCube d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_of_bounds fun _ hm ↦ lebesgueConstant_bounds_cube hd hm hn ξ hξ φ hφ

/-- Convergence of the discrete mesh Lebesgue norm on `cubeChebyshevLobattoGrid d m n` to
`‖L_n‖` as `m → ∞` when `ξ` and `φ` are independent of `m`. -/
theorem tendsto_lebesgueMeshNorm_cube_lobatto {d M n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    Filter.Tendsto (fun m : ℕ ↦ lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitCube d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_of_bounds
    fun _ hm ↦ lebesgueConstant_bounds_cube_lobatto hd hm hn ξ hξ φ hφ

/-- Relative error estimate `0 ≤ (‖L_n‖ - ‖λ_n‖_{X_n^m}) / ‖L_n‖ ≤ c_m - 1` on
`cubeChebyshevGrid d m n`. -/
theorem relError_lebesgue_cube {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    0 ≤ (‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n)) /
        ‖samplingOperator (unitCube d) ξ φ‖ ∧
      (‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n)) /
        ‖samplingOperator (unitCube d) ξ φ‖ ≤ chebyshevConstant m - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube hd hm hn ξ hξ φ hφ
  relError_le_of_bounds (one_lt_chebyshevConstant hm).le (norm_nonneg _) hAL hLA

/-- Relative error estimate `0 ≤ (‖L_n‖ - ‖λ_n‖_{X_n^m}) / ‖L_n‖ ≤ c_m - 1` on
`cubeChebyshevLobattoGrid d m n`. -/
theorem relError_lebesgue_cube_lobatto {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    0 ≤ (‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitCube d) ξ φ‖ ∧
      (‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitCube d) ξ φ‖ ≤ chebyshevConstant m - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube_lobatto hd hm hn ξ hξ φ hφ
  relError_le_of_bounds (one_lt_chebyshevConstant hm).le (norm_nonneg _) hAL hLA

/-- Second-order asymptotic equivalence `(chebyshevConstant m - 1) / (π^2 / (8 * m^2)) → 1` as
`m → ∞`. -/
theorem asymptotic_chebyshevConstant_sub_one :
    Filter.Tendsto (fun m : ℕ ↦ (chebyshevConstant m - 1) / (Real.pi ^ 2 / (8 * (m : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have hpi : Real.pi ^ 2 / 8 ≠ 0 := by positivity
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ ((chebyshevConstant m - 1) * (m : ℝ) ^ 2) / (Real.pi ^ 2 / 8))
      Filter.atTop (nhds ((Real.pi ^ 2 / 8) / (Real.pi ^ 2 / 8))) :=
    tendsto_chebyshevConstant_sub_one_mul_sq.div_const (Real.pi ^ 2 / 8)
  rw [div_self hpi] at hdiv
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hm_ne, Real.pi_ne_zero]

/-- Absolute error estimate `0 ≤ ‖L_n‖ - ‖λ_n‖_{X_n^m} ≤ (c_m - 1) * ‖λ_n‖_{X_n^m}` on
`cubeChebyshevGrid d m n`. -/
theorem absError_lebesgue_cube {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    0 ≤ ‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) ∧
      ‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) ≤
        (chebyshevConstant m - 1) * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube hd hm hn ξ hξ φ hφ
  ⟨sub_nonneg.mpr hAL, by linarith⟩

/-- Absolute error estimate `0 ≤ ‖L_n‖ - ‖λ_n‖_{X_n^m} ≤ (c_m - 1) * ‖λ_n‖_{X_n^m}` on
`cubeChebyshevLobattoGrid d m n`. -/
theorem absError_lebesgue_cube_lobatto {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    0 ≤ ‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) ∧
      ‖samplingOperator (unitCube d) ξ φ‖ -
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) ≤
        (chebyshevConstant m - 1) *
          lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube_lobatto hd hm hn ξ hξ φ hφ
  ⟨sub_nonneg.mpr hAL, by linarith⟩

/-- Midpoint approximation `(1 + chebyshevConstant m) / 2 * ‖λ_n‖_{X_n^m}` on
`cubeChebyshevGrid d m n`. -/
noncomputable def midpointApprox_cube {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitCube d, ℝ)) : ℝ :=
  (1 + chebyshevConstant m) / 2 * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n)

/-- Definitional equation for `midpointApprox_cube`. -/
theorem midpointApprox_cube_def {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitCube d, ℝ)) :
    midpointApprox_cube m n φ =
      (1 + chebyshevConstant m) / 2 * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevGrid d m n) :=
  rfl

/-- Midpoint approximation `(1 + chebyshevConstant m) / 2 * ‖λ_n‖_{X_n^m}` on
`cubeChebyshevLobattoGrid d m n`. -/
noncomputable def midpointApprox_cube_lobatto {d M : ℕ} (m n : ℕ)
    (φ : Fin M → C(unitCube d, ℝ)) : ℝ :=
  (1 + chebyshevConstant m) / 2 * lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n)

/-- Definitional equation for `midpointApprox_cube_lobatto`. -/
theorem midpointApprox_cube_lobatto_def {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitCube d, ℝ)) :
    midpointApprox_cube_lobatto m n φ =
      (1 + chebyshevConstant m) / 2 *
        lebesgueMeshNorm (unitCube d) φ (cubeChebyshevLobattoGrid d m n) := rfl

/-- Midpoint relative error bound `|‖L_n‖ - Λ_n^m| / ‖L_n‖ ≤ (c_m - 1) / 2` on
`cubeChebyshevGrid d m n`. -/
theorem midpointRelError_lebesgue_cube {d M m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitCube d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    |‖samplingOperator (unitCube d) ξ φ‖ - midpointApprox_cube m n φ| /
      ‖samplingOperator (unitCube d) ξ φ‖ ≤ (chebyshevConstant m - 1) / 2 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube hd hm hn ξ hξ φ hφ
  lebesgue_midpoint_relError_true_le (one_lt_chebyshevConstant hm).le hAL hLA

/-- Midpoint relative error bound `|‖L_n‖ - Λ_n^m| / ‖L_n‖ ≤ (c_m - 1) / 2` on
`cubeChebyshevLobattoGrid d m n`. -/
theorem midpointRelError_lebesgue_cube_lobatto {d M m n : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n) (ξ : Fin M → unitCube d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitCube d, ℝ)) (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitCube d) n) :
    |‖samplingOperator (unitCube d) ξ φ‖ - midpointApprox_cube_lobatto m n φ| /
      ‖samplingOperator (unitCube d) ξ φ‖ ≤ (chebyshevConstant m - 1) / 2 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_cube_lobatto hd hm hn ξ hξ φ hφ
  lebesgue_midpoint_relError_true_le (one_lt_chebyshevConstant hm).le hAL hLA

end ErrorEstimates

/-! ### 4. Lagrange Interpolation, Weighted Least-Squares, and Hyperinterpolation -/

section Projectors

/-! #### 4a. Vandermonde Matrices and Lagrange Cardinal Polynomials -/

/-- Vandermonde-like matrix `V_n(Z) = [p_j(z_i)]` for nodes
`z : Fin k → EuclideanSpace ℝ (Fin d)` and polynomials `p : Fin N → MvPolynomial (Fin d) ℝ`. -/
noncomputable def vandermondeMatrix {d k N : ℕ}
    (z : Fin k → EuclideanSpace ℝ (Fin d)) (p : Fin N → MvPolynomial (Fin d) ℝ) :
    Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of fun i j ↦ MvPolynomial.eval (fun r ↦ z i r) (p j)

/-- Definitional equation for `vandermondeMatrix`. -/
theorem vandermondeMatrix_def {d k N : ℕ}
    (z : Fin k → EuclideanSpace ℝ (Fin d)) (p : Fin N → MvPolynomial (Fin d) ℝ) :
    vandermondeMatrix z p = Matrix.of fun i j ↦ MvPolynomial.eval (fun r ↦ z i r) (p j) := rfl

/-- Entrywise evaluation of `vandermondeMatrix`. -/
@[simp, grind =]
theorem vandermondeMatrix_apply {d k N : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin d))
    (p : Fin N → MvPolynomial (Fin d) ℝ) (i : Fin k) (j : Fin N) :
    vandermondeMatrix z p i j = MvPolynomial.eval (fun r ↦ z i r) (p j) := rfl

private lemma vandermondeMatrix_updateRow {d N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    vandermondeMatrix (Function.update z j x) p =
      (vandermondeMatrix z p).updateRow j (fun k ↦ MvPolynomial.eval (fun r ↦ x r) (p k)) := by
  ext i k
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma adjugate_mul_apply_eq_ite {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k m : Fin N) :
    ∑ j : Fin N, A.adjugate k j * A j m = if k = m then A.det else 0 := by
  rw [← Matrix.mul_apply, Matrix.adjugate_mul]; simp [Matrix.one_apply]

private lemma det_updateRow_eq_sum_adjugate {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.det ≠ 0) (j : Fin N) (u : Fin N → ℝ) :
    (A.updateRow j u).det = ∑ k : Fin N, u k * A.adjugate k j := by
  let c : Fin N → ℝ := fun i ↦ A.det⁻¹ * ∑ k : Fin N, u k * A.adjugate k i
  have hu_eq : u = ∑ i : Fin N, c i • A i := by
    ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    calc u m = A.det⁻¹ * u m * A.det := by field_simp [hA]
      _ = ∑ k : Fin N, A.det⁻¹ * u k * (if k = m then A.det else 0) := by simp
      _ = ∑ k : Fin N, A.det⁻¹ * u k * ∑ i : Fin N, A.adjugate k i * A i m :=
          Finset.sum_congr rfl fun k _ ↦
            congrArg (A.det⁻¹ * u k * ·) (adjugate_mul_apply_eq_ite A k m).symm
      _ = ∑ k : Fin N, ∑ i : Fin N, (A.det⁻¹ * u k * A.adjugate k i) * A i m :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin N, (A.det⁻¹ * ∑ k : Fin N, u k * A.adjugate k i) * A i m := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  nth_rw 1 [hu_eq]; rw [Matrix.det_updateRow_sum]; dsimp [c]; field_simp [hA]

private lemma vandermonde_ratio_eq_linear_comb {d N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    (vandermondeMatrix (Function.update z j x) p).det / (vandermondeMatrix z p).det =
      ∑ k : Fin N, ((vandermondeMatrix z p).det⁻¹ * (vandermondeMatrix z p).adjugate k j) *
        MvPolynomial.eval (fun r ↦ x r) (p k) := by
  set V := vandermondeMatrix z p
  rw [vandermondeMatrix_updateRow]
  by_cases hV : V.det = 0
  · simp [hV]
  · rw [det_updateRow_eq_sum_adjugate V hV, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The `j`-th Lagrange cardinal polynomial
`ℓ_j(x) = det(V_n(Function.update ξ j x)) / det(V_n(ξ))` in `C(K, ℝ)`. -/
noncomputable def lagrangeCardinal {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) : C(K, ℝ) where
  toFun x := (vandermondeMatrix (Function.update (fun i ↦ (ξ i).1) j x.1) p).det /
    (vandermondeMatrix (fun i ↦ (ξ i).1) p).det
  continuous_toFun := by
    have heq : (fun x : K ↦
        (vandermondeMatrix (Function.update (fun i ↦ (ξ i).1) j x.1) p).det /
          (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) =
        fun x : K ↦ ∑ k : Fin N, ((vandermondeMatrix (fun i ↦ (ξ i).1) p).det⁻¹ *
          (vandermondeMatrix (fun i ↦ (ξ i).1) p).adjugate k j) * evalOnSet K (p k) x := by
      ext x
      simpa [evalOnSet_apply] using vandermonde_ratio_eq_linear_comb (fun i ↦ (ξ i).1) p j x.1
    rw [heq]; fun_prop

/-- Definitional equation for `lagrangeCardinal`. -/
theorem lagrangeCardinal_def {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) :
    lagrangeCardinal K ξ p j =
      ⟨fun x : K ↦ (vandermondeMatrix (Function.update (fun i ↦ (ξ i).1) j x.1) p).det /
        (vandermondeMatrix (fun i ↦ (ξ i).1) p).det,
        (lagrangeCardinal K ξ p j).continuous⟩ := rfl

/-- Pointwise evaluation of `lagrangeCardinal`. -/
@[simp, grind =]
theorem lagrangeCardinal_apply {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) (x : K) :
    lagrangeCardinal K ξ p j x =
      (vandermondeMatrix (Function.update (fun i ↦ (ξ i).1) j x.1) p).det /
        (vandermondeMatrix (fun i ↦ (ξ i).1) p).det := rfl

/-- Each Lagrange cardinal polynomial lies in the span of `{evalOnSet K (p k)}`. -/
theorem lagrangeCardinal_mem_span {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ) (j : Fin N) :
    lagrangeCardinal K ξ p j ∈ Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) := by
  let V := vandermondeMatrix (fun i ↦ (ξ i).1) p
  have heq : lagrangeCardinal K ξ p j =
      ∑ k : Fin N, (V.det⁻¹ * V.adjugate k j) • evalOnSet K (p k) := by
    ext x
    simp only [lagrangeCardinal_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalOnSet_apply]
    exact vandermonde_ratio_eq_linear_comb (fun i ↦ (ξ i).1) p j x.1
  rw [heq]; exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Each Lagrange cardinal polynomial belongs to `polyRestrictionSubmodule K n` whenever
`∀ k, (p k).totalDegree ≤ n`. -/
theorem lagrangeCardinal_mem_polyRestrictionSubmodule {d N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp : ∀ k, (p k).totalDegree ≤ n) (j : Fin N) :
    lagrangeCardinal K ξ p j ∈ polyRestrictionSubmodule K n :=
  (Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact mem_polyRestrictionSubmodule_iff.mpr ⟨p k, hp k, rfl⟩))
    (lagrangeCardinal_mem_span K ξ p j)

/-- Kronecker delta property `ℓ_j(ξ_i) = δ_{ij}` at unisolvent nodes. -/
theorem lagrangeCardinal_apply_node {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) (i j : Fin N) :
    lagrangeCardinal K ξ p j (ξ i) = if i = j then 1 else 0 := by
  let V := vandermondeMatrix (fun r ↦ (ξ r).1) p
  have hdet : V.det ≠ 0 := isUnit_iff_ne_zero.mp hξ
  change (vandermondeMatrix (Function.update (fun r ↦ (ξ r).1) j (ξ i).1) p).det / V.det =
    if i = j then 1 else 0
  rcases eq_or_ne i j with rfl | hij
  · simp [Function.update_eq_self, V, div_self hdet]
  · simp only [hij, ↓reduceIte]; rw [vandermondeMatrix_updateRow]
    have hrow : (fun k : Fin N ↦ MvPolynomial.eval (fun r ↦ (ξ i).1 r) (p k)) = V i := rfl
    rw [hrow, Matrix.det_updateRow_eq_zero hij, zero_div]

/-- Unisolvent nodes `ξ : Fin N → K` (`IsUnit (vandermondeMatrix ξ p).det`) are pairwise
distinct. -/
theorem injective_of_isUnit_vandermondeMatrix {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) : Function.Injective ξ := by
  intro i₁ i₂ h; by_contra hne
  have h1 := lagrangeCardinal_apply_node K ξ p hξ i₁ i₁
  have h2 := lagrangeCardinal_apply_node K ξ p hξ i₂ i₁
  rw [h] at h1; rw [h1] at h2; simp at h2; exact hne h2.symm

/-- Lagrange cardinal polynomials at unisolvent nodes `ξ` belong to `polyRestrictionSubmodule K n`,
satisfy `ℓ_j(ξ_i) = δ_{ij}`, form a basis of `polyRestrictionSubmodule K n`, and are uniquely
determined by the Kronecker delta property on `polyRestrictionSubmodule K n`. -/
theorem lagrangeCardinals_eq_vandermonde_ratio {d N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    (∀ j, lagrangeCardinal K ξ p j ∈ polyRestrictionSubmodule K n) ∧
      (∀ i j, lagrangeCardinal K ξ p j (ξ i) = if i = j then 1 else 0) ∧
      (LinearIndependent ℝ (lagrangeCardinal K ξ p) ∧
        Submodule.span ℝ (Set.range (lagrangeCardinal K ξ p)) = polyRestrictionSubmodule K n) ∧
      ∀ (ℓ' : Fin N → C(K, ℝ)), (∀ j, ℓ' j ∈ polyRestrictionSubmodule K n) →
        (∀ i j, ℓ' j (ξ i) = if i = j then 1 else 0) → ℓ' = lagrangeCardinal K ξ p := by
  have hmem : ∀ j, lagrangeCardinal K ξ p j ∈ polyRestrictionSubmodule K n :=
    fun j ↦ hp_span ▸ lagrangeCardinal_mem_span K ξ p j
  have hdelta : ∀ i j, lagrangeCardinal K ξ p j (ξ i) = if i = j then 1 else 0 :=
    lagrangeCardinal_apply_node K ξ p hξ
  have hlin : LinearIndependent ℝ (lagrangeCardinal K ξ p) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hci := congr_arg (fun f : C(K, ℝ) ↦ f (ξ i)) hc
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hci
    simp_rw [hdelta i] at hci; simpa using hci
  have hspan : Submodule.span ℝ (Set.range (lagrangeCardinal K ξ p)) =
      polyRestrictionSubmodule K n := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j))
      (hp_span ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨m, rfl⟩
    let V := vandermondeMatrix (fun i ↦ (ξ i).1) p
    have hdet : V.det ≠ 0 := isUnit_iff_ne_zero.mp hξ
    have hm_eq : evalOnSet K (p m) = ∑ j : Fin N, V j m • lagrangeCardinal K ξ p j := by
      ext x
      simp only [evalOnSet_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lagrangeCardinal_apply]
      simp_rw [vandermonde_ratio_eq_linear_comb (fun i ↦ (ξ i).1) p _ x.1, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc MvPolynomial.eval (fun r ↦ x.1 r) (p m)
          = ∑ k : Fin N, V.det⁻¹ * (if k = m then V.det else 0) *
              MvPolynomial.eval (fun r ↦ x.1 r) (p k) := by simp [hdet]
        _ = ∑ k : Fin N, V.det⁻¹ * (∑ j : Fin N, V.adjugate k j * V j m) *
              MvPolynomial.eval (fun r ↦ x.1 r) (p k) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [adjugate_mul_apply_eq_ite]
        _ = ∑ k : Fin N, ∑ j : Fin N, V j m *
              ((V.det⁻¹ * V.adjugate k j) * MvPolynomial.eval (fun r ↦ x.1 r) (p k)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    change evalOnSet K (p m) ∈ _; rw [hm_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨hmem, hdelta, ⟨hlin, hspan⟩, fun ℓ' hℓ'_mem hℓ'_delta ↦ ?_⟩
  ext j x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan ▸ hℓ'_mem j)
  have hc_eq : ∀ k : Fin N, c k = if k = j then 1 else 0 := fun k ↦ by
    have hk := congr_arg (fun f : C(K, ℝ) ↦ f (ξ k)) hc
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    simp_rw [hdelta k] at hk; have hk' : c k = ℓ' j (ξ k) := by simpa using hk
    rw [hk', hℓ'_delta k j]
  rw [← hc]; simp [hc_eq]

/-- Basis of `polyRestrictionSubmodule K n` formed by the Lagrange cardinal polynomials at
unisolvent nodes `ξ : Fin N → K`. -/
noncomputable def lagrangeBasis {d N n : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin N → K) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    Module.Basis (Fin N) ℝ (polyRestrictionSubmodule K n) := by
  have hres := lagrangeCardinals_eq_vandermonde_ratio K ξ p hp_span hξ
  let φsub : Fin N → polyRestrictionSubmodule K n := fun j ↦ ⟨lagrangeCardinal K ξ p j, hres.1 j⟩
  have hlin : LinearIndependent ℝ φsub := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hc' : ∑ i : Fin N, c i • lagrangeCardinal K ξ p i = 0 := by
      ext x; simpa [φsub] using congr_arg (fun f : polyRestrictionSubmodule K n ↦ f.1 x) hc
    exact Fintype.linearIndependent_iff.mp hres.2.2.1.1 c hc' j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range φsub) := by
    intro ⟨f, hf⟩ _
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hres.2.2.1.2 ▸ hf)
    have heq : (⟨∑ j, c j • lagrangeCardinal K ξ p j, hf⟩ : polyRestrictionSubmodule K n) =
        ∑ j, c j • φsub j := by ext x; simp [φsub]
    rw [heq]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  exact Module.Basis.mk hlin hspan

/-- Lagrange interpolation at unisolvent nodes is a projection onto
`polyRestrictionSubmodule K n`. -/
theorem samplingOperator_lagrangeCardinal_proj {d N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K] (ξ : Fin N → K)
    (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det)
    {f : C(K, ℝ)} (hf : f ∈ polyRestrictionSubmodule K n) :
    samplingOperator K ξ (lagrangeCardinal K ξ p) f = f := by
  have hres := lagrangeCardinals_eq_vandermonde_ratio K ξ p hp_span hξ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hres.2.2.1.2 ▸ hf)
  ext x; simp only [samplingOperator_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [hres.2.1 j]; simp

/-- Two-sided Lebesgue constant estimate for Lagrange interpolation on `unitCube d` using
product Chebyshev zero grids. -/
theorem lebesgueConstant_bounds_lagrange_cube {d N m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin N → unitCube d) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitCube d) (p k)) =
      polyRestrictionSubmodule (unitCube d) n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    lebesgueMeshNorm (unitCube d) (lagrangeCardinal (unitCube d) ξ p) (cubeChebyshevGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ (lagrangeCardinal (unitCube d) ξ p)‖ ∧
    ‖samplingOperator (unitCube d) ξ (lagrangeCardinal (unitCube d) ξ p)‖ ≤ chebyshevConstant m *
      lebesgueMeshNorm (unitCube d) (lagrangeCardinal (unitCube d) ξ p) (cubeChebyshevGrid d m n) :=
  lebesgueConstant_bounds_cube_of_span hd hm hn ξ
    (injective_of_isUnit_vandermondeMatrix (unitCube d) ξ p hξ) (lagrangeCardinal (unitCube d) ξ p)
    (lagrangeCardinals_eq_vandermonde_ratio (unitCube d) ξ p hp_span hξ).2.2.1.2

/-- Two-sided Lebesgue constant estimate for Lagrange interpolation on `unitCube d` using
product Chebyshev–Lobatto grids. -/
theorem lebesgueConstant_bounds_lagrange_cube_lobatto {d N m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (ξ : Fin N → unitCube d) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitCube d) (p k)) =
      polyRestrictionSubmodule (unitCube d) n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    lebesgueMeshNorm (unitCube d) (lagrangeCardinal (unitCube d) ξ p)
        (cubeChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitCube d) ξ (lagrangeCardinal (unitCube d) ξ p)‖ ∧
    ‖samplingOperator (unitCube d) ξ (lagrangeCardinal (unitCube d) ξ p)‖ ≤ chebyshevConstant m *
      lebesgueMeshNorm (unitCube d) (lagrangeCardinal (unitCube d) ξ p)
        (cubeChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_cube_lobatto_of_span hd hm hn ξ
    (injective_of_isUnit_vandermondeMatrix (unitCube d) ξ p hξ) (lagrangeCardinal (unitCube d) ξ p)
    (lagrangeCardinals_eq_vandermonde_ratio (unitCube d) ξ p hp_span hξ).2.2.1.2

/-! #### 4b. Discrete Weighted Least-Squares and Reproducing Kernels -/

/-- Discrete weighted scalar product `(f, g)_{ℓ^2_W(Ξ)} = ∑ j, w j * f (ξ j) * g (ξ j)` on
`C(K, ℝ)`. -/
def discreteWeightedInner {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (ξ : Fin M → K) (w : Fin M → ℝ) (f g : C(K, ℝ)) : ℝ :=
  ∑ j : Fin M, w j * f (ξ j) * g (ξ j)

/-- Definitional equation for `discreteWeightedInner`. -/
theorem discreteWeightedInner_def {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (ξ : Fin M → K) (w : Fin M → ℝ) (f g : C(K, ℝ)) :
    discreteWeightedInner ξ w f g = ∑ j : Fin M, w j * f (ξ j) * g (ξ j) := rfl

/-- Pointwise evaluation of `discreteWeightedInner`. -/
@[simp, grind =]
theorem discreteWeightedInner_apply {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (ξ : Fin M → K) (w : Fin M → ℝ) (f g : C(K, ℝ)) :
    discreteWeightedInner ξ w f g = ∑ j : Fin M, w j * f (ξ j) * g (ξ j) := rfl

/-- Reproducing kernel `K_n(x, y) = ∑ k, π k x * π k y` associated with a polynomial basis `π`. -/
def reproducingKernel {d N : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (π : Fin N → C(K, ℝ)) (x y : K) : ℝ := ∑ k : Fin N, π k x * π k y

/-- Definitional equation for `reproducingKernel`. -/
theorem reproducingKernel_def {d N : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (π : Fin N → C(K, ℝ)) (x y : K) : reproducingKernel π x y = ∑ k : Fin N, π k x * π k y := rfl

/-- Pointwise evaluation of `reproducingKernel`. -/
@[simp, grind =]
theorem reproducingKernel_apply {d N : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (π : Fin N → C(K, ℝ)) (x y : K) : reproducingKernel π x y = ∑ k : Fin N, π k x * π k y := rfl

/-- Weighted least-squares cardinal functions `φ_j(x) = w_j * K_n(x, ξ_j)` in `C(K, ℝ)`. -/
def weightedLeastSquaresWeights {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) (j : Fin M) : C(K, ℝ) where
  toFun x := w j * reproducingKernel π x (ξ j)
  continuous_toFun := by simp only [reproducingKernel_apply]; fun_prop

/-- Definitional equation for `weightedLeastSquaresWeights`. -/
theorem weightedLeastSquaresWeights_def {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) (j : Fin M) :
    weightedLeastSquaresWeights K ξ w π j =
      ⟨fun x ↦ w j * reproducingKernel π x (ξ j),
        (weightedLeastSquaresWeights K ξ w π j).continuous⟩ := rfl

/-- Pointwise evaluation of `weightedLeastSquaresWeights`. -/
@[simp, grind =]
theorem weightedLeastSquaresWeights_apply {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) (j : Fin M) (x : K) :
    weightedLeastSquaresWeights K ξ w π j x = w j * reproducingKernel π x (ξ j) := rfl

/-- Discrete weighted least-squares operator
`L_n f(x) = ∑ k, (∑ j, w j * f (ξ j) * π k (ξ j)) * π k x` on `C(K, ℝ)`. -/
noncomputable def weightedLeastSquaresCLM {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  ∑ k : Fin N, (∑ j : Fin M, (w j * π k (ξ j)) • ContinuousMap.evalCLM ℝ (ξ j)).smulRight (π k)

/-- Definitional action of `weightedLeastSquaresCLM`. -/
theorem weightedLeastSquaresCLM_def {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) (f : C(K, ℝ)) :
    weightedLeastSquaresCLM K ξ w π f = ∑ k : Fin N, discreteWeightedInner ξ w f (π k) • π k := by
  ext x
  simp only [weightedLeastSquaresCLM, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousMap.evalCLM_apply, smul_eq_mul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, discreteWeightedInner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise evaluation of `weightedLeastSquaresCLM`. -/
@[simp, grind =]
theorem weightedLeastSquaresCLM_apply {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (f : C(K, ℝ)) (x : K) :
    weightedLeastSquaresCLM K ξ w π f x =
      ∑ k : Fin N, (∑ j : Fin M, w j * f (ξ j) * π k (ξ j)) * π k x := by
  rw [weightedLeastSquaresCLM_def]; simp [discreteWeightedInner_apply]

private lemma discreteWeightedInner_sum_left {d M N : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0)
    (c : Fin N → ℝ) (k : Fin N) :
    discreteWeightedInner ξ w (∑ l : Fin N, c l • π l) (π k) = c k := by
  simp only [discreteWeightedInner_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ l : Fin N, ∑ j : Fin M, w j * (c l * π l (ξ j)) * π k (ξ j)
      = ∑ l : Fin N, c l * ∑ j : Fin M, w j * π l (ξ j) * π k (ξ j) :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ l : Fin N, c l * (if l = k then 1 else 0) :=
          Finset.sum_congr rfl fun l _ ↦ congrArg (c l * ·) (hπ_orth l k)
    _ = c k := by simp

/-- An `ℓ^2_W(Ξ)`-orthonormal family of `N` functions on `M` nodes requires `N ≤ M`. -/
theorem card_le_of_discreteWeightedOrthonormal {d M N : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    N ≤ M := by
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun c j ↦ ∑ k : Fin N, c k * π k (ξ j)
      map_add' := fun c₁ c₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext l
    have hsum : ∑ j : Fin M, w j * (T c j) * π l (ξ j) = 0 := by simp [hc]
    have hid : ∑ j : Fin M, w j * (T c j) * π l (ξ j) = c l := by
      simpa [T, discreteWeightedInner_apply] using discreteWeightedInner_sum_left ξ w π hπ_orth c l
    exact hid.symm.trans hsum
  simpa using LinearMap.finrank_le_finrank_of_injective hT_inj

private lemma weightedLeastSquaresCLM_eq_sampling {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) :
    weightedLeastSquaresCLM K ξ w π =
      samplingOperator K ξ (weightedLeastSquaresWeights K ξ w π) := by
  ext f x
  simp only [weightedLeastSquaresCLM_apply, samplingOperator_apply,
    weightedLeastSquaresWeights_apply, reproducingKernel_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_compressed_sampling_of_weightedLeastSquares {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(K, ℝ))
    (hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n) :
    ∃ (M' : ℕ) (ξ' : Fin M' → K) (φ' : Fin M' → C(K, ℝ)),
      Function.Injective ξ' ∧ (∀ r, φ' r ∈ polyRestrictionSubmodule K n) ∧
      samplingOperator K ξ' φ' = weightedLeastSquaresCLM K ξ w π ∧
      lebesgueFunction K φ' = lebesgueFunction K (weightedLeastSquaresWeights K ξ w π) := by
  classical
  let S : Finset K := Finset.univ.image ξ
  let e : Fin S.card ≃ S := S.equivFin.symm
  let W : S → ℝ := fun y ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ ξ j = y.1), w j
  let ξ' : Fin S.card → K := fun r ↦ (e r).1
  let φ' : Fin S.card → C(K, ℝ) := fun r ↦
    ⟨fun x ↦ W (e r) * reproducingKernel π x (e r).1, by
      simp only [reproducingKernel_apply]; fun_prop⟩
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin M)), ξ j ∈ S :=
    fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨S.card, ξ', φ', Subtype.val_injective.comp e.injective, fun r ↦ ?_, ?_, ?_⟩
  · have heq : φ' r = ∑ k : Fin N, (W (e r) * π k (e r).1) • π k := by
      ext x
      simp only [φ', reproducingKernel_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hπ_mem k)
  · rw [weightedLeastSquaresCLM_eq_sampling]; ext f x
    simp only [samplingOperator_apply, φ', ξ', weightedLeastSquaresWeights_apply]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach S]
    refine (Equiv.sum_comp e fun y : S ↦
      f y.1 * (W y * reproducingKernel π x y.1)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    simp only [W, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [(Finset.mem_filter.mp hj).2]
  · ext x
    simp only [lebesgueFunction_apply, φ', weightedLeastSquaresWeights_apply]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach S]
    refine (Equiv.sum_comp e fun y : S ↦
      |W y * reproducingKernel π x y.1|).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    obtain ⟨j₀, hj₀⟩ := Finset.mem_image.mp y.2
    have hW_pos : 0 < W y := Finset.sum_pos' (fun j _ ↦ (hw j).le)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.2⟩, hw j₀⟩
    rw [abs_mul, abs_of_pos hW_pos]; simp only [W, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2, abs_mul, abs_of_pos (hw j)]

private lemma weightedLeastSquaresWeights_eq_sum {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (j : Fin M) :
    weightedLeastSquaresWeights K ξ w π j = ∑ k : Fin N, (w j * π k (ξ j)) • π k := by
  ext x
  simp only [weightedLeastSquaresWeights_apply, reproducingKernel_apply, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete weighted least-squares representation via the reproducing kernel `K_n(x, y)`:
`L_n = samplingOperator K ξ (fun j x ↦ w j * K_n x (ξ j))`, `L_n` is a projection onto
`polyRestrictionSubmodule K n`, `π` is linearly independent, `N ≤ M`, and
`‖L_n‖ = lebesgueConstant K (fun j x ↦ w j * K_n x (ξ j))`. -/
theorem weightedLeastSquares_eq_reproducingKernel {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    weightedLeastSquaresCLM K ξ w π =
        samplingOperator K ξ (weightedLeastSquaresWeights K ξ w π) ∧
      (∀ f : C(K, ℝ), weightedLeastSquaresCLM K ξ w π f ∈ polyRestrictionSubmodule K n) ∧
      (∀ f ∈ polyRestrictionSubmodule K n, weightedLeastSquaresCLM K ξ w π f = f) ∧
      (∀ j, weightedLeastSquaresWeights K ξ w π j ∈ polyRestrictionSubmodule K n) ∧
      LinearIndependent ℝ π ∧ N ≤ M ∧
      ‖weightedLeastSquaresCLM K ξ w π‖ =
        lebesgueConstant K (weightedLeastSquaresWeights K ξ w π) := by
  have hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n :=
    fun k ↦ hπ_span ▸ Submodule.subset_span (Set.mem_range_self k)
  have hrange : ∀ f : C(K, ℝ),
      weightedLeastSquaresCLM K ξ w π f ∈ polyRestrictionSubmodule K n := fun f ↦ by
    rw [weightedLeastSquaresCLM_def, ← hπ_span]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  have hproj : ∀ f ∈ polyRestrictionSubmodule K n, weightedLeastSquaresCLM K ξ w π f = f := by
    intro f hf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hπ_span ▸ hf)
    rw [weightedLeastSquaresCLM_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteWeightedInner_sum_left ξ w π hπ_orth c k]
  have hw_mem : ∀ j, weightedLeastSquaresWeights K ξ w π j ∈ polyRestrictionSubmodule K n := by
    intro j; rw [weightedLeastSquaresWeights_eq_sum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hπ_mem k)
  have hlin : LinearIndependent ℝ π := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : discreteWeightedInner ξ w (∑ l : Fin N, c l • π l) (π k) = 0 := by
      simp [hc, discreteWeightedInner_apply]
    exact (discreteWeightedInner_sum_left ξ w π hπ_orth c k).symm.trans h0
  obtain ⟨M', ξ', φ', hξ', _, hsam', hleb'⟩ :=
    exists_compressed_sampling_of_weightedLeastSquares K ξ w hw π hπ_mem
  have hnorm : ‖weightedLeastSquaresCLM K ξ w π‖ =
      lebesgueConstant K (weightedLeastSquaresWeights K ξ w π) := by
    rw [← hsam', norm_samplingOperator_eq_lebesgueConstant K ξ' φ' hξ',
      lebesgueConstant_def, hleb', lebesgueConstant_def]
  exact ⟨weightedLeastSquaresCLM_eq_sampling K ξ w π, hrange, hproj, hw_mem, hlin,
    card_le_of_discreteWeightedOrthonormal ξ w π hπ_orth, hnorm⟩

/-- The weighted least-squares cardinal functions `φ_j(x) = w_j K_n(x, ξ_j)` span
`polyRestrictionSubmodule K n` whenever `π` spans `polyRestrictionSubmodule K n` and is
`discreteWeightedInner ξ w`-orthonormal. -/
theorem span_weightedLeastSquaresWeights {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    Submodule.span ℝ (Set.range (weightedLeastSquaresWeights K ξ w π)) =
      polyRestrictionSubmodule K n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨j, rfl⟩; rw [weightedLeastSquaresWeights_eq_sum, ← hπ_span]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hπ_span ▸ hf)
    let g : C(K, ℝ) := ∑ l : Fin N, c l • π l
    have hg_eq : g = ∑ j : Fin M, g (ξ j) • weightedLeastSquaresWeights K ξ w π j := by
      calc g = ∑ k : Fin N, discreteWeightedInner ξ w g (π k) • π k :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [discreteWeightedInner_sum_left ξ w π hπ_orth c k]
        _ = ∑ j : Fin M, g (ξ j) • weightedLeastSquaresWeights K ξ w π j := by
              ext x; simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, discreteWeightedInner_apply,
                weightedLeastSquaresWeights_apply, reproducingKernel_apply,
                Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change g ∈ _; rw [hg_eq]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- When `N < M`, the `M` weighted least-squares cardinal functions `φ_j(x) = w_j K_n(x, ξ_j)`
are linearly dependent. -/
theorem not_linearIndependent_weightedLeastSquaresWeights_of_lt {d M N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (hNM : N < M) : ¬ LinearIndependent ℝ (weightedLeastSquaresWeights K ξ w π) := by
  intro hli
  let A : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun c k ↦ ∑ j : Fin M, c j * (w j * π k (ξ j))
      map_add' := fun _ _ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext k; simp [Finset.mul_sum, mul_assoc] }
  have hA_inj : Function.Injective A := (injective_iff_map_eq_zero A).mpr fun c hc ↦ by
    have hsum : ∑ j : Fin M, c j • weightedLeastSquaresWeights K ξ w π j = 0 := by
      ext x
      have hx : ∑ j : Fin M, c j * (w j * ∑ k : Fin N, π k x * π k (ξ j)) =
          ∑ k : Fin N, A c k * π k x := by
        simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simpa [weightedLeastSquaresWeights_apply, reproducingKernel_apply, hc] using hx
    ext j; exact Fintype.linearIndependent_iff.mp hli c hsum j
  have hle : M ≤ N := by simpa using LinearMap.finrank_le_finrank_of_injective hA_inj
  omega

/-- In the square unisolvent case `M = N`, discrete weighted least-squares coincides with
Lagrange interpolation at `ξ`. -/
theorem weightedLeastSquaresCLM_eq_lagrange_of_isUnit_vandermonde {d N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K] (ξ : Fin N → K) (w : Fin N → ℝ)
    (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    weightedLeastSquaresCLM K ξ w π = samplingOperator K ξ (lagrangeCardinal K ξ p) := by
  ext f x
  let g : C(K, ℝ) := samplingOperator K ξ (lagrangeCardinal K ξ p) f
  have hg_mem : g ∈ polyRestrictionSubmodule K n := by
    dsimp only [g]; rw [samplingOperator_def]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ ((lagrangeCardinals_eq_vandermonde_ratio K ξ p hp_span hξ).1 j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hπ_span ▸ hg_mem)
  have hg_proj : weightedLeastSquaresCLM K ξ w π g = g := by
    rw [← hc, weightedLeastSquaresCLM_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteWeightedInner_sum_left ξ w π hπ_orth c k]
  have hg_nodes : ∀ j : Fin N, g (ξ j) = f (ξ j) := fun j ↦ by
    simp [g, samplingOperator_apply, lagrangeCardinal_apply_node K ξ p hξ j]
  have hfg : weightedLeastSquaresCLM K ξ w π f = weightedLeastSquaresCLM K ξ w π g := by
    rw [weightedLeastSquaresCLM_def, weightedLeastSquaresCLM_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [discreteWeightedInner_apply, hg_nodes]
  exact DFunLike.congr_fun (hfg.trans hg_proj) x

private lemma weightedLeastSquares_bounds_of_isPolyNormingSet {d M N m n : ℕ} (hm : 2 ≤ m)
    (ξ : Fin M → unitCube d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(unitCube d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0)
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : IsPolyNormingSet d n (unitCube d) X (chebyshevConstant m)) :
    (∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
        weightedLeastSquaresCLM (unitCube d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π) X ≤
        ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ≤ chebyshevConstant m *
        lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π) X := by
  have hproj :=
    (weightedLeastSquares_eq_reproducingKernel (unitCube d) ξ w hw π hπ_span hπ_orth).2.2.1
  obtain ⟨M', ξ', φ', hξ', hφ', hsam', hleb'⟩ :=
    exists_compressed_sampling_of_weightedLeastSquares (unitCube d) ξ w hw π
      fun k ↦ hπ_span ▸ Submodule.subset_span (Set.mem_range_self k)
  have hmesh : lebesgueMeshNorm (unitCube d) φ' X =
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π) X := by
    simp [lebesgueMeshNorm_def, hleb']
  refine ⟨hproj, ?_⟩; rw [← hsam', ← hmesh]
  exact lebesgueConstant_bounds_of_isPolyNormingSet (unitCube d) ξ' φ' X
    (chebyshevConstant m) hξ' hφ' hX (chebyshevConstant_pos hm).le

/-- Discrete weighted least-squares on `unitCube d` is a projection onto
`polyRestrictionSubmodule (unitCube d) n` and satisfies the two-sided Lebesgue constant bounds on
product Chebyshev zero grids. -/
theorem weightedLeastSquares_bounds_cube {d M N m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitCube d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(unitCube d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
        weightedLeastSquaresCLM (unitCube d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevGrid d m n) ≤ ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ≤ chebyshevConstant m *
        lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevGrid d m n) :=
  weightedLeastSquares_bounds_of_isPolyNormingSet hm ξ w hw π hπ_span hπ_orth
    (cubeChebyshevGrid d m n) ((admissiblePolyMesh_cubeChebyshevGrid hd hm).isPolyNormingSet hn)

/-- Discrete weighted least-squares on `unitCube d` is a projection onto
`polyRestrictionSubmodule (unitCube d) n` and satisfies the two-sided Lebesgue constant bounds on
product Chebyshev–Lobatto grids. -/
theorem weightedLeastSquares_bounds_cube_lobatto {d M N m n : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n) (ξ : Fin M → unitCube d) (w : Fin M → ℝ)
    (hw : ∀ j, 0 < w j) (π : Fin N → C(unitCube d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
        weightedLeastSquaresCLM (unitCube d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevLobattoGrid d m n) ≤ ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitCube d) ξ w π‖ ≤ chebyshevConstant m *
        lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevLobattoGrid d m n) :=
  weightedLeastSquares_bounds_of_isPolyNormingSet hm ξ w hw π hπ_span hπ_orth
    (cubeChebyshevLobattoGrid d m n)
    ((admissiblePolyMesh_cubeChebyshevLobattoGrid hd hm).isPolyNormingSet hn)

/-! #### 4c. Sloan's Hyperinterpolation via Positive Exact Quadrature -/

/-- Continuous `L^2(μ)` inner product pairing `f ↦ ∫ x, f x * g x ∂μ` on `C(K, ℝ)`. -/
noncomputable def l2InnerFunctional {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (g : C(K, ℝ)) : C(K, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : K, f x * g x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have h1 : MeasureTheory.Integrable (fun x : K ↦ f₁ x * g x) μ :=
          (f₁.continuous.mul g.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : MeasureTheory.Integrable (fun x : K ↦ f₂ x * g x) μ :=
          (f₂.continuous.mul g.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [add_mul] using MeasureTheory.integral_add h1 h2
      map_smul' := fun r f ↦ by
        simpa [smul_eq_mul, mul_assoc] using
          MeasureTheory.integral_const_mul r (fun x : K ↦ f x * g x) (μ := μ) }
    (μ.real Set.univ * ‖g‖) fun f ↦ by
      have hbound : ∀ x : K, ‖f x * g x‖ ≤ ‖f‖ * ‖g‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f x)
          (ContinuousMap.norm_coe_le_norm g x) (abs_nonneg _) (norm_nonneg f)
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f‖ * ‖g‖)
          (Filter.Eventually.of_forall hbound)

/-- Continuous `L^2(μ)` orthogonal Fourier projection
`f ↦ ∑ k, (∫ x, f x * π k x ∂μ) • π k` on `C(K, ℝ)` for a finite measure `μ` on compact `K`. -/
noncomputable def fourierProjectionCLM {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (π : Fin N → C(K, ℝ)) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  ∑ k : Fin N, (l2InnerFunctional K μ (π k)).smulRight (π k)

/-- Definitional action of `fourierProjectionCLM`. -/
theorem fourierProjectionCLM_def {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (π : Fin N → C(K, ℝ)) (f : C(K, ℝ)) :
    fourierProjectionCLM K μ π f = ∑ k : Fin N, (∫ x : K, f x * π k x ∂μ) • π k := by
  ext x; simp [fourierProjectionCLM, l2InnerFunctional]

/-- Pointwise evaluation of `fourierProjectionCLM`. -/
@[simp, grind =]
theorem fourierProjectionCLM_apply {d N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (π : Fin N → C(K, ℝ)) (f : C(K, ℝ)) (x : K) :
    fourierProjectionCLM K μ π f x = ∑ k : Fin N, (∫ y : K, f y * π k y ∂μ) * π k x := by
  rw [fourierProjectionCLM_def]; simp

/-- Sloan's hyperinterpolation operator obtained by replacing the continuous `L^2(μ)` inner
products in the Fourier expansion by a positive quadrature rule `(ξ, w)`. -/
noncomputable def hyperinterpolationCLM {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  ∑ k : Fin N, (∑ j : Fin M, (w j * π k (ξ j)) • ContinuousMap.evalCLM ℝ (ξ j)).smulRight (π k)

/-- Definitional action of `hyperinterpolationCLM`. -/
theorem hyperinterpolationCLM_def {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ)) (f : C(K, ℝ)) :
    hyperinterpolationCLM K ξ w π f = ∑ k : Fin N, discreteWeightedInner ξ w f (π k) • π k := by
  ext x
  simp only [hyperinterpolationCLM, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousMap.evalCLM_apply, smul_eq_mul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, discreteWeightedInner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise evaluation of `hyperinterpolationCLM`. -/
@[simp, grind =]
theorem hyperinterpolationCLM_apply {d M N : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace K] (ξ : Fin M → K) (w : Fin M → ℝ) (π : Fin N → C(K, ℝ))
    (f : C(K, ℝ)) (x : K) :
    hyperinterpolationCLM K ξ w π f x =
      ∑ k : Fin N, (∑ j : Fin M, w j * f (ξ j) * π k (ξ j)) * π k x := by
  rw [hyperinterpolationCLM_def]; simp [discreteWeightedInner_apply]

/-- Quadrature exactness on `polyRestrictionSubmodule K (2 * n)` identifies the continuous
`L^2(μ)` scalar product and the discrete `ℓ^2_W(Ξ)` scalar product on
`polyRestrictionSubmodule K n`. -/
theorem l2Inner_eq_discreteWeightedInner_of_quadrature {d M n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (μ : MeasureTheory.Measure K)
    (ξ : Fin M → K) (w : Fin M → ℝ)
    (hquad : ∀ q ∈ polyRestrictionSubmodule K (2 * n), ∫ x : K, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    {f g : C(K, ℝ)}
    (hf : f ∈ polyRestrictionSubmodule K n) (hg : g ∈ polyRestrictionSubmodule K n) :
    (∫ x : K, f x * g x ∂μ) = discreteWeightedInner ξ w f g := by
  have hfg : f * g ∈ polyRestrictionSubmodule K (2 * n) := by
    rw [two_mul]; exact mul_mem_polyRestrictionSubmodule hf hg
  simpa [discreteWeightedInner_apply, mul_assoc] using hquad (f * g) hfg

/-- Under a positive quadrature rule `(ξ, w)` exact on `polyRestrictionSubmodule K (2 * n)` for
a finite measure `μ` on `K`:
1. `π` is `L^2(μ)`-orthonormal iff `π` is `ℓ^2_W(Ξ)`-orthonormal,
2. Sloan's hyperinterpolation operator coincides with `weightedLeastSquaresCLM K ξ w π`,
3. When `π` is `L^2(μ)`-orthonormal, hyperinterpolation is a projection onto
   `polyRestrictionSubmodule K n`, agrees with `fourierProjectionCLM K μ π` on
   `polyRestrictionSubmodule K n`, and has operator norm equal to
   `lebesgueConstant K (weightedLeastSquaresWeights K ξ w π)`. -/
theorem hyperinterpolation_eq_weightedLeastSquares {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule K (2 * n), ∫ x : K, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n) :
    ((∀ k l : Fin N, ∫ x : K, π k x * π l x ∂μ = if k = l then 1 else 0) ↔
        (∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0)) ∧
      hyperinterpolationCLM K ξ w π = weightedLeastSquaresCLM K ξ w π ∧
      ((∀ k l : Fin N, ∫ x : K, π k x * π l x ∂μ = if k = l then 1 else 0) →
        (∀ f : C(K, ℝ), hyperinterpolationCLM K ξ w π f ∈ polyRestrictionSubmodule K n) ∧
        (∀ f ∈ polyRestrictionSubmodule K n,
          hyperinterpolationCLM K ξ w π f = fourierProjectionCLM K μ π f ∧
          hyperinterpolationCLM K ξ w π f = f) ∧
        ‖hyperinterpolationCLM K ξ w π‖ =
          lebesgueConstant K (weightedLeastSquaresWeights K ξ w π)) := by
  have hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n :=
    fun k ↦ hπ_span ▸ Submodule.subset_span (Set.mem_range_self k)
  have hiff : (∀ k l : Fin N, ∫ x : K, π k x * π l x ∂μ = if k = l then 1 else 0) ↔
      (∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :=
    forall₂_congr fun k l ↦ by
      rw [l2Inner_eq_discreteWeightedInner_of_quadrature K μ ξ w hquad (hπ_mem k) (hπ_mem l)]
  have hop_eq : hyperinterpolationCLM K ξ w π = weightedLeastSquaresCLM K ξ w π := by ext f x; simp
  refine ⟨hiff, hop_eq, fun hL2 ↦ ?_⟩
  have hWLS := weightedLeastSquares_eq_reproducingKernel K ξ w hw π hπ_span (hiff.mp hL2)
  rw [hop_eq]
  refine ⟨hWLS.2.1, fun f hf ↦ ⟨?_, hWLS.2.2.1 f hf⟩, hWLS.2.2.2.2.2.2⟩
  rw [weightedLeastSquaresCLM_def, fourierProjectionCLM_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [l2Inner_eq_discreteWeightedInner_of_quadrature K μ ξ w hquad hf (hπ_mem k)]

/-- Sloan's hyperinterpolation on `unitCube d` is a projection onto
`polyRestrictionSubmodule (unitCube d) n` and satisfies the two-sided Lebesgue constant bounds on
product Chebyshev zero grids. -/
theorem hyperinterpolation_bounds_cube {d M N m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure (unitCube d)) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → unitCube d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule (unitCube d) (2 * n),
      ∫ x : unitCube d, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(unitCube d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube d) n)
    (hL2 : ∀ k l : Fin N, ∫ x : unitCube d, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
        hyperinterpolationCLM (unitCube d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevGrid d m n) ≤ ‖hyperinterpolationCLM (unitCube d) ξ w π‖ ∧
      ‖hyperinterpolationCLM (unitCube d) ξ w π‖ ≤ chebyshevConstant m *
        lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevGrid d m n) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares (unitCube d) μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]; exact weightedLeastSquares_bounds_cube hd hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)

/-- Sloan's hyperinterpolation on `unitCube d` is a projection onto
`polyRestrictionSubmodule (unitCube d) n` and satisfies the two-sided Lebesgue constant bounds on
product Chebyshev–Lobatto grids. -/
theorem hyperinterpolation_bounds_cube_lobatto {d M N m n : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure (unitCube d)) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → unitCube d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule (unitCube d) (2 * n),
      ∫ x : unitCube d, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(unitCube d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube d) n)
    (hL2 : ∀ k l : Fin N, ∫ x : unitCube d, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitCube d) n,
        hyperinterpolationCLM (unitCube d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevLobattoGrid d m n) ≤ ‖hyperinterpolationCLM (unitCube d) ξ w π‖ ∧
      ‖hyperinterpolationCLM (unitCube d) ξ w π‖ ≤ chebyshevConstant m *
        lebesgueMeshNorm (unitCube d) (weightedLeastSquaresWeights (unitCube d) ξ w π)
          (cubeChebyshevLobattoGrid d m n) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares (unitCube d) μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]
  exact weightedLeastSquares_bounds_cube_lobatto hd hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)

end Projectors

/-! ### 5. Non-Vacuity Witnesses on the Unit Cube -/

section Witnesses

private lemma eval_mvPoly_deg_le_one {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (fun r ↦ x r) p =
      p.coeff 0 + ∑ i : Fin d, p.coeff (Finsupp.single i 1) * x i := by
  classical
  have hsub : p.support ⊆ insert 0 (Finset.univ.image fun i : Fin d ↦ Finsupp.single i 1) := by
    intro s hs
    have hdeg : ∑ i : Fin d, s i ≤ 1 := by
      have hle := (le_totalDegree hs).trans hp
      rwa [Finsupp.sum_fintype s _ (fun _ ↦ rfl)] at hle
    by_cases hs0 : s = 0
    · simp [hs0]
    · obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, 0 < s i := by
        by_contra! h; exact hs0 (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i))
      have hi1 : s i = 1 := le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hdeg) hi_pos
      have hj0 : ∀ j ≠ i, s j = 0 := fun j hji ↦ by
        have hsum2 : s i + s j ≤ ∑ k : Fin d, s k :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            (Finset.mem_univ j) hji.symm
        omega
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finsupp.ext fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simp [hi1]
        · simp [hji, hj0 j hji]
  rw [p.as_sum, map_sum, Finset.sum_subset hsub
    (fun s _ hns ↦ by simp [notMem_support_iff.mp hns]), Finset.sum_insert (by simp),
    Finset.sum_image (fun i _ j _ h ↦ (Finsupp.single_left_inj Nat.one_ne_zero).mp h)]
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.single_apply]

/-- Non-degenerate 2D Lagrange interpolation witness on `unitCube 2` at degree `n = 1` with
3 non-collinear nodes and invertible Vandermonde matrix. -/
theorem exists_lagrange_cube_witness :
    ∃ (ξ : Fin 3 → unitCube 2) (p : Fin 3 → MvPolynomial (Fin 2) ℝ),
      Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitCube 2) (p k)) =
        polyRestrictionSubmodule (unitCube 2) 1 ∧
      IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det ∧
      lebesgueMeshNorm (unitCube 2) (lagrangeCardinal (unitCube 2) ξ p) (cubeChebyshevGrid 2 2 1) ≤
        ‖samplingOperator (unitCube 2) ξ (lagrangeCardinal (unitCube 2) ξ p)‖ ∧
      ‖samplingOperator (unitCube 2) ξ (lagrangeCardinal (unitCube 2) ξ p)‖ ≤ chebyshevConstant 2 *
        lebesgueMeshNorm (unitCube 2) (lagrangeCardinal (unitCube 2) ξ p)
          (cubeChebyshevGrid 2 2 1) := by
  let K := unitCube 2
  let ξ : Fin 3 → K :=
    ![⟨vec2 (-1) (-1), fun i ↦ by fin_cases i <;> simp⟩,
      ⟨vec2 1 (-1), fun i ↦ by fin_cases i <;> simp⟩,
      ⟨vec2 (-1) 1, fun i ↦ by fin_cases i <;> simp⟩]
  let p : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, X 0, X 1]
  have hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
    · rintro _ ⟨k, rfl⟩; fin_cases k
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨1, by simp, rfl⟩
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨X 0, by simp, rfl⟩
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨X 1, by simp, rfl⟩
    · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
      have hq_eq : evalOnSet K q = q.coeff 0 • evalOnSet K (p 0) +
          q.coeff (Finsupp.single 0 1) • evalOnSet K (p 1) +
          q.coeff (Finsupp.single 1 1) • evalOnSet K (p 2) := by
        ext x; simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_one, ContinuousMap.one_apply, eval_X]
        rw [eval_mvPoly_deg_le_one hq_deg x.1, Fin.sum_univ_two]; ring
      rw [hq_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hdet : (vandermondeMatrix (fun i ↦ (ξ i).1) p).det = 4 := by
    rw [Matrix.det_fin_three]; simp [vandermondeMatrix_apply, ξ, p]; norm_num
  have hunit : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hbounds := lebesgueConstant_bounds_lagrange_cube (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 1) ξ p hp_span hunit
  exact ⟨ξ, p, hp_span, hunit, hbounds.1, hbounds.2⟩

/-- Non-degenerate 1D discrete weighted least-squares witness on `unitCube 1` with `M = 3 > N = 2`
nodes `{-1, 0, 1}` and Simpson weights `(1/6, 2/3, 1/6)` at degree `n = 1`. -/
theorem exists_weightedLeastSquares_cube_witness :
    ∃ (ξ : Fin 3 → unitCube 1) (w : Fin 3 → ℝ) (π : Fin 2 → C(unitCube 1, ℝ)),
      (∀ j, 0 < w j) ∧
      Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitCube 1) 1 ∧
      (∀ k l : Fin 2, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) ∧
      lebesgueMeshNorm (unitCube 1) (weightedLeastSquaresWeights (unitCube 1) ξ w π)
          (cubeChebyshevGrid 1 2 1) ≤ ‖weightedLeastSquaresCLM (unitCube 1) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitCube 1) ξ w π‖ ≤ chebyshevConstant 2 *
        lebesgueMeshNorm (unitCube 1) (weightedLeastSquaresWeights (unitCube 1) ξ w π)
          (cubeChebyshevGrid 1 2 1) := by
  let K := unitCube 1
  let pt : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → K :=
    fun t ht ↦ ⟨WithLp.toLp 2 ![t], fun i ↦ by fin_cases i; exact ht⟩
  let ξ : Fin 3 → K := ![pt (-1) ⟨by norm_num, by norm_num⟩, pt 0 ⟨by norm_num, by norm_num⟩,
    pt 1 ⟨by norm_num, by norm_num⟩]
  let w : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
  let π : Fin 2 → C(K, ℝ) := ![evalOnSet K 1, evalOnSet K (C (Real.sqrt 3) * X 0)]
  have hπ0 : ∀ x : K, π 0 x = 1 := fun x ↦ by simp [π]
  have hπ1 : ∀ x : K, π 1 x = Real.sqrt 3 * x.1 0 := fun x ↦ by simp [π]
  have hw_pos : ∀ j : Fin 3, 0 < w j := fun j ↦ by fin_cases j <;> simp [w]
  have hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
    · rintro _ ⟨k, rfl⟩; fin_cases k
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨1, by simp, rfl⟩
      · exact mem_polyRestrictionSubmodule_iff.mpr
          ⟨C (Real.sqrt 3) * X 0, (totalDegree_mul _ _).trans (by simp), rfl⟩
    · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hq_eq : evalOnSet K q =
          q.coeff 0 • π 0 + (q.coeff (Finsupp.single 0 1) / Real.sqrt 3) • π 1 := by
        ext x; simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ0, hπ1]
        rw [eval_mvPoly_deg_le_one hq_deg x.1, Fin.sum_univ_one]; field_simp [hsq3]
      rw [hq_eq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  have hπ_orth : ∀ k l : Fin 2, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0 := by
    intro k l; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      discreteWeightedInner_apply, Fin.sum_univ_three, hπ0, hπ1, ξ, w, pt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte] <;> ring_nf; simp [hsq]
  have hbounds := weightedLeastSquares_bounds_cube (by omega : 1 ≤ 1) (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 1) ξ w hw_pos π hπ_span hπ_orth
  exact ⟨ξ, w, π, hw_pos, hπ_span, hπ_orth, hbounds.2.1, hbounds.2.2⟩

end Witnesses

end Papers.arxiv_2311_18656

end
