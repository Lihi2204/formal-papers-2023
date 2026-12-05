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
public import Papers.arxiv_2311_18656.Cube

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Evaluating Lebesgue Constants by Chebyshev Polynomial Meshes on the Simplex

Formalization of Section 2.2 of Bialas-Ciez, Kenne, Sommariva, and Vianello,
"Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex and ball"
(`arXiv:2311.18656v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the Duffy-like transformation (`duffyMap`) onto `unitSimplex`, simplex Chebyshev zero and
Chebyshev–Lobatto grids (`simplexChebyshevGrid`, `simplexChebyshevLobattoGrid`), mesh
admissibility (`admissiblePolyMesh_simplexChebyshevGrid`,
`admissiblePolyMesh_simplexChebyshevLobattoGrid`), two-sided Lebesgue constant bounds
(`lebesgueConstant_eq_norm_simplex`, `lebesgueConstant_bounds_simplex*`), convergence and
`(chebyshevConstant m) ^ d` error asymptotics (`tendsto_lebesgueMeshNorm_simplex*`,
`relError_lebesgue_simplex*`, `absError_lebesgue_simplex*`, `midpointApprox_simplex*`,
`midpointRelError_lebesgue_simplex*`, `chebyshevConstant_pow_sub_one_le`,
`tendsto_chebyshevConstant_pow_sub_one_mul_sq`), affine simplex transfer and finite unions of
simplices (`affine_image_simplex_mesh`, `isAdmissiblePolyMesh_biUnion_simplices`,
`lebesgueConstant_bounds_biUnion_simplices`), and concrete non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2311_18656.duffyMap`, `Papers.arxiv_2311_18656.duffyMap_continuous`,
  `Papers.arxiv_2311_18656.duffyMap_mem_unitSimplex`,
  `Papers.arxiv_2311_18656.duffyMap_surjOn`,
  `Papers.arxiv_2311_18656.duffyMap_image_unitCube`.
* `Papers.arxiv_2311_18656.simplexChebyshevGrid`,
  `Papers.arxiv_2311_18656.simplexChebyshevLobattoGrid`,
  `Papers.arxiv_2311_18656.card_simplexChebyshevGrid`,
  `Papers.arxiv_2311_18656.admissiblePolyMesh_simplexChebyshevGrid`,
  `Papers.arxiv_2311_18656.admissiblePolyMesh_simplexChebyshevLobattoGrid`.
* `Papers.arxiv_2311_18656.lebesgueConstant_eq_norm_simplex`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_simplex`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_simplex_lobatto`,
  `Papers.arxiv_2311_18656.weightedLeastSquares_bounds_simplex`,
  `Papers.arxiv_2311_18656.hyperinterpolation_bounds_simplex`.
* `Papers.arxiv_2311_18656.tendsto_lebesgueMeshNorm_simplex`,
  `Papers.arxiv_2311_18656.relError_lebesgue_simplex`,
  `Papers.arxiv_2311_18656.relError_lebesgue_simplex_le_sum`,
  `Papers.arxiv_2311_18656.absError_lebesgue_simplex`,
  `Papers.arxiv_2311_18656.midpointApprox_simplex`,
  `Papers.arxiv_2311_18656.midpointRelError_lebesgue_simplex`,
  `Papers.arxiv_2311_18656.chebyshevConstant_pow_sub_one_le`,
  `Papers.arxiv_2311_18656.tendsto_chebyshevConstant_pow_sub_one_mul_sq`.
* `Papers.arxiv_2311_18656.affine_image_simplex_mesh`,
  `Papers.arxiv_2311_18656.isAdmissiblePolyMesh_biUnion_simplices`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_biUnion_simplices`.

## Source correspondence

* `main.tex` (Section 2.2): Duffy-like map (`duffyMap`),
  Lemma 2 (`admissiblePolyMesh_simplexChebyshevGrid`,
  `admissiblePolyMesh_simplexChebyshevLobattoGrid`), Proposition 2
  (`lebesgueConstant_eq_norm_simplex`, `lebesgueConstant_bounds_simplex*`,
  `weightedLeastSquares_bounds_simplex*`, `hyperinterpolation_bounds_simplex*`), Remark 3
  (`tendsto_lebesgueMeshNorm_simplex*`, `relError_lebesgue_simplex*`,
  `absError_lebesgue_simplex*`, `midpointApprox_simplex*`, `midpointRelError_lebesgue_simplex*`,
  `chebyshevConstant_pow_sub_one_le`, `tendsto_chebyshevConstant_pow_sub_one_mul_sq`), and
  Remark 4 (`affine_image_simplex_mesh`, `isAdmissiblePolyMesh_biUnion_simplices`,
  `lebesgueConstant_bounds_biUnion_simplices`).

## Formalization Notes

None.
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped BigOperators Finset Matrix Polynomial

namespace Papers.arxiv_2311_18656

/-! ### 1. The Duffy-Like Map and Simplex Chebyshev Grids -/

section DuffyAndGrids

/-- The $d$-dimensional Duffy-like transformation `[-1, 1]^d → unitSimplex d`, mapping `t` to
`i ↦ ∏ j ≤ i, (t j / 2 + 1 / 2)`. -/
@[expose] noncomputable def duffyMap (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2)

/-- Definitional equation for `duffyMap`. -/
theorem duffyMap_def (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    duffyMap d t = WithLp.toLp 2 fun i ↦ ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) := rfl

/-- Coordinatewise evaluation of `duffyMap`. -/
@[simp, grind =]
theorem duffyMap_apply (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    duffyMap d t i = ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) := rfl

/-- Continuity of `duffyMap d` on `EuclideanSpace ℝ (Fin d)`. -/
theorem duffyMap_continuous (d : ℕ) : Continuous (duffyMap d) := by
  have heq : duffyMap d = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun t : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦
        ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) := by
    ext t i; simp [duffyMap_apply]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  induction Finset.Iic i using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simpa [Finset.prod_insert hj] using
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).div_const 2).fun_add
        continuous_const).fun_mul ih

/-- `duffyMap d` maps `unitCube d` into `unitSimplex d`. -/
theorem duffyMap_mem_unitSimplex {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ unitCube d) :
    duffyMap d t ∈ unitSimplex d := by
  rw [mem_unitCube_iff] at ht
  have hfac : ∀ j : Fin d, t j / 2 + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  refine mem_unitSimplex_iff.mpr ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · simp only [duffyMap_apply]
    exact ⟨Finset.prod_nonneg fun j _ ↦ (hfac j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hfac j).1) fun j _ ↦ (hfac j).2⟩
  · simp only [duffyMap_apply]
    have hsplit := Finset.prod_sdiff (f := fun j : Fin d ↦ t j / 2 + 1 / 2)
      (Finset.Iic_subset_Iic.mpr hik)
    have hdiff_nn : 0 ≤ ∏ j ∈ Finset.Iic k \ Finset.Iic i, (t j / 2 + 1 / 2) :=
      Finset.prod_nonneg fun j _ ↦ (hfac j).1
    have hdiff_le : ∏ j ∈ Finset.Iic k \ Finset.Iic i, (t j / 2 + 1 / 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (hfac j).1) fun j _ ↦ (hfac j).2
    have hi_nn : 0 ≤ ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) :=
      Finset.prod_nonneg fun j _ ↦ (hfac j).1
    calc ∏ j ∈ Finset.Iic k, (t j / 2 + 1 / 2)
        = (∏ j ∈ Finset.Iic k \ Finset.Iic i, (t j / 2 + 1 / 2)) *
            ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) := hsplit.symm
      _ ≤ 1 * ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_right hdiff_le hi_nn
      _ = ∏ j ∈ Finset.Iic i, (t j / 2 + 1 / 2) := one_mul _

private lemma finset_Iic_zero {d : ℕ} (h0 : 0 < d) :
    Finset.Iic (⟨0, h0⟩ : Fin d) = {⟨0, h0⟩} := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega

private lemma finset_Iic_succ {d k : ℕ} (hk1 : k + 1 < d) :
    Finset.Iic (⟨k + 1, hk1⟩ : Fin d) =
      insert ⟨k + 1, hk1⟩ (Finset.Iic (⟨k, by omega⟩ : Fin d)) := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega

private lemma duffyMap_succ {d k : ℕ} (t : EuclideanSpace ℝ (Fin d)) (hk1 : k + 1 < d) :
    duffyMap d t ⟨k + 1, hk1⟩ =
      (t ⟨k + 1, hk1⟩ / 2 + 1 / 2) * duffyMap d t ⟨k, by omega⟩ := by
  simp only [duffyMap_apply, finset_Iic_succ hk1]
  rw [Finset.prod_insert (by simp [Fin.le_def])]

/-- Surjectivity of `duffyMap d` from `unitCube d` onto `unitSimplex d`. -/
theorem duffyMap_surjOn (d : ℕ) : Set.SurjOn (duffyMap d) (unitCube d) (unitSimplex d) := by
  intro x hx
  rw [mem_unitSimplex_iff] at hx
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
    if hj : j.1 = 0 then 2 * x j - 1
    else
      let prev : Fin d := ⟨j.1 - 1, by omega⟩
      if x prev = 0 then -1 else 2 * (x j / x prev) - 1
  have hu_cube : u ∈ unitCube d := by
    rw [mem_unitCube_iff]
    intro j
    dsimp only [u]
    change (if hj : j.1 = 0 then 2 * x j - 1
      else if x ⟨j.1 - 1, by omega⟩ = 0 then -1
      else 2 * (x j / x ⟨j.1 - 1, by omega⟩) - 1) ∈ Set.Icc (-1 : ℝ) 1
    split_ifs with hj hprev
    · exact ⟨by linarith [(hx.1 j).1], by linarith [(hx.1 j).2]⟩
    · exact ⟨by norm_num, by norm_num⟩
    · have hprev_pos : 0 < x ⟨j.1 - 1, by omega⟩ :=
        lt_of_le_of_ne (hx.1 _).1 (Ne.symm hprev)
      have hle_prev : x j ≤ x ⟨j.1 - 1, by omega⟩ :=
        hx.2 (show (⟨j.1 - 1, by omega⟩ : Fin d) ≤ j by simp [Fin.le_def])
      have hdiv_nn : 0 ≤ x j / x ⟨j.1 - 1, by omega⟩ := div_nonneg (hx.1 j).1 hprev_pos.le
      have hdiv_le : x j / x ⟨j.1 - 1, by omega⟩ ≤ 1 := (div_le_one hprev_pos).mpr hle_prev
      exact ⟨by linarith, by linarith⟩
  have hduffy : ∀ k : ℕ, ∀ hk : k < d, duffyMap d u ⟨k, hk⟩ = x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [duffyMap_apply, finset_Iic_zero hk, Finset.prod_singleton]
      simp [u]; ring
    | succ k ih =>
      intro hk1
      have hk : k < d := by omega
      rw [duffyMap_succ u hk1, ih hk]
      have hu_val : u ⟨k + 1, hk1⟩ =
          if x ⟨k, hk⟩ = 0 then -1 else 2 * (x ⟨k + 1, hk1⟩ / x ⟨k, hk⟩) - 1 := by
        simp [u]
      rw [hu_val]
      split_ifs with hxk
      · have hle : x ⟨k + 1, hk1⟩ ≤ x ⟨k, hk⟩ :=
          hx.2 (show (⟨k, hk⟩ : Fin d) ≤ ⟨k + 1, hk1⟩ by simp [Fin.le_def])
        have h0 : x ⟨k + 1, hk1⟩ = 0 := le_antisymm (hxk ▸ hle) (hx.1 _).1
        simp [hxk, h0]
      · field_simp [hxk]; ring
  refine ⟨u, hu_cube, ?_⟩
  ext i
  exact hduffy i.1 i.2

/-- Exact image identity `duffyMap d '' unitCube d = unitSimplex d`. -/
theorem duffyMap_image_unitCube (d : ℕ) : duffyMap d '' unitCube d = unitSimplex d :=
  Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun _ ht ↦ duffyMap_mem_unitSimplex ht)
    (duffyMap_surjOn d)

private lemma duffyMap_injOn_ne_neg_one (d : ℕ) :
    Set.InjOn (duffyMap d) {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, t i ≠ -1} := by
  intro t₁ ht₁ t₂ _ hEq
  have hcoord : ∀ k : ℕ, ∀ hk : k < d, t₁ ⟨k, hk⟩ = t₂ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hk⟩) hEq
      simp only [duffyMap_apply, finset_Iic_zero hk, Finset.prod_singleton] at h0
      linarith
    | succ k ih =>
      intro hk1
      have hk : k < d := by omega
      have hprod_ne : duffyMap d t₁ ⟨k, hk⟩ ≠ 0 := by
        rw [duffyMap_apply]
        refine Finset.prod_ne_zero_iff.mpr fun j _ hzero ↦ ?_
        exact ht₁ j (by linarith)
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨k + 1, hk1⟩) hEq
      have hprev := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨k, hk⟩) hEq
      rw [duffyMap_succ t₁ hk1, duffyMap_succ t₂ hk1, ← hprev] at h1
      have hfac := mul_right_cancel₀ hprod_ne h1
      linarith
  ext i
  exact hcoord i.1 i.2

/-- The $d$-dimensional simplex Chebyshev zero grid `duffyMap d '' (cubeChebyshevGrid d m n)`
inside `unitSimplex d`. -/
@[expose] noncomputable def simplexChebyshevGrid (d m n : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (cubeChebyshevGrid d m n).image (duffyMap d)

/-- Definitional equation for `simplexChebyshevGrid`. -/
theorem simplexChebyshevGrid_def (d m n : ℕ) :
    simplexChebyshevGrid d m n = (cubeChebyshevGrid d m n).image (duffyMap d) := rfl

/-- Membership characterization for `simplexChebyshevGrid`. -/
@[simp, grind =]
theorem mem_simplexChebyshevGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexChebyshevGrid d m n ↔ ∃ t ∈ cubeChebyshevGrid d m n, duffyMap d t = x := by
  simp [simplexChebyshevGrid_def]

/-- Every point of `simplexChebyshevGrid d m n` belongs to `unitSimplex d`. -/
theorem simplexChebyshevGrid_subset_unitSimplex (d m n : ℕ) :
    (simplexChebyshevGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitSimplex d := by
  intro x hx
  rw [Finset.mem_coe, mem_simplexChebyshevGrid] at hx
  rcases hx with ⟨t, ht, rfl⟩
  exact duffyMap_mem_unitSimplex (cubeChebyshevGrid_subset_unitCube d m n (Finset.mem_coe.mpr ht))

/-- Cardinality upper bound `(simplexChebyshevGrid d m n).card ≤ (m * n) ^ d`. -/
theorem card_simplexChebyshevGrid_le (d m n : ℕ) :
    (simplexChebyshevGrid d m n).card ≤ (m * n) ^ d := by
  rw [simplexChebyshevGrid_def]
  exact Finset.card_image_le.trans_eq (card_cubeChebyshevGrid d m n)

/-- Exact cardinality `(simplexChebyshevGrid d m n).card = (m * n) ^ d`, since every node of
`chebyshevPoints (m * n)` lies strictly in `(-1, 1)` and hence `duffyMap d` is injective on
`cubeChebyshevGrid d m n`. -/
@[simp, grind =]
theorem card_simplexChebyshevGrid (d m n : ℕ) :
    (simplexChebyshevGrid d m n).card = (m * n) ^ d := by
  rw [simplexChebyshevGrid_def, Finset.card_image_of_injOn, card_cubeChebyshevGrid]
  refine (duffyMap_injOn_ne_neg_one d).mono fun t ht ↦ ?_
  intro i
  have hmem := chebyshevPoints_subset_Ioo (m * n)
    (Finset.mem_coe.mpr (mem_cubeChebyshevGrid.mp (Finset.mem_coe.mp ht) i))
  exact ne_of_gt hmem.1

/-- The $d$-dimensional simplex Chebyshev–Lobatto grid
`duffyMap d '' (cubeChebyshevLobattoGrid d m n)` inside `unitSimplex d`. -/
@[expose] noncomputable def simplexChebyshevLobattoGrid (d m n : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (cubeChebyshevLobattoGrid d m n).image (duffyMap d)

/-- Definitional equation for `simplexChebyshevLobattoGrid`. -/
theorem simplexChebyshevLobattoGrid_def (d m n : ℕ) :
    simplexChebyshevLobattoGrid d m n = (cubeChebyshevLobattoGrid d m n).image (duffyMap d) := rfl

/-- Membership characterization for `simplexChebyshevLobattoGrid`. -/
@[simp, grind =]
theorem mem_simplexChebyshevLobattoGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexChebyshevLobattoGrid d m n ↔
      ∃ t ∈ cubeChebyshevLobattoGrid d m n, duffyMap d t = x := by
  simp [simplexChebyshevLobattoGrid_def]

/-- Every point of `simplexChebyshevLobattoGrid d m n` belongs to `unitSimplex d`. -/
theorem simplexChebyshevLobattoGrid_subset_unitSimplex (d m n : ℕ) :
    (simplexChebyshevLobattoGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitSimplex d := by
  intro x hx
  rw [Finset.mem_coe, mem_simplexChebyshevLobattoGrid] at hx
  rcases hx with ⟨t, ht, rfl⟩
  exact duffyMap_mem_unitSimplex
    (cubeChebyshevLobattoGrid_subset_unitCube d m n (Finset.mem_coe.mpr ht))

/-- Cardinality upper bound `(simplexChebyshevLobattoGrid d m n).card ≤ (m * n + 1) ^ d`. -/
theorem card_simplexChebyshevLobattoGrid_le (d m n : ℕ) :
    (simplexChebyshevLobattoGrid d m n).card ≤ (m * n + 1) ^ d := by
  rw [simplexChebyshevLobattoGrid_def]
  exact Finset.card_image_le.trans_eq (card_cubeChebyshevLobattoGrid d m n)

end DuffyAndGrids

/-! ### 2. Simplex Polynomial Norming and Admissible Meshes -/

section SimplexNorming

private lemma eval_aeval_poly {d : ℕ} (u : ℝ) (L : Fin d → ℝ[X]) (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.aeval L p).eval u = MvPolynomial.eval (fun i ↦ (L i).eval u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, hp]

private lemma exists_slice_poly_duffy {d n : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ n) (t : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧
      ∀ u : ℝ, q.eval u = TauCeti.polynomialEvalₗ (Fin d) p
        (duffyMap d (WithLp.toLp 2 (Function.update (fun k ↦ t k) j u))) := by
  classical
  let cprod (i : Fin d) : ℝ := ∏ k ∈ (Finset.Iic i).erase j, (t k / 2 + 1 / 2)
  let L : Fin d → ℝ[X] := fun i ↦
    if j ≤ i then
      Polynomial.C (cprod i) * (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2))
    else Polynomial.C (∏ k ∈ Finset.Iic i, (t k / 2 + 1 / 2))
  have hL_deg : ∀ i : Fin d, (L i).natDegree ≤ 1 := fun i ↦ by
    dsimp only [L]
    split_ifs
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
  refine ⟨MvPolynomial.aeval L p, ?_, fun u ↦ ?_⟩
  · rw [p.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_def]
    rw [MvPolynomial.aeval_monomial]
    change (Polynomial.C (p.coeff s) * s.prod fun i e ↦ L i ^ e).natDegree ≤ n
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin d, (L i ^ s i).natDegree
        ≤ ∑ i : Fin d, s i * (L i).natDegree :=
            Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
      _ ≤ ∑ i : Fin d, s i * 1 :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hL_deg i)
      _ = s.sum (fun _ e ↦ e) := by
            simp only [mul_one]
            exact (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
      _ ≤ n := hp
  · rw [eval_aeval_poly, TauCeti.polynomialEvalₗ_apply]
    refine congrArg (fun x ↦ MvPolynomial.eval x p) (funext fun i ↦ ?_)
    rw [duffyMap_apply]
    dsimp only [L]
    split_ifs with hij
    · have hjmem : j ∈ Finset.Iic i := Finset.mem_Iic.mpr hij
      have hprod_eq : ∏ k ∈ Finset.Iic i,
          ((Function.update (fun r ↦ t r) j u k) / 2 + 1 / 2) =
          (u / 2 + 1 / 2) * cprod i := by
        rw [← Finset.mul_prod_erase (Finset.Iic i)
          (fun k ↦ (Function.update (fun r ↦ t r) j u k) / 2 + 1 / 2) hjmem]
        change (Function.update (fun r ↦ t r) j u j / 2 + 1 / 2) *
            ∏ k ∈ (Finset.Iic i).erase j,
              (Function.update (fun r ↦ t r) j u k / 2 + 1 / 2) = _
        rw [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [hprod_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
      ring
    · simp only [Polynomial.eval_C]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hij (h ▸ Finset.mem_Iic.mp hk)
      have hupd : Function.update (fun r ↦ t r) j u k = t k :=
        Function.update_of_ne hkj u (fun r ↦ t r)
      rw [hupd]

private lemma univariate_slice_le_sup_of_isChebyshevAngleNet {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S : Finset ℝ} (hS : IsChebyshevAngleNet S (m * n)) {q : ℝ[X]} (hq : q.natDegree ≤ n)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |q.eval u| ≤ chebyshevConstant m * S.sup' hS.2.1 (fun s ↦ |q.eval s|) := by
  let q1 : MvPolynomial (Fin 1) ℝ :=
    ∑ k ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff k) * MvPolynomial.X 0 ^ k
  have hq1_deg : q1.totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using hk_le.trans hq)
  have hq1_eval : ∀ v : ℝ,
      TauCeti.polynomialEvalₗ (Fin 1) q1 (WithLp.toLp 2 ![v]) = q.eval v := fun v ↦ by
    rw [TauCeti.polynomialEvalₗ_apply, MvPolynomial.eval_sum]
    simp only [map_mul, eval_C, map_pow, eval_X]
    exact (Polynomial.eval_eq_sum_range (p := q) v).symm
  have hbound := supNormOn_unitCube_le_of_isChebyshevAngleNet (d := 1) le_rfl hm hn hS hq1_deg
  have hbdd_cube : BddAbove ((fun x : EuclideanSpace ℝ (Fin 1) ↦
      |TauCeti.polynomialEvalₗ (Fin 1) q1 x|) ''
        {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        |TauCeti.polynomialEvalₗ (Fin 1) q1 x|) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ |TauCeti.polynomialEvalₗ (Fin 1) q1 x|) =
          fun x ↦ |q.eval (x 0)| := by
        ext x
        have hx : x = WithLp.toLp 2 ![x 0] := by ext i; fin_cases i; rfl
        conv_lhs => rw [hx, hq1_eval]
      rw [heq]
      exact (q.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).abs
    exact ((isCompact_unitCube 1).image hcont).bddAbove
  have hu_mem : WithLp.toLp 2 ![u] ∈
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1} :=
    fun i ↦ by fin_cases i; exact hu
  have hle_cube : |q.eval u| ≤ FiniteElement.supNormOn
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1}
      (TauCeti.polynomialEvalₗ (Fin 1) q1) := by
    rw [← hq1_eval u]
    exact FiniteElement.abs_apply_le_supNormOn hbdd_cube hu_mem
  have hgrid_le : FiniteElement.supNormOn (cubeGrid 1 S) (TauCeti.polynomialEvalₗ (Fin 1) q1) ≤
      S.sup' hS.2.1 (fun s ↦ |q.eval s|) := by
    obtain ⟨s₀, hs₀⟩ := hS.2.1
    have hne : (cubeGrid 1 S : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
      ⟨WithLp.toLp 2 ![s₀],
        Finset.mem_coe.mpr (mem_cubeGrid.mpr fun i ↦ by fin_cases i; exact hs₀)⟩
    refine FiniteElement.supNormOn_le_of_forall hne fun z hz ↦ ?_
    have hz_mem : z 0 ∈ S := mem_cubeGrid.mp (Finset.mem_coe.mp hz) 0
    have hz_eq : z = WithLp.toLp 2 ![z 0] := by ext i; fin_cases i; rfl
    conv_lhs => rw [hz_eq, hq1_eval]
    exact Finset.le_sup' (fun s ↦ |q.eval s|) hz_mem
  exact hle_cube.trans
    (hbound.trans (mul_le_mul_of_nonneg_left hgrid_le (chebyshevConstant_pos hm).le))

/-- **Norming inequality on `unitSimplex d`**: if `2 ≤ m`, `1 ≤ n`, `S` is a Chebyshev angle
net of order `m * n`, and `p.totalDegree ≤ n`, then
`supNormOn (unitSimplex d) p ≤ (chebyshevConstant m) ^ d * supNormOn (duffyMap d '' S^d) p`.
-/
theorem supNormOn_unitSimplex_le_of_isChebyshevAngleNet {d m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S : Finset ℝ} (hS : IsChebyshevAngleNet S (m * n)) {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ n) :
    FiniteElement.supNormOn (unitSimplex d) (TauCeti.polynomialEvalₗ (Fin d) p) ≤
      chebyshevConstant m ^ d *
        FiniteElement.supNormOn ((cubeGrid d S).image (duffyMap d))
          (TauCeti.polynomialEvalₗ (Fin d) p) := by
  have himg_grid : (((cubeGrid d S).image (duffyMap d) : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = duffyMap d '' (cubeGrid d S : Set _) := by
    simp [Finset.coe_image]
  rw [← duffyMap_image_unitCube d, himg_grid,
    FiniteElement.supNormOn_image_comp, FiniteElement.supNormOn_image_comp]
  set f : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.polynomialEvalₗ (Fin d) p ∘ duffyMap d
  set M_grid : ℝ := FiniteElement.supNormOn (cubeGrid d S) f
  have hbdd_grid :
      BddAbove ((fun x ↦ |f x|) '' (cubeGrid d S : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((cubeGrid d S).finite_toSet.image _).bddAbove
  have hstep : ∀ k : ℕ, k ≤ d → ∀ t : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, i.1 < k → t i ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ i : Fin d, k ≤ i.1 → t i ∈ S) →
      |f t| ≤ chebyshevConstant m ^ k * M_grid := by
    intro k
    induction k with
    | zero =>
      intro _ t _ htS
      have ht_mem : t ∈ (cubeGrid d S : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.mem_coe.mpr (mem_cubeGrid.mpr fun i ↦ htS i (Nat.zero_le _))
      simpa using FiniteElement.abs_apply_le_supNormOn hbdd_grid ht_mem
    | succ k ih =>
      intro hk1 t htI htS
      let j : Fin d := ⟨k, hk1⟩
      obtain ⟨q, hq_deg, hq_eval⟩ := exists_slice_poly_duffy hp t j
      have hslice_le : ∀ s ∈ S, |q.eval s| ≤ chebyshevConstant m ^ k * M_grid := by
        intro s hs
        rw [hq_eval s]
        let ts : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update (fun r ↦ t r) j s)
        refine ih (by omega) ts (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hij : i ≠ j := fun h ↦ by simp [j, h] at hi
          simpa [ts, Function.update_of_ne hij] using htI i (by omega)
        · rcases eq_or_ne i j with rfl | hij
          · simpa [ts] using hs
          · have hge : k + 1 ≤ i.1 := by
              have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simpa [ts, Function.update_of_ne hij] using htS i hge
      have ht_upd : t = WithLp.toLp 2 (Function.update (fun r ↦ t r) j (t j)) := by
        ext i
        by_cases hij : i = j <;> simp [hij]
      have hq_t : f t = q.eval (t j) := by
        dsimp only [f]
        rw [Function.comp_apply, hq_eval (t j), ← ht_upd]
      have h1d := univariate_slice_le_sup_of_isChebyshevAngleNet hm hn hS hq_deg
        (htI j (by simp [j]))
      have hsup : S.sup' hS.2.1 (fun s ↦ |q.eval s|) ≤ chebyshevConstant m ^ k * M_grid :=
        Finset.sup'_le hS.2.1 _ hslice_le
      calc |f t| = |q.eval (t j)| := by rw [hq_t]
        _ ≤ chebyshevConstant m * S.sup' hS.2.1 (fun s ↦ |q.eval s|) := h1d
        _ ≤ chebyshevConstant m * (chebyshevConstant m ^ k * M_grid) :=
            mul_le_mul_of_nonneg_left hsup (chebyshevConstant_pos hm).le
        _ = chebyshevConstant m ^ (k + 1) * M_grid := by ring
  refine FiniteElement.supNormOn_le_of_forall (nonempty_unitCube d) fun t ht ↦ ?_
  rw [mem_unitCube_iff] at ht
  exact hstep d le_rfl t (fun i _ ↦ ht i) (fun i hi ↦ False.elim (Nat.not_lt.mpr hi i.2))

/-- Simplex Chebyshev zero grids form an admissible polynomial mesh on `unitSimplex d` for
`2 ≤ m`, with constant `(chebyshevConstant m) ^ d` and exponent `d`. -/
theorem admissiblePolyMesh_simplexChebyshevGrid {d m : ℕ} (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitSimplex d) (simplexChebyshevGrid d m)
      (chebyshevConstant m ^ d) d := by
  refine ⟨fun n _ ↦ simplexChebyshevGrid_subset_unitSimplex d m n, fun n hn ↦
    ⟨simplexChebyshevGrid_subset_unitSimplex d m n, fun p hp ↦ ?_⟩,
    ⟨(m : ℝ) ^ d, by positivity, fun n _ ↦ ?_⟩⟩
  · rw [simplexChebyshevGrid_def, cubeChebyshevGrid_def, chebyshevPoints_def]
    exact supNormOn_unitSimplex_le_of_isChebyshevAngleNet hm hn
      (chebyshevZeroFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn)) hp
  · rw [card_simplexChebyshevGrid, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.rpow_natCast]

/-- Simplex Chebyshev–Lobatto grids form an admissible polynomial mesh on `unitSimplex d` for
`2 ≤ m`, with constant `(chebyshevConstant m) ^ d` and exponent `d`. -/
theorem admissiblePolyMesh_simplexChebyshevLobattoGrid {d m : ℕ} (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitSimplex d) (simplexChebyshevLobattoGrid d m)
      (chebyshevConstant m ^ d) d := by
  refine ⟨fun n _ ↦ simplexChebyshevLobattoGrid_subset_unitSimplex d m n, fun n hn ↦
    ⟨simplexChebyshevLobattoGrid_subset_unitSimplex d m n, fun p hp ↦ ?_⟩,
    ⟨((m + 1 : ℕ) : ℝ) ^ d, by positivity, fun n hn ↦ ?_⟩⟩
  · rw [simplexChebyshevLobattoGrid_def, cubeChebyshevLobattoGrid_def, chebyshevLobattoPoints_def]
    exact supNormOn_unitSimplex_le_of_isChebyshevAngleNet hm hn
      (chebyshevLobattoFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn)) hp
  · have hle : m * n + 1 ≤ (m + 1) * n := by nlinarith
    have hcard_le : (simplexChebyshevLobattoGrid d m n).card ≤ ((m + 1) * n) ^ d :=
      (card_simplexChebyshevLobattoGrid_le d m n).trans (Nat.pow_le_pow_left hle d)
    have hpow : ((simplexChebyshevLobattoGrid d m n).card : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d := by
      exact_mod_cast hcard_le.trans_eq (Nat.mul_pow (m + 1) n d)
    simpa [Real.rpow_natCast] using hpow

end SimplexNorming

/-! ### 3. Lebesgue Constant Bounds and Projector Corollaries on the Simplex -/

section SimplexLebesgueBounds

/-- Operator norm identity on `unitSimplex d`: `lebesgueConstant (unitSimplex d) φ` equals
`‖samplingOperator (unitSimplex d) ξ φ‖` whenever `ξ` is injective. -/
theorem lebesgueConstant_eq_norm_simplex {d M : ℕ} (ξ : Fin M → unitSimplex d)
    (φ : Fin M → C(unitSimplex d, ℝ)) (hξ : Function.Injective ξ) :
    lebesgueConstant (unitSimplex d) φ = ‖samplingOperator (unitSimplex d) ξ φ‖ :=
  (norm_samplingOperator_eq_lebesgueConstant (unitSimplex d) ξ φ hξ).symm

/-- Two-sided Lebesgue constant estimate on `unitSimplex d` using simplex Chebyshev zero grids for
any polynomial family in `polyRestrictionSubmodule (unitSimplex d) n`. -/
theorem lebesgueConstant_bounds_simplex {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitSimplex d) ξ φ
    (simplexChebyshevGrid d m n) (chebyshevConstant m ^ d) hξ hφ
    ((admissiblePolyMesh_simplexChebyshevGrid hm).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

/-- Two-sided Lebesgue constant estimate on `unitSimplex d` using simplex Chebyshev–Lobatto grids
for any polynomial family in `polyRestrictionSubmodule (unitSimplex d) n`. -/
theorem lebesgueConstant_bounds_simplex_lobatto {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitSimplex d) ξ φ
    (simplexChebyshevLobattoGrid d m n) (chebyshevConstant m ^ d) hξ hφ
    ((admissiblePolyMesh_simplexChebyshevLobattoGrid hm).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

/-- Two-sided Lebesgue constant estimate on `unitSimplex d` using simplex Chebyshev zero grids
when `φ` spans `polyRestrictionSubmodule (unitSimplex d) n`. -/
theorem lebesgueConstant_bounds_simplex_of_span {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule (unitSimplex d) n) :
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) :=
  lebesgueConstant_bounds_simplex hm hn ξ hξ φ
    fun i ↦ hφ ▸ Submodule.subset_span (Set.mem_range_self i)

/-- Two-sided Lebesgue constant estimate on `unitSimplex d` using simplex Chebyshev–Lobatto grids
when `φ` spans `polyRestrictionSubmodule (unitSimplex d) n`. -/
theorem lebesgueConstant_bounds_simplex_lobatto_of_span {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule (unitSimplex d) n) :
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_simplex_lobatto hm hn ξ hξ φ
    fun i ↦ hφ ▸ Submodule.subset_span (Set.mem_range_self i)

/-- Any sampling projection onto `polyRestrictionSubmodule (unitSimplex d) n` has operator norm
at least `1`. -/
theorem one_le_norm_samplingOperator_of_proj_simplex {d M n : ℕ} (ξ : Fin M → unitSimplex d)
    (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hproj : ∀ f ∈ polyRestrictionSubmodule (unitSimplex d) n,
      samplingOperator (unitSimplex d) ξ φ f = f) :
    1 ≤ ‖samplingOperator (unitSimplex d) ξ φ‖ := by
  rw [← lebesgueConstant_eq_norm_simplex ξ φ hξ]
  exact one_le_lebesgueConstant_of_proj (unitSimplex d) (nonempty_unitSimplex d) ξ φ
    (hproj _ (const_mem_polyRestrictionSubmodule (unitSimplex d) n 1))

/-- Two-sided Lebesgue constant estimate for Lagrange interpolation on `unitSimplex d` using
simplex Chebyshev zero grids. -/
theorem lebesgueConstant_bounds_lagrange_simplex {d N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin N → unitSimplex d) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitSimplex d) (p k)) =
      polyRestrictionSubmodule (unitSimplex d) n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    lebesgueMeshNorm (unitSimplex d) (lagrangeCardinal (unitSimplex d) ξ p)
        (simplexChebyshevGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ (lagrangeCardinal (unitSimplex d) ξ p)‖ ∧
    ‖samplingOperator (unitSimplex d) ξ (lagrangeCardinal (unitSimplex d) ξ p)‖ ≤
      chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (lagrangeCardinal (unitSimplex d) ξ p)
          (simplexChebyshevGrid d m n) :=
  lebesgueConstant_bounds_simplex_of_span hm hn ξ
    (injective_of_isUnit_vandermondeMatrix (unitSimplex d) ξ p hξ)
    (lagrangeCardinal (unitSimplex d) ξ p)
    (lagrangeCardinals_eq_vandermonde_ratio (unitSimplex d) ξ p hp_span hξ).2.2.1.2

/-- Two-sided Lebesgue constant estimate for Lagrange interpolation on `unitSimplex d` using
simplex Chebyshev–Lobatto grids. -/
theorem lebesgueConstant_bounds_lagrange_simplex_lobatto {d N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin N → unitSimplex d) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitSimplex d) (p k)) =
      polyRestrictionSubmodule (unitSimplex d) n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    lebesgueMeshNorm (unitSimplex d) (lagrangeCardinal (unitSimplex d) ξ p)
        (simplexChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitSimplex d) ξ (lagrangeCardinal (unitSimplex d) ξ p)‖ ∧
    ‖samplingOperator (unitSimplex d) ξ (lagrangeCardinal (unitSimplex d) ξ p)‖ ≤
      chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (lagrangeCardinal (unitSimplex d) ξ p)
          (simplexChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_simplex_lobatto_of_span hm hn ξ
    (injective_of_isUnit_vandermondeMatrix (unitSimplex d) ξ p hξ)
    (lagrangeCardinal (unitSimplex d) ξ p)
    (lagrangeCardinals_eq_vandermonde_ratio (unitSimplex d) ξ p hp_span hξ).2.2.1.2

private lemma weightedLeastSquares_bounds_of_isPolyNormingSet_set {d M N n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace K]
    (ξ : Fin M → K) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(K, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (c : ℝ) (hc : 0 ≤ c)
    (hX : IsPolyNormingSet d n K X c) :
    (∀ f ∈ polyRestrictionSubmodule K n, weightedLeastSquaresCLM K ξ w π f = f) ∧
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) X ≤
        ‖weightedLeastSquaresCLM K ξ w π‖ ∧
      ‖weightedLeastSquaresCLM K ξ w π‖ ≤
        c * lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) X := by
  classical
  have hWLS := weightedLeastSquares_eq_reproducingKernel K ξ w hw π hπ_span hπ_orth
  let S : Finset K := Finset.univ.image ξ
  let e : Fin S.card ≃ S := S.equivFin.symm
  let W : S → ℝ := fun y ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ ξ j = y.1), w j
  let ξ' : Fin S.card → K := fun r ↦ (e r).1
  let φ' : Fin S.card → C(K, ℝ) := fun r ↦
    ⟨fun x ↦ W (e r) * reproducingKernel π x (e r).1, by
      simp only [reproducingKernel_apply]; fun_prop⟩
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin M)), ξ j ∈ S :=
    fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hπ_mem : ∀ k, π k ∈ polyRestrictionSubmodule K n :=
    fun k ↦ hπ_span ▸ Submodule.subset_span (Set.mem_range_self k)
  have hφ'_mem : ∀ r, φ' r ∈ polyRestrictionSubmodule K n := fun r ↦ by
    have heq : φ' r = ∑ k : Fin N, (W (e r) * π k (e r).1) • π k := by
      ext x
      simp only [φ', reproducingKernel_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hπ_mem k)
  have hsam' : samplingOperator K ξ' φ' = weightedLeastSquaresCLM K ξ w π := by
    rw [hWLS.1]; ext f x
    simp only [samplingOperator_apply, φ', ξ', weightedLeastSquaresWeights_apply]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach S]
    refine (Equiv.sum_comp e fun y : S ↦
      f y.1 * (W y * reproducingKernel π x y.1)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    simp only [W, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [(Finset.mem_filter.mp hj).2]
  have hleb' : lebesgueFunction K φ' =
      lebesgueFunction K (weightedLeastSquaresWeights K ξ w π) := by
    ext x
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
  have hmesh : lebesgueMeshNorm K φ' X =
      lebesgueMeshNorm K (weightedLeastSquaresWeights K ξ w π) X := by
    simp [lebesgueMeshNorm_def, hleb']
  refine ⟨hWLS.2.2.1, ?_⟩
  rw [← hsam', ← hmesh]
  exact lebesgueConstant_bounds_of_isPolyNormingSet K ξ' φ' X c
    (Subtype.val_injective.comp e.injective) hφ'_mem hX hc

/-- Discrete weighted least-squares on `unitSimplex d` is a projection onto
`polyRestrictionSubmodule (unitSimplex d) n` and satisfies the two-sided Lebesgue constant bounds
on `simplexChebyshevGrid d m n`. -/
theorem weightedLeastSquares_bounds_simplex {d M N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (π : Fin N → C(unitSimplex d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitSimplex d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitSimplex d) n,
        weightedLeastSquaresCLM (unitSimplex d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevGrid d m n) ≤ ‖weightedLeastSquaresCLM (unitSimplex d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitSimplex d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevGrid d m n) :=
  weightedLeastSquares_bounds_of_isPolyNormingSet_set (unitSimplex d) ξ w hw π hπ_span hπ_orth
    (simplexChebyshevGrid d m n) (chebyshevConstant m ^ d)
    (pow_nonneg (chebyshevConstant_pos hm).le d)
    ((admissiblePolyMesh_simplexChebyshevGrid hm).isPolyNormingSet hn)

/-- Discrete weighted least-squares on `unitSimplex d` is a projection onto
`polyRestrictionSubmodule (unitSimplex d) n` and satisfies the two-sided Lebesgue constant bounds
on `simplexChebyshevLobattoGrid d m n`. -/
theorem weightedLeastSquares_bounds_simplex_lobatto {d M N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (π : Fin N → C(unitSimplex d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitSimplex d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitSimplex d) n,
        weightedLeastSquaresCLM (unitSimplex d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevLobattoGrid d m n) ≤
        ‖weightedLeastSquaresCLM (unitSimplex d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitSimplex d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevLobattoGrid d m n) :=
  weightedLeastSquares_bounds_of_isPolyNormingSet_set (unitSimplex d) ξ w hw π hπ_span hπ_orth
    (simplexChebyshevLobattoGrid d m n) (chebyshevConstant m ^ d)
    (pow_nonneg (chebyshevConstant_pos hm).le d)
    ((admissiblePolyMesh_simplexChebyshevLobattoGrid hm).isPolyNormingSet hn)

/-- Sloan's hyperinterpolation on `unitSimplex d` is a projection onto
`polyRestrictionSubmodule (unitSimplex d) n` and satisfies the two-sided Lebesgue constant bounds
on `simplexChebyshevGrid d m n`. -/
theorem hyperinterpolation_bounds_simplex {d M N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure (unitSimplex d)) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → unitSimplex d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule (unitSimplex d) (2 * n),
      ∫ x : unitSimplex d, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(unitSimplex d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitSimplex d) n)
    (hL2 : ∀ k l : Fin N, ∫ x : unitSimplex d, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitSimplex d) n,
        hyperinterpolationCLM (unitSimplex d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevGrid d m n) ≤
        ‖hyperinterpolationCLM (unitSimplex d) ξ w π‖ ∧
      ‖hyperinterpolationCLM (unitSimplex d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevGrid d m n) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares (unitSimplex d) μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]
  exact weightedLeastSquares_bounds_simplex hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)

/-- Sloan's hyperinterpolation on `unitSimplex d` is a projection onto
`polyRestrictionSubmodule (unitSimplex d) n` and satisfies the two-sided Lebesgue constant bounds
on `simplexChebyshevLobattoGrid d m n`. -/
theorem hyperinterpolation_bounds_simplex_lobatto {d M N m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure (unitSimplex d)) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → unitSimplex d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule (unitSimplex d) (2 * n),
      ∫ x : unitSimplex d, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(unitSimplex d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitSimplex d) n)
    (hL2 : ∀ k l : Fin N, ∫ x : unitSimplex d, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitSimplex d) n,
        hyperinterpolationCLM (unitSimplex d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevLobattoGrid d m n) ≤
        ‖hyperinterpolationCLM (unitSimplex d) ξ w π‖ ∧
      ‖hyperinterpolationCLM (unitSimplex d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitSimplex d) (weightedLeastSquaresWeights (unitSimplex d) ξ w π)
          (simplexChebyshevLobattoGrid d m n) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares (unitSimplex d) μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]
  exact weightedLeastSquares_bounds_simplex_lobatto hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)

end SimplexLebesgueBounds

/-! ### 4. Convergence, Error Estimates, Midpoint Approximation, and Asymptotics -/

section SimplexErrorEstimates

private lemma tendsto_lebesgueMeshNorm_of_pow_bounds {d : ℕ} {L : ℝ} {A : ℕ → ℝ}
    (hbounds : ∀ m ≥ 2, A m ≤ L ∧ L ≤ chebyshevConstant m ^ d * A m) :
    Filter.Tendsto A Filter.atTop (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ᶠ m : ℕ in Filter.atTop, ‖A m - L‖ ≤ (chebyshevConstant m ^ d - 1) * L := by
    refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    obtain ⟨hAL, hLA⟩ := hbounds m hm
    have hpow_ge : 1 ≤ chebyshevConstant m ^ d :=
      one_le_pow₀ (one_lt_chebyshevConstant hm).le
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAL)]
    calc L - A m ≤ chebyshevConstant m ^ d * A m - A m := sub_le_sub_right hLA _
      _ = (chebyshevConstant m ^ d - 1) * A m := by ring
      _ ≤ (chebyshevConstant m ^ d - 1) * L :=
          mul_le_mul_of_nonneg_left hAL (sub_nonneg.mpr hpow_ge)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (chebyshevConstant m ^ d - 1) * L)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_chebyshevConstant_atTop.pow d).sub_const 1).mul_const L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle

private lemma relError_le_of_bounds_pow {c A L : ℝ} (hc : 1 ≤ c) (hL0 : 0 ≤ L)
    (hAL : A ≤ L) (hLA : L ≤ c * A) : 0 ≤ (L - A) / L ∧ (L - A) / L ≤ c - 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hAL) hL0, ?_⟩
  rcases eq_or_lt_of_le hL0 with rfl | _
  · simp [hc]
  · have hrel := lebesgue_relError_le hc hAL hLA
    rw [abs_of_nonneg (sub_nonneg.mpr hAL)] at hrel
    exact hrel.trans (div_le_self (sub_nonneg.mpr hc) hc)

/-- Convergence of the discrete mesh Lebesgue norm `‖λ_n‖_{X_n^m}` on `simplexChebyshevGrid d m n`
to `‖L_n‖` as `m → ∞` when `ξ` and `φ` are independent of `m`. -/
theorem tendsto_lebesgueMeshNorm_simplex {d M n : ℕ} (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    Filter.Tendsto
      (fun m : ℕ ↦ lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitSimplex d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_of_pow_bounds fun _ hm ↦
    lebesgueConstant_bounds_simplex hm hn ξ hξ φ hφ

/-- Convergence of the discrete mesh Lebesgue norm on `simplexChebyshevLobattoGrid d m n` to
`‖L_n‖` as `m → ∞` when `ξ` and `φ` are independent of `m`. -/
theorem tendsto_lebesgueMeshNorm_simplex_lobatto {d M n : ℕ} (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    Filter.Tendsto
      (fun m : ℕ ↦ lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitSimplex d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_of_pow_bounds fun _ hm ↦
    lebesgueConstant_bounds_simplex_lobatto hm hn ξ hξ φ hφ

/-- Relative error estimate `0 ≤ (‖L_n‖ - ‖λ_n‖_{X_n^m}) / ‖L_n‖ ≤ c_m ^ d - 1` on
`simplexChebyshevGrid d m n`. -/
theorem relError_lebesgue_simplex {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    0 ≤ (‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n)) /
        ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
      (‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n)) /
        ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex hm hn ξ hξ φ hφ
  relError_le_of_bounds_pow (one_le_pow₀ (one_lt_chebyshevConstant hm).le)
    (ContinuousLinearMap.opNorm_nonneg _) hAL hLA

/-- Relative error estimate `0 ≤ (‖L_n‖ - ‖λ_n‖_{X_n^m}) / ‖L_n‖ ≤ c_m ^ d - 1` on
`simplexChebyshevLobattoGrid d m n`. -/
theorem relError_lebesgue_simplex_lobatto {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    0 ≤ (‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitSimplex d) ξ φ‖ ∧
      (‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex_lobatto hm hn ξ hξ φ hφ
  relError_le_of_bounds_pow (one_le_pow₀ (one_lt_chebyshevConstant hm).le)
    (ContinuousLinearMap.opNorm_nonneg _) hAL hLA

/-- Absolute error estimate `0 ≤ ‖L_n‖ - ‖λ_n‖_{X_n^m} ≤ (c_m ^ d - 1) * ‖λ_n‖_{X_n^m}` on
`simplexChebyshevGrid d m n`. -/
theorem absError_lebesgue_simplex {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    0 ≤ ‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) ∧
      ‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) ≤
        (chebyshevConstant m ^ d - 1) *
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex hm hn ξ hξ φ hφ
  ⟨sub_nonneg.mpr hAL, by linarith⟩

/-- Absolute error estimate `0 ≤ ‖L_n‖ - ‖λ_n‖_{X_n^m} ≤ (c_m ^ d - 1) * ‖λ_n‖_{X_n^m}` on
`simplexChebyshevLobattoGrid d m n`. -/
theorem absError_lebesgue_simplex_lobatto {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    0 ≤ ‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) ∧
      ‖samplingOperator (unitSimplex d) ξ φ‖ -
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) ≤
        (chebyshevConstant m ^ d - 1) *
          lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex_lobatto hm hn ξ hξ φ hφ
  ⟨sub_nonneg.mpr hAL, by linarith⟩

/-- Midpoint approximation `(1 + chebyshevConstant m ^ d) / 2 * ‖λ_n‖_{X_n^m}` on
`simplexChebyshevGrid d m n`. -/
@[expose] noncomputable def midpointApprox_simplex {d M : ℕ} (m n : ℕ)
    (φ : Fin M → C(unitSimplex d, ℝ)) : ℝ :=
  (1 + chebyshevConstant m ^ d) / 2 *
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n)

/-- Definitional equation for `midpointApprox_simplex`. -/
theorem midpointApprox_simplex_def {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitSimplex d, ℝ)) :
    midpointApprox_simplex m n φ =
      (1 + chebyshevConstant m ^ d) / 2 *
        lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n) := rfl

/-- Midpoint approximation `(1 + chebyshevConstant m ^ d) / 2 * ‖λ_n‖_{X_n^m}` on
`simplexChebyshevLobattoGrid d m n`. -/
@[expose] noncomputable def midpointApprox_simplex_lobatto {d M : ℕ} (m n : ℕ)
    (φ : Fin M → C(unitSimplex d, ℝ)) : ℝ :=
  (1 + chebyshevConstant m ^ d) / 2 *
    lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n)

/-- Definitional equation for `midpointApprox_simplex_lobatto`. -/
theorem midpointApprox_simplex_lobatto_def {d M : ℕ} (m n : ℕ)
    (φ : Fin M → C(unitSimplex d, ℝ)) :
    midpointApprox_simplex_lobatto m n φ =
      (1 + chebyshevConstant m ^ d) / 2 *
        lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevLobattoGrid d m n) := rfl

/-- Midpoint relative error bound `|‖L_n‖ - Λ_n^m| / ‖L_n‖ ≤ (c_m ^ d - 1) / 2` on
`simplexChebyshevGrid d m n`. -/
theorem midpointRelError_lebesgue_simplex {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    |‖samplingOperator (unitSimplex d) ξ φ‖ - midpointApprox_simplex m n φ| /
      ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ (chebyshevConstant m ^ d - 1) / 2 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex hm hn ξ hξ φ hφ
  lebesgue_midpoint_relError_true_le (one_le_pow₀ (one_lt_chebyshevConstant hm).le) hAL hLA

/-- Midpoint relative error bound `|‖L_n‖ - Λ_n^m| / ‖L_n‖ ≤ (c_m ^ d - 1) / 2` on
`simplexChebyshevLobattoGrid d m n`. -/
theorem midpointRelError_lebesgue_simplex_lobatto {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    |‖samplingOperator (unitSimplex d) ξ φ‖ - midpointApprox_simplex_lobatto m n φ| /
      ‖samplingOperator (unitSimplex d) ξ φ‖ ≤ (chebyshevConstant m ^ d - 1) / 2 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_simplex_lobatto hm hn ξ hξ φ hφ
  lebesgue_midpoint_relError_true_le (one_le_pow₀ (one_lt_chebyshevConstant hm).le) hAL hLA

/-- Algebraic factorization `c_m ^ d - 1 = (∑ i ∈ Finset.range d, c_m ^ i) * (c_m - 1)`. -/
theorem chebyshevConstant_pow_sub_one_eq (d m : ℕ) :
    chebyshevConstant m ^ d - 1 =
      (∑ i ∈ Finset.range d, chebyshevConstant m ^ i) * (chebyshevConstant m - 1) :=
  (geom_sum_mul (chebyshevConstant m) d).symm

/-- Rational upper bound
`c_m ^ d - 1 ≤ (∑ i ∈ Finset.range d, (m / (m - 1)) ^ i) * (c_m - 1)` for `2 ≤ m`. -/
theorem chebyshevConstant_pow_sub_one_le (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    chebyshevConstant m ^ d - 1 ≤
      (∑ i ∈ Finset.range d, ((m : ℝ) / ((m : ℝ) - 1)) ^ i) * (chebyshevConstant m - 1) := by
  rw [chebyshevConstant_pow_sub_one_eq]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
    (sub_nonneg.mpr (one_lt_chebyshevConstant hm).le)
  exact pow_le_pow_left₀ (chebyshevConstant_pos hm).le (chebyshevConstant_le_div hm) i

/-- Combined geometric-sum relative error estimate on `simplexChebyshevGrid d m n`. -/
theorem relError_lebesgue_simplex_le_sum {d M m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitSimplex d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitSimplex d) n) :
    (‖samplingOperator (unitSimplex d) ξ φ‖ -
        lebesgueMeshNorm (unitSimplex d) φ (simplexChebyshevGrid d m n)) /
      ‖samplingOperator (unitSimplex d) ξ φ‖ ≤
      (∑ i ∈ Finset.range d, ((m : ℝ) / ((m : ℝ) - 1)) ^ i) * (chebyshevConstant m - 1) :=
  (relError_lebesgue_simplex hm hn ξ hξ φ hφ).2.trans (chebyshevConstant_pow_sub_one_le d hm)

/-- Scaled second-order asymptotic limit `(c_m ^ d - 1) * m ^ 2 → d * π ^ 2 / 8` as `m → ∞`. -/
theorem tendsto_chebyshevConstant_pow_sub_one_mul_sq_limit (d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (chebyshevConstant m ^ d - 1) * (m : ℝ) ^ 2)
      Filter.atTop (nhds ((d : ℝ) * Real.pi ^ 2 / 8)) := by
  have hsum : Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range d, chebyshevConstant m ^ i)
      Filter.atTop (nhds (d : ℝ)) := by
    induction d with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ, Nat.cast_succ]
      simpa using ih.add (by simpa using tendsto_chebyshevConstant_atTop.pow k)
  have hmul : Filter.Tendsto
      (fun m : ℕ ↦ (∑ i ∈ Finset.range d, chebyshevConstant m ^ i) *
        ((chebyshevConstant m - 1) * (m : ℝ) ^ 2))
      Filter.atTop (nhds ((d : ℝ) * (Real.pi ^ 2 / 8))) :=
    hsum.mul tendsto_chebyshevConstant_sub_one_mul_sq
  have heq : (fun m : ℕ ↦ (chebyshevConstant m ^ d - 1) * (m : ℝ) ^ 2) =
      fun m : ℕ ↦ (∑ i ∈ Finset.range d, chebyshevConstant m ^ i) *
        ((chebyshevConstant m - 1) * (m : ℝ) ^ 2) := by
    ext m
    rw [chebyshevConstant_pow_sub_one_eq, mul_assoc]
  rw [heq, show (d : ℝ) * Real.pi ^ 2 / 8 = (d : ℝ) * (Real.pi ^ 2 / 8) by ring]
  exact hmul

/-- Second-order asymptotic equivalence
`(c_m ^ d - 1) / (d * π ^ 2 / (8 * m ^ 2)) → 1` as `m → ∞` for `1 ≤ d`. -/
theorem tendsto_chebyshevConstant_pow_sub_one_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun m : ℕ ↦ (chebyshevConstant m ^ d - 1) / ((d : ℝ) * Real.pi ^ 2 / (8 * (m : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi : (d : ℝ) * Real.pi ^ 2 / 8 ≠ 0 := by positivity
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ ((chebyshevConstant m ^ d - 1) * (m : ℝ) ^ 2) / ((d : ℝ) * Real.pi ^ 2 / 8))
      Filter.atTop (nhds (((d : ℝ) * Real.pi ^ 2 / 8) / ((d : ℝ) * Real.pi ^ 2 / 8))) :=
    (tendsto_chebyshevConstant_pow_sub_one_mul_sq_limit d).div_const _
  rw [div_self hpi] at hdiv
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hd_pos.ne', hm_ne, Real.pi_ne_zero]

end SimplexErrorEstimates

/-! ### 5. Affine Simplex Transfer and Finite Unions of Simplices -/

section AffineAndUnionSimplices

/-- Compactness of any finite union of affinely transformed `unitSimplex d` sets. -/
theorem isCompact_biUnion_affineSimplex {d : ℕ} {ι : Type*} (R : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsCompact (⋃ i ∈ R, A i '' unitSimplex d) :=
  R.isCompact_biUnion fun i _ ↦
    (isCompact_unitSimplex d).image (A i).toAffineMap.continuous_of_finiteDimensional

/-- Affine transfer of `simplexChebyshevGrid d m` onto any affinely equivalent simplex
`A '' unitSimplex d`, preserving the mesh constant `(chebyshevConstant m) ^ d` and exponent `d`.
-/
theorem affine_image_simplex_mesh {d m : ℕ} (hm : 2 ≤ m)
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (A '' unitSimplex d)
      (fun n ↦ (simplexChebyshevGrid d m n).map A.toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d :=
  (admissiblePolyMesh_simplexChebyshevGrid hm).image_affineEquiv A

/-- Affine transfer of `simplexChebyshevLobattoGrid d m` onto any affinely equivalent simplex
`A '' unitSimplex d`, preserving the mesh constant `(chebyshevConstant m) ^ d` and exponent `d`.
-/
theorem affine_image_simplex_lobatto_mesh {d m : ℕ} (hm : 2 ≤ m)
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (A '' unitSimplex d)
      (fun n ↦ (simplexChebyshevLobattoGrid d m n).map A.toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d :=
  (admissiblePolyMesh_simplexChebyshevLobattoGrid hm).image_affineEquiv A

/-- Two-sided Lebesgue constant estimate on any affinely transformed simplex
`A '' unitSimplex d`. -/
theorem lebesgueConstant_bounds_affine_simplex {d M m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    [CompactSpace (A '' unitSimplex d)]
    (ξ : Fin M → A '' unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(A '' unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (A '' unitSimplex d) n) :
    lebesgueMeshNorm (A '' unitSimplex d) φ
        ((simplexChebyshevGrid d m n).map A.toEquiv.toEmbedding) ≤
      ‖samplingOperator (A '' unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (A '' unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (A '' unitSimplex d) φ
        ((simplexChebyshevGrid d m n).map A.toEquiv.toEmbedding) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (A '' unitSimplex d) ξ φ
    ((simplexChebyshevGrid d m n).map A.toEquiv.toEmbedding)
    (chebyshevConstant m ^ d) hξ hφ
    ((affine_image_simplex_mesh hm A).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

/-- Finite union property on triangulated or overlapping unions of affinely transformed simplices
using simplex Chebyshev zero grids, preserving constant `(chebyshevConstant m) ^ d` and exponent
`d`. -/
theorem isAdmissiblePolyMesh_biUnion_simplices {d m : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hm : 2 ≤ m)
    (R : Finset ι) (hR : R.Nonempty)
    (A : ι → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (⋃ i ∈ R, A i '' unitSimplex d)
      (fun n ↦ R.biUnion fun i ↦ (simplexChebyshevGrid d m n).map (A i).toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d := by
  have h := IsAdmissiblePolyMesh.biUnion_const_exp R hR
    (fun i ↦ A i '' unitSimplex d)
    (fun i _ ↦ (isCompact_unitSimplex d).image (A i).toAffineMap.continuous_of_finiteDimensional)
    (fun i n ↦ (simplexChebyshevGrid d m n).map (A i).toEquiv.toEmbedding)
    (fun _ ↦ chebyshevConstant m ^ d) d
    fun i _ ↦ affine_image_simplex_mesh hm (A i)
  simpa [Finset.sup'_const hR] using h

/-- Finite union property on triangulated or overlapping unions of affinely transformed simplices
using simplex Chebyshev–Lobatto grids, preserving constant `(chebyshevConstant m) ^ d` and
exponent `d`. -/
theorem isAdmissiblePolyMesh_biUnion_simplices_lobatto {d m : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hm : 2 ≤ m)
    (R : Finset ι) (hR : R.Nonempty)
    (A : ι → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePolyMesh d (⋃ i ∈ R, A i '' unitSimplex d)
      (fun n ↦ R.biUnion fun i ↦
        (simplexChebyshevLobattoGrid d m n).map (A i).toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d := by
  have h := IsAdmissiblePolyMesh.biUnion_const_exp R hR
    (fun i ↦ A i '' unitSimplex d)
    (fun i _ ↦ (isCompact_unitSimplex d).image (A i).toAffineMap.continuous_of_finiteDimensional)
    (fun i n ↦ (simplexChebyshevLobattoGrid d m n).map (A i).toEquiv.toEmbedding)
    (fun _ ↦ chebyshevConstant m ^ d) d
    fun i _ ↦ affine_image_simplex_lobatto_mesh hm (A i)
  simpa [Finset.sup'_const hR] using h

/-- Two-sided Lebesgue constant estimate on a finite nonempty union of affinely transformed
simplices using `isAdmissiblePolyMesh_biUnion_simplices`. -/
theorem lebesgueConstant_bounds_biUnion_simplices {d M m n : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (R : Finset ι) (hR : R.Nonempty)
    (A : ι → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    [CompactSpace (⋃ i ∈ R, A i '' unitSimplex d)]
    (ξ : Fin M → ⋃ i ∈ R, A i '' unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(⋃ i ∈ R, A i '' unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (⋃ i ∈ R, A i '' unitSimplex d) n) :
    lebesgueMeshNorm (⋃ i ∈ R, A i '' unitSimplex d) φ
        (R.biUnion fun i ↦ (simplexChebyshevGrid d m n).map (A i).toEquiv.toEmbedding) ≤
      ‖samplingOperator (⋃ i ∈ R, A i '' unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (⋃ i ∈ R, A i '' unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (⋃ i ∈ R, A i '' unitSimplex d) φ
        (R.biUnion fun i ↦ (simplexChebyshevGrid d m n).map (A i).toEquiv.toEmbedding) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (⋃ i ∈ R, A i '' unitSimplex d) ξ φ
    (R.biUnion fun i ↦ (simplexChebyshevGrid d m n).map (A i).toEquiv.toEmbedding)
    (chebyshevConstant m ^ d) hξ hφ
    ((isAdmissiblePolyMesh_biUnion_simplices hm R hR A).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

/-- Two-sided Lebesgue constant estimate on a finite nonempty union of affinely transformed
simplices using `isAdmissiblePolyMesh_biUnion_simplices_lobatto`. -/
theorem lebesgueConstant_bounds_biUnion_simplices_lobatto {d M m n : ℕ} {ι : Type*}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (R : Finset ι) (hR : R.Nonempty)
    (A : ι → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    [CompactSpace (⋃ i ∈ R, A i '' unitSimplex d)]
    (ξ : Fin M → ⋃ i ∈ R, A i '' unitSimplex d) (hξ : Function.Injective ξ)
    (φ : Fin M → C(⋃ i ∈ R, A i '' unitSimplex d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (⋃ i ∈ R, A i '' unitSimplex d) n) :
    lebesgueMeshNorm (⋃ i ∈ R, A i '' unitSimplex d) φ
        (R.biUnion fun i ↦
          (simplexChebyshevLobattoGrid d m n).map (A i).toEquiv.toEmbedding) ≤
      ‖samplingOperator (⋃ i ∈ R, A i '' unitSimplex d) ξ φ‖ ∧
    ‖samplingOperator (⋃ i ∈ R, A i '' unitSimplex d) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (⋃ i ∈ R, A i '' unitSimplex d) φ
        (R.biUnion fun i ↦
          (simplexChebyshevLobattoGrid d m n).map (A i).toEquiv.toEmbedding) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (⋃ i ∈ R, A i '' unitSimplex d) ξ φ
    (R.biUnion fun i ↦ (simplexChebyshevLobattoGrid d m n).map (A i).toEquiv.toEmbedding)
    (chebyshevConstant m ^ d) hξ hφ
    ((isAdmissiblePolyMesh_biUnion_simplices_lobatto hm R hR A).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

end AffineAndUnionSimplices

/-! ### 6. Concrete Non-Vacuity Witnesses on the Simplex -/

section Witnesses

private lemma eval_mvPoly_deg_le_one_simplex {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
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

/-- Non-degenerate 2D degree-1 Lagrange interpolation witness on `unitSimplex 2` with vertices
`{(0, 0), (1, 0), (1, 1)}`, satisfying `IsPolyNormingSet` on `simplexChebyshevGrid 2 2 1` with
constant `chebyshevConstant 2 ^ 2 = 2` and the two-sided Lebesgue constant bounds. -/
theorem exists_lagrange_simplex_witness :
    ∃ (ξ : Fin 3 → unitSimplex 2) (p : Fin 3 → MvPolynomial (Fin 2) ℝ),
      Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitSimplex 2) (p k)) =
        polyRestrictionSubmodule (unitSimplex 2) 1 ∧
      IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det ∧
      IsPolyNormingSet 2 1 (unitSimplex 2) (simplexChebyshevGrid 2 2 1)
        (chebyshevConstant 2 ^ 2) ∧
      lebesgueMeshNorm (unitSimplex 2) (lagrangeCardinal (unitSimplex 2) ξ p)
          (simplexChebyshevGrid 2 2 1) ≤
        ‖samplingOperator (unitSimplex 2) ξ (lagrangeCardinal (unitSimplex 2) ξ p)‖ ∧
      ‖samplingOperator (unitSimplex 2) ξ (lagrangeCardinal (unitSimplex 2) ξ p)‖ ≤
        chebyshevConstant 2 ^ 2 *
          lebesgueMeshNorm (unitSimplex 2) (lagrangeCardinal (unitSimplex 2) ξ p)
            (simplexChebyshevGrid 2 2 1) := by
  let K := unitSimplex 2
  have hv0 : vec2 0 0 ∈ K := ⟨fun i ↦ by fin_cases i <;> simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hv1 : vec2 1 0 ∈ K := ⟨fun i ↦ by fin_cases i <;> simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hv2 : vec2 1 1 ∈ K := ⟨fun i ↦ by fin_cases i <;> simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  let ξ : Fin 3 → K := ![⟨vec2 0 0, hv0⟩, ⟨vec2 1 0, hv1⟩, ⟨vec2 1 1, hv2⟩]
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
        ext x
        simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_one, ContinuousMap.one_apply, eval_X]
        rw [eval_mvPoly_deg_le_one_simplex hq_deg x.1, Fin.sum_univ_two]; ring
      rw [hq_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hdet : (vandermondeMatrix (fun i ↦ (ξ i).1) p).det = 1 := by
    rw [Matrix.det_fin_three]; simp [vandermondeMatrix_apply, ξ, p]
  have hunit : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det := by
    rw [hdet]; exact isUnit_one
  have hnorming : IsPolyNormingSet 2 1 (unitSimplex 2) (simplexChebyshevGrid 2 2 1)
      (chebyshevConstant 2 ^ 2) :=
    (admissiblePolyMesh_simplexChebyshevGrid (by omega : 2 ≤ 2)).isPolyNormingSet
      (by omega : 1 ≤ 1)
  have hbounds := lebesgueConstant_bounds_lagrange_simplex
    (by omega : 2 ≤ 2) (by omega : 1 ≤ 1) ξ p hp_span hunit
  exact ⟨ξ, p, hp_span, hunit, hnorming, hbounds.1, hbounds.2⟩

/-- Non-degenerate 1D discrete weighted least-squares witness on `unitSimplex 1` (`[0, 1]`) with
`M = 3 > N = 2` nodes `{0, 1/2, 1}` and Simpson weights `(1/6, 2/3, 1/6)` at degree `n = 1`. -/
theorem exists_weightedLeastSquares_simplex_witness :
    ∃ (ξ : Fin 3 → unitSimplex 1) (w : Fin 3 → ℝ) (π : Fin 2 → C(unitSimplex 1, ℝ)),
      (∀ j, 0 < w j) ∧
      Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitSimplex 1) 1 ∧
      (∀ k l : Fin 2, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) ∧
      lebesgueMeshNorm (unitSimplex 1) (weightedLeastSquaresWeights (unitSimplex 1) ξ w π)
          (simplexChebyshevGrid 1 2 1) ≤
        ‖weightedLeastSquaresCLM (unitSimplex 1) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitSimplex 1) ξ w π‖ ≤ chebyshevConstant 2 ^ 1 *
        lebesgueMeshNorm (unitSimplex 1) (weightedLeastSquaresWeights (unitSimplex 1) ξ w π)
          (simplexChebyshevGrid 1 2 1) := by
  let K := unitSimplex 1
  let pt : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → K := fun t ht ↦
    ⟨WithLp.toLp 2 ![t], ⟨fun i ↦ by fin_cases i; exact ht,
      fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩⟩
  let ξ : Fin 3 → K :=
    ![pt 0 ⟨by norm_num, by norm_num⟩, pt (1 / 2) ⟨by norm_num, by norm_num⟩,
      pt 1 ⟨by norm_num, by norm_num⟩]
  let w : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
  let π : Fin 2 → C(K, ℝ) :=
    ![evalOnSet K 1, evalOnSet K (C (Real.sqrt 3) * (C 2 * X 0 - 1))]
  have hπ0 : ∀ x : K, π 0 x = 1 := fun x ↦ by simp [π]
  have hπ1 : ∀ x : K, π 1 x = Real.sqrt 3 * (2 * x.1 0 - 1) := fun x ↦ by simp [π]
  have hw_pos : ∀ j : Fin 3, 0 < w j := fun j ↦ by fin_cases j <;> simp [w]
  have hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
    · rintro _ ⟨k, rfl⟩; fin_cases k
      · exact mem_polyRestrictionSubmodule_iff.mpr ⟨1, by simp, rfl⟩
      · refine mem_polyRestrictionSubmodule_iff.mpr
          ⟨C (Real.sqrt 3) * (C 2 * X 0 - 1), ?_, rfl⟩
        refine (totalDegree_mul _ _).trans ?_
        have hlin : (C 2 * X 0 - 1 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        simpa using hlin
    · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      let c0 := q.coeff 0
      let c1 := q.coeff (Finsupp.single 0 1)
      have hq_eq : evalOnSet K q =
          (c0 + c1 / 2) • π 0 + (c1 / (2 * Real.sqrt 3)) • π 1 := by
        ext x
        simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ0, hπ1]
        rw [eval_mvPoly_deg_le_one_simplex hq_deg x.1, Fin.sum_univ_one]
        change c0 + c1 * x.1 0 = _
        field_simp [hsq3]
        ring
      rw [hq_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  have hπ_orth :
      ∀ k l : Fin 2, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0 := by
    intro k l
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, discreteWeightedInner_apply,
        Fin.sum_univ_three, hπ0, hπ1, ξ, w, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte] <;>
      ring_nf; simp [hsq]
  have hbounds := weightedLeastSquares_bounds_simplex (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 1) ξ w hw_pos π hπ_span hπ_orth
  exact ⟨ξ, w, π, hw_pos, hπ_span, hπ_orth, hbounds.2.1, hbounds.2.2⟩

end Witnesses

end Papers.arxiv_2311_18656

end
