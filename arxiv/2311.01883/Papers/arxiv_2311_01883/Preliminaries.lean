module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.Multiobjective.Domination
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Problem Definition and Preliminaries for Biobjective Robust Optimization

This module formalizes Section 2 of Chlumsky-Harttmann, Schmidt,
and Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`),
covering mixed-integer polyhedral feasible sets, the `(BRO)` problem hypotheses `(BRO-1)–(BRO-3)`,
joint continuity, extremal attainment for quasiconvex objectives on polytopes, matrix polyhedron
presentations, and the domination and ideal-point properties for multiobjective robust counterparts.

## Main declarations

- **Mixed-integer feasible sets and polyhedra**: `Papers.arxiv_2311_01883.intCoords`,
  `Papers.arxiv_2311_01883.broFeasibleSet`, `Papers.arxiv_2311_01883.isClosed_mixedIntPoints`,
  `Papers.arxiv_2311_01883.isCompact_broFeasibleSet`,
  `Papers.arxiv_2311_01883.isCompactPolyhedron_inter_intSlice`,
  `Papers.arxiv_2311_01883.broFeasibleSet_eq_iUnion_isPolytope`,
  `Papers.arxiv_2311_01883.isCompactPolyhedron_iff_exists_matrixPolyhedron`.
- **`(BRO)` assumptions, joint continuity, and extreme-point attainment**:
  `Papers.arxiv_2311_01883.IsBROFiniteObj`, `Papers.arxiv_2311_01883.IsBROPolytopeObj`,
  `Papers.arxiv_2311_01883.IsBRO`,
  `Papers.arxiv_2311_01883.continuousOn_prod_of_isLinearMap_continuousOn`,
  `Papers.arxiv_2311_01883.exists_mem_extremePoints_isMaxOn_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.sSup_image_eq_extremePoints_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.robustObj_apply_eq_extremePoints_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.robustObj_eqOn_extremePoints_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.robustObj_eq_extremePoints_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.IsBROPolytopeObj.isBROFiniteObj_extremePoints`,
  `Papers.arxiv_2311_01883.IsBROPolytopeObj.robustObj_eqOn_extremePoints`.
- **Robust relaxation, domination, ideal-point existence, and concrete witness**:
  `Papers.arxiv_2311_01883.robustObj_le_robustObj_of_subset`,
  `Papers.arxiv_2311_01883.robustObj_le_robustObj_of_subset_of_isCompact`,
  `Papers.arxiv_2311_01883.lem_domProperty_idealPoint_finite`,
  `Papers.arxiv_2311_01883.lem_domProperty_idealPoint_compact`,
  `Papers.arxiv_2311_01883.thm_domProperty_idealPoint`,
  `Papers.arxiv_2311_01883.cor_propertiesForBRO_finite`,
  `Papers.arxiv_2311_01883.cor_propertiesForBRO_polytope`,
  `Papers.arxiv_2311_01883.cor_propertiesForBRO`,
  `Papers.arxiv_2311_01883.exists_eq_robustObj_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_nontrivial_bro_witness`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section `\label{sec:preliminaries}`:

- `\eqref{eq:U'relaxation}`: `Papers.arxiv_2311_01883.robustObj_le_robustObj_of_subset`.
- `\eqref{eq:GrundproblemBRO}` & `(BRO-1)–(BRO-3)`: `Papers.arxiv_2311_01883.intCoords`,
  `Papers.arxiv_2311_01883.broFeasibleSet`, `Papers.arxiv_2311_01883.isCompact_broFeasibleSet`,
  `Papers.arxiv_2311_01883.broFeasibleSet_eq_iUnion_isPolytope`,
  `Papers.arxiv_2311_01883.IsBROFiniteObj`,
  `Papers.arxiv_2311_01883.IsBROPolytopeObj`, `Papers.arxiv_2311_01883.IsBRO`,
  `Papers.arxiv_2311_01883.continuousOn_prod_of_isLinearMap_continuousOn`,
  `Papers.arxiv_2311_01883.exists_eq_robustObj_of_isBRO`.
- `\label{lem:DomProperty-IdealPoint}` (`\eqref{eq:ideal-point-existent}`,
  `\eqref{eq:domination-property}`): `Papers.arxiv_2311_01883.lem_domProperty_idealPoint_finite`,
  `Papers.arxiv_2311_01883.lem_domProperty_idealPoint_compact`.
- `\label{thm:DomProperty-IdealPoint}`: `Papers.arxiv_2311_01883.thm_domProperty_idealPoint`.
- `\label{cor:PropertiesForBRO}`: `Papers.arxiv_2311_01883.cor_propertiesForBRO_finite`,
  `Papers.arxiv_2311_01883.cor_propertiesForBRO_polytope`,
  `Papers.arxiv_2311_01883.cor_propertiesForBRO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Matrix

/-! ### Mixed-integer feasible sets and polyhedral structure -/

section FeasibleSets

/-- The set `{i : Fin n | i.1 < k}` of the first `k` coordinates constrained to be integral
in a mixed-integer problem in `Fin n → ℝ`. -/
def intCoords (n k : ℕ) : Set (Fin n) := {i : Fin n | i.1 < k}

/-- Definitional equality for `Papers.arxiv_2311_01883.intCoords`. -/
theorem intCoords_def (n k : ℕ) : intCoords n k = {i : Fin n | i.1 < k} := rfl

/-- Membership characterization for `Papers.arxiv_2311_01883.intCoords`. -/
@[simp, grind =]
theorem mem_intCoords_iff {n k : ℕ} {i : Fin n} : i ∈ intCoords n k ↔ i.1 < k := Iff.rfl

/-- With `k = 0` integer coordinates, `intCoords n 0` is empty. -/
@[simp]
theorem intCoords_zero (n : ℕ) : intCoords n 0 = ∅ := by
  ext i
  simp

/-- When `n ≤ k`, every coordinate of `Fin n` lies in `intCoords n k`. -/
@[simp]
theorem intCoords_of_le {n k : ℕ} (hk : n ≤ k) : intCoords n k = Set.univ := by
  ext i
  simp [Nat.lt_of_lt_of_le i.2 hk]

/-- The mixed-integer feasible set `P ∩ (ℤ^k × ℝ^{n-k})` in `Fin n → ℝ` formed by intersecting
`P` with `mixedIntPoints (intCoords n k)`. -/
def broFeasibleSet {n : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) : Set (Fin n → ℝ) :=
  P ∩ mixedIntPoints (intCoords n k)

/-- Definitional equality for `Papers.arxiv_2311_01883.broFeasibleSet`. -/
theorem broFeasibleSet_def {n : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) :
    broFeasibleSet P k = P ∩ mixedIntPoints (intCoords n k) := rfl

/-- Membership characterization for `Papers.arxiv_2311_01883.broFeasibleSet`. -/
@[simp, grind =]
theorem mem_broFeasibleSet_iff {n : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ} {x : Fin n → ℝ} :
    x ∈ broFeasibleSet P k ↔
      x ∈ P ∧ ∀ i : Fin n, i.1 < k → ∃ z : ℤ, (z : ℝ) = x i := by
  simp only [broFeasibleSet_def, Set.mem_inter_iff, mem_mixedIntPoints_iff, mem_intCoords_iff]

/-- Every point of `broFeasibleSet P k` belongs to `P`. -/
theorem broFeasibleSet_subset {n : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) :
    broFeasibleSet P k ⊆ P :=
  Set.inter_subset_left

/-- For `k = 0`, `broFeasibleSet P 0` reduces to `P`. -/
@[simp]
theorem broFeasibleSet_zero {n : ℕ} (P : Set (Fin n → ℝ)) : broFeasibleSet P 0 = P := by
  simp [broFeasibleSet_def]

/-- For `n ≤ k`, `broFeasibleSet P k` reduces to `P ∩ intPoints (Fin n)`. -/
@[simp]
theorem broFeasibleSet_of_le {n k : ℕ} (P : Set (Fin n → ℝ)) (hk : n ≤ k) :
    broFeasibleSet P k = P ∩ intPoints (Fin n) := by
  simp [broFeasibleSet_def, hk]

/-- For any coordinate subset `I : Set n`, `mixedIntPoints I` is closed in `n → ℝ`. -/
theorem isClosed_mixedIntPoints {n : Type*} (I : Set n) : IsClosed (mixedIntPoints I) := by
  have heq : mixedIntPoints I =
      ⋂ (i : n) (_ : i ∈ I), (fun x : n → ℝ ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [mem_mixedIntPoints_iff, Set.mem_range]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)

/-- If `P` is compact in `Fin n → ℝ`, then `broFeasibleSet P k` is compact. -/
theorem isCompact_broFeasibleSet {n k : ℕ} {P : Set (Fin n → ℝ)} (hP : IsCompact P) :
    IsCompact (broFeasibleSet P k) := by
  rw [broFeasibleSet_def]
  exact hP.inter_right (isClosed_mixedIntPoints (intCoords n k))

/-- If `P` is a compact convex polyhedron in `Fin n → ℝ`, then `broFeasibleSet P k` is compact. -/
theorem isCompact_broFeasibleSet_of_isCompactPolyhedron {n k : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Convex.IsCompactPolyhedron P) : IsCompact (broFeasibleSet P k) :=
  isCompact_broFeasibleSet hP.isCompact

/-- Intersecting a compact convex polyhedron `P` with an integer slice
`{x : Fin n → ℝ | ∀ i : Fin n, i.1 < k → x i = (z i : ℝ)}` yields a compact convex polyhedron
whenever the intersection is nonempty. -/
theorem isCompactPolyhedron_inter_intSlice {n : ℕ} {P : Set (Fin n → ℝ)} (k : ℕ)
    (z : Fin n → ℤ) (hP : Convex.IsCompactPolyhedron P)
    (hne : (P ∩ {x : Fin n → ℝ | ∀ i : Fin n, i.1 < k → x i = (z i : ℝ)}).Nonempty) :
    Convex.IsCompactPolyhedron
      (P ∩ {x : Fin n → ℝ | ∀ i : Fin n, i.1 < k → x i = (z i : ℝ)}) := by
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, i.1 < k → x i = (z i : ℝ)}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ (i : Fin n) (_ : i.1 < k), {x : Fin n → ℝ | x i = (z i : ℝ)} := by
      ext x
      simp [S]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  have hS_poly : TauCeti.IsConvexPolyhedron S := by
    let g : intCoords n k ⊕ intCoords n k → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) :=
      Sum.elim
        (fun i ↦ (ContinuousLinearMap.proj i.1).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (Fin n → ℝ) (z i.1 : ℝ))
        (fun i ↦ ContinuousAffineMap.const ℝ (Fin n → ℝ) (z i.1 : ℝ) -
          (ContinuousLinearMap.proj i.1).toContinuousAffineMap)
    have hSeq : S = {x : Fin n → ℝ | ∀ j, g j x ≤ 0} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
        ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        ContinuousAffineMap.coe_const, Function.const_apply, sub_nonpos, Subtype.forall,
        mem_intCoords_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).le, fun i hi ↦ (h i hi).ge⟩,
        fun ⟨h₁, h₂⟩ i hi ↦ le_antisymm (h₁ i hi) (h₂ i hi)⟩
    rw [hSeq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact ⟨hne, hP.isCompact.inter_right hS_closed, hP.isConvexPolyhedron.inter hS_poly⟩

/-- Every nonempty mixed-integer feasible set `broFeasibleSet P k` (`k ≤ n`) of a compact convex
polyhedron `P` is a nonempty finite union of nonempty convex polytopes obtained by intersecting
`P` with finitely many integer slice subspaces. -/
theorem broFeasibleSet_eq_iUnion_isPolytope {n k : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hne : (broFeasibleSet P k).Nonempty) :
    ∃ Ps : Finset (Set (Fin n → ℝ)), Ps.Nonempty ∧
      (∀ Q ∈ Ps, Q.Nonempty ∧ Convex.IsPolytope Q) ∧
      broFeasibleSet P k = ⋃ Q ∈ Ps, Q := by
  classical
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hP.isCompact.isBounded
  let N : ℤ := ⌈max R 0⌉
  have hbound : ∀ x ∈ P, ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have habs : |x i| ≤ (N : ℝ) :=
      (norm_le_pi_norm x i).trans (hnorm.trans ((le_max_left R 0).trans (Int.le_ceil _)))
    exact abs_le.mp habs
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-N) N
  let slice : (Fin k → ℤ) → Set (Fin n → ℝ) := fun z ↦
    P ∩ {x : Fin n → ℝ | ∀ i : Fin n, i.1 < k →
      x i = ((if hi : i.1 < k then z ⟨i.1, hi⟩ else 0 : ℤ) : ℝ)}
  let Ps : Finset (Set (Fin n → ℝ)) := (box.image slice).filter Set.Nonempty
  have hmem_box : ∀ x ∈ broFeasibleSet P k, ∃ z ∈ box, x ∈ slice z := by
    intro x hx
    rw [mem_broFeasibleSet_iff] at hx
    have hcoord : ∀ j : Fin k, ∃ zj : ℤ, (zj : ℝ) = x (Fin.castLE hk j) := fun j ↦
      hx.2 (Fin.castLE hk j) j.2
    choose z hz using hcoord
    refine ⟨z, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_, hx.1, fun i hi ↦ ?_⟩
    · have hb := hbound x hx.1 (Fin.castLE hk j)
      rw [← hz j] at hb
      exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    · simp only [hi, ↓reduceDIte]
      have hcast : Fin.castLE hk ⟨i.1, hi⟩ = i := Fin.ext rfl
      simpa [hcast] using (hz ⟨i.1, hi⟩).symm
  refine ⟨Ps, ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨z₀, hz₀, hx₀s⟩ := hmem_box x₀ hx₀
    exact ⟨slice z₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem slice hz₀, ⟨x₀, hx₀s⟩⟩⟩
  · intro Q hQ
    obtain ⟨hQ_img, hQ_ne⟩ := Finset.mem_filter.mp hQ
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hQ_img
    let zExt : Fin n → ℤ := fun i ↦ if hi : i.1 < k then z ⟨i.1, hi⟩ else 0
    have hcp : Convex.IsCompactPolyhedron (slice z) :=
      isCompactPolyhedron_inter_intSlice k zExt hP hQ_ne
    exact Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨z, hz, hxs⟩ := hmem_box x hx
      exact ⟨slice z, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem slice hz, ⟨x, hxs⟩⟩, hxs⟩
    · rintro ⟨Q, hQ, hxQ⟩
      obtain ⟨hQ_img, -⟩ := Finset.mem_filter.mp hQ
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hQ_img
      rw [mem_broFeasibleSet_iff]
      refine ⟨hxQ.1, fun i hi ↦ ?_⟩
      exact ⟨if h' : i.1 < k then z ⟨i.1, h'⟩ else 0, (hxQ.2 i hi).symm⟩

/-- Equivalence between `Convex.IsCompactPolyhedron P` in `Fin n → ℝ` and nonempty bounded
matrix half-space presentations `Matrix.matrixPolyhedron A b`. -/
theorem isCompactPolyhedron_iff_exists_matrixPolyhedron {n : ℕ} {P : Set (Fin n → ℝ)} :
    Convex.IsCompactPolyhedron P ↔
      P.Nonempty ∧ Bornology.IsBounded P ∧
        ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ),
          P = Matrix.matrixPolyhedron A b := by
  constructor
  · intro hP
    obtain ⟨hne, -, r, l, c, hPeq⟩ := Convex.isCompactPolyhedron_iff_exists_halfspace.mp hP
    refine ⟨hne, hP.isCompact.isBounded, r,
      Matrix.of (fun i j ↦ l i (Pi.single j (1 : ℝ))), c, ?_⟩
    rw [hPeq]
    ext x
    simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff,
      Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine forall_congr' fun i ↦ ?_
    have hval : l i x = ∑ j : Fin n, l i (Pi.single j (1 : ℝ)) * x j := by
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hval]
  · rintro ⟨hne, hbdd, r, A, b, rfl⟩
    have hcomp : IsCompact (Matrix.matrixPolyhedron A b) :=
      Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_matrixPolyhedron A b) hbdd
    let l : Fin r → StrongDual ℝ (Fin n → ℝ) := fun i ↦
      ∑ j : Fin n, A i j • ContinuousLinearMap.proj j
    have heq : Matrix.matrixPolyhedron A b = ⋂ i : Fin r, (l i).supportingHalfspace (b i) := by
      ext x
      simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
        Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff, l,
        FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Convex.isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcomp, r, l, b, heq⟩

end FeasibleSets

/-! ### `(BRO)` objective regularity, joint continuity, and extremal attainment -/

section BROAssumptions

/-- Objective regularity `(BRO-3)` for finite uncertainty sets `U`: for each `ξ ∈ U`, `f · ξ i`
is `ℝ`-linear in `x`, and for each `x ∈ X`, `f x · i` is continuous on `U`. -/
def IsBROFiniteObj {n m : ℕ} (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) : Prop :=
  (∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
    ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U

/-- Definitional equality for `Papers.arxiv_2311_01883.IsBROFiniteObj`. -/
theorem isBROFiniteObj_def {n m : ℕ} (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) :
    IsBROFiniteObj X U f =
      ((∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
        ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsBROFiniteObj`. -/
@[simp, grind =]
theorem isBROFiniteObj_iff {n m : ℕ} {X : Set (Fin n → ℝ)} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} :
    IsBROFiniteObj X U f ↔
      (∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
        ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U := Iff.rfl

/-- Objective regularity `(BRO-3)` for polytopal uncertainty sets `U`: for each `ξ ∈ U`, `f · ξ i`
is `ℝ`-linear in `x`, and for each `x ∈ X`, `f x · i` is quasiconvex and continuous on
`convexHull ℝ U`. -/
def IsBROPolytopeObj {n m : ℕ} (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) : Prop :=
  (∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
    ∀ x ∈ X, ∀ i,
      QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) ∧
        ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsBROPolytopeObj`. -/
theorem isBROPolytopeObj_def {n m : ℕ} (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) :
    IsBROPolytopeObj X U f =
      ((∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
        ∀ x ∈ X, ∀ i,
          QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) ∧
            ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U)) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsBROPolytopeObj`. -/
@[simp, grind =]
theorem isBROPolytopeObj_iff {n m : ℕ} {X : Set (Fin n → ℝ)} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} :
    IsBROPolytopeObj X U f ↔
      (∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i)) ∧
        ∀ x ∈ X, ∀ i,
          QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) ∧
            ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) := Iff.rfl

/-- Polytope objective regularity implies finite objective regularity by restricting continuity
from `convexHull ℝ U` to `U`. -/
theorem IsBROPolytopeObj.isBROFiniteObj {n m : ℕ} {X : Set (Fin n → ℝ)} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBROPolytopeObj X U f) :
    IsBROFiniteObj X U f :=
  ⟨h.1, fun x hx i ↦ (h.2 x hx i).2.mono (subset_convexHull ℝ U)⟩

/-- When `U` is convex, `IsBROPolytopeObj` yields `QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)` for
every `x ∈ X` and `i : Fin 2`. -/
theorem IsBROPolytopeObj.quasiconvexOn_of_convex {n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (h : IsBROPolytopeObj X U f) (hU : Convex ℝ U) {x : Fin n → ℝ} (hx : x ∈ X) (i : Fin 2) :
    QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i) := by
  simpa only [hU.convexHull_eq] using (h.2 x hx i).1

/-- Full standing assumptions `(BRO-1)–(BRO-3)` for the biobjective mixed-integer linear robust
optimization problem `BRO(U)` with feasible set `broFeasibleSet P k` and nonempty finite or
polytopal uncertainty set `U`. -/
def IsBRO {n m : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) : Prop :=
  Convex.IsCompactPolyhedron P ∧ k ≤ n ∧ (broFeasibleSet P k).Nonempty ∧
    ((U.Finite ∧ U.Nonempty ∧ IsBROFiniteObj (broFeasibleSet P k) U f) ∨
      (Convex.IsCompactPolyhedron U ∧ IsBROPolytopeObj (broFeasibleSet P k) U f))

/-- Definitional equality for `Papers.arxiv_2311_01883.IsBRO`. -/
theorem isBRO_def {n m : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) :
    IsBRO P k U f =
      (Convex.IsCompactPolyhedron P ∧ k ≤ n ∧ (broFeasibleSet P k).Nonempty ∧
        ((U.Finite ∧ U.Nonempty ∧ IsBROFiniteObj (broFeasibleSet P k) U f) ∨
          (Convex.IsCompactPolyhedron U ∧ IsBROPolytopeObj (broFeasibleSet P k) U f))) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsBRO`. -/
@[simp, grind =]
theorem isBRO_iff {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} :
    IsBRO P k U f ↔
      Convex.IsCompactPolyhedron P ∧ k ≤ n ∧ (broFeasibleSet P k).Nonempty ∧
        ((U.Finite ∧ U.Nonempty ∧ IsBROFiniteObj (broFeasibleSet P k) U f) ∨
          (Convex.IsCompactPolyhedron U ∧ IsBROPolytopeObj (broFeasibleSet P k) U f)) := Iff.rfl

/-- Under `IsBRO P k U f`, the feasible set `broFeasibleSet P k` is compact. -/
theorem IsBRO.isCompact_feasible {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBRO P k U f) :
    IsCompact (broFeasibleSet P k) :=
  isCompact_broFeasibleSet h.1.isCompact

/-- Under `IsBRO P k U f`, the feasible set `broFeasibleSet P k` is nonempty. -/
theorem IsBRO.feasible_nonempty {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBRO P k U f) :
    (broFeasibleSet P k).Nonempty :=
  h.2.2.1

/-- Under `IsBRO P k U f`, the uncertainty set `U` is compact. -/
theorem IsBRO.isCompact_U {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBRO P k U f) :
    IsCompact U := by
  rcases h.2.2.2 with ⟨hfin, -⟩ | ⟨hU, -⟩
  · exact hfin.isCompact
  · exact hU.isCompact

/-- Under `IsBRO P k U f`, the uncertainty set `U` is nonempty. -/
theorem IsBRO.nonempty_U {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBRO P k U f) :
    U.Nonempty := by
  rcases h.2.2.2 with ⟨-, hne, -⟩ | ⟨hU, -⟩
  · exact hne
  · exact hU.nonempty

/-- Under `IsBRO P k U f`, the finite-regime objective regularity holds on `broFeasibleSet P k`
and `U`. -/
theorem IsBRO.isBROFiniteObj {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} (h : IsBRO P k U f) :
    IsBROFiniteObj (broFeasibleSet P k) U f := by
  rcases h.2.2.2 with ⟨-, -, hf⟩ | ⟨-, hf⟩
  · exact hf
  · exact hf.isBROFiniteObj

/-- Joint continuity on `X ×ˢ U` from `ℝ`-linearity in `x` (for each `ξ ∈ U`) and continuity
in `ξ` on `U` (for each `x ∈ X`), proved by expanding `x ∈ X` in a finite basis of
`Submodule.span ℝ X` chosen from elements of `X`. -/
theorem continuousOn_prod_of_isLinearMap_continuousOn {n m : ℕ} {ι : Type*}
    {X : Set (Fin n → ℝ)} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ι → ℝ}
    (hlin : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i))
    (hcont : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2) (X ×ˢ U) := by
  classical
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ X
  obtain ⟨b, hb_sub, hb_span, hli⟩ := exists_linearIndependent ℝ X
  have hfin_b : Finite b := hli.finite
  let instFintype_b : Fintype b := Fintype.ofFinite b
  have hspan_eq : Submodule.span ℝ (Set.range ((↑) : b → Fin n → ℝ)) = V := by
    rw [Subtype.range_coe_subtype]
    exact hb_span
  let B : Module.Basis b ℝ V :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ V hspan_eq)
  have hB_coe (j : b) : ((B j : V) : Fin n → ℝ) = j.1 := by
    simp [B, Module.Basis.span_apply]
  let toV : X → V := fun x ↦ ⟨x.1, Submodule.subset_span x.2⟩
  have htoV_cont : Continuous toV := Continuous.subtype_mk continuous_subtype_val _
  have hequiv_cont : Continuous B.equivFun := continuous_equivFun_basis B
  let coord : b → X → ℝ := fun j x ↦ B.equivFun (toV x) j
  have hcoord_cont (j : b) : Continuous (coord j) :=
    (continuous_apply j).comp (hequiv_cont.comp htoV_cont)
  have hx_eq (x : X) : x.1 = ∑ j : b, coord j x • (j : Fin n → ℝ) := by
    have hsum : (toV x : V) = ∑ j : b, B.equivFun (toV x) j • B j := (B.sum_equivFun (toV x)).symm
    have hval := congrArg (Subtype.val : V → Fin n → ℝ) hsum
    simpa only [Submodule.coe_sum, SetLike.val_smul, hB_coe] using hval
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have hprod_cont : Continuous (fun q : X × U ↦ f q.1.1 q.2.1 i) := by
    have hformula : (fun q : X × U ↦ f q.1.1 q.2.1 i) =
        fun q : X × U ↦ ∑ j : b, coord j q.1 * f j.1 q.2.1 i := by
      funext q
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (hlin q.2.1 q.2.2 i).mk'
      have hLx (x : Fin n → ℝ) : L x = f x q.2.1 i := rfl
      calc
        f q.1.1 q.2.1 i = L q.1.1 := (hLx q.1.1).symm
        _ = L (∑ j : b, coord j q.1 • (j : Fin n → ℝ)) := by rw [hx_eq q.1]
        _ = ∑ j : b, coord j q.1 * f j.1 q.2.1 i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, hLx]
    rw [hformula]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hj_cont : Continuous (fun q : X × U ↦ f j.1 q.2.1 i) :=
      (continuousOn_iff_continuous_domRestrict.mp (hcont j.1 (hb_sub j.2) i)).comp continuous_snd
    exact ((hcoord_cont j).comp continuous_fst).mul hj_cont
  let split : ↥(X ×ˢ U) → X × U := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  have hsplit_cont : Continuous split :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  exact hprod_cont.comp hsplit_cont

/-- Every quasiconvex real-valued function on a nonempty convex polytope attains its maximum
on the polytope at an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_of_quasiconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {g : E → ℝ} (hU : Convex.IsCompactPolyhedron U) (hqc : QuasiconvexOn ℝ U g) :
    ∃ ξ ∈ U.extremePoints ℝ, IsMaxOn g U ξ := by
  classical
  obtain ⟨hne, hpoly⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU
  have hfin : (U.extremePoints ℝ).Finite := hpoly.extremePoints_finite
  have hext_ne : (U.extremePoints ℝ).Nonempty := hpoly.isCompact.extremePoints_nonempty hne
  obtain ⟨ξ, hξ_mem, hξ_max⟩ :=
    hfin.toFinset.exists_max_image g (hfin.toFinset_nonempty.mpr hext_ne)
  have hξ_ext : ξ ∈ U.extremePoints ℝ := hfin.mem_toFinset.mp hξ_mem
  refine ⟨ξ, hξ_ext, ?_⟩
  have hsub : U ⊆ {η ∈ U | g η ≤ g ξ} := by
    conv_lhs => rw [hpoly.convexHull_extremePoints]
    refine convexHull_min (fun η hη ↦ ?_) (hqc (g ξ))
    exact ⟨extremePoints_subset hη, hξ_max η (hfin.mem_toFinset.mpr hη)⟩
  exact fun η hη ↦ (hsub hη).2

/-- For a quasiconvex function on a compact convex polyhedron `U`, the supremum of `g` over `U`
equals the supremum of `g` over the extreme points of `U`. -/
theorem sSup_image_eq_extremePoints_of_quasiconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {g : E → ℝ} (hU : Convex.IsCompactPolyhedron U) (hqc : QuasiconvexOn ℝ U g) :
    sSup (g '' U) = sSup (g '' (U.extremePoints ℝ)) := by
  obtain ⟨ξ, hξ_ext, hmax⟩ := exists_mem_extremePoints_isMaxOn_of_quasiconvexOn hU hqc
  have hgreat_U : IsGreatest (g '' U) (g ξ) :=
    ⟨⟨ξ, extremePoints_subset hξ_ext, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
  have hgreat_ext : IsGreatest (g '' (U.extremePoints ℝ)) (g ξ) :=
    ⟨⟨ξ, hξ_ext, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax (extremePoints_subset hη)⟩
  exact hgreat_U.csSup_eq.trans hgreat_ext.csSup_eq.symm

/-- Coordinatewise extreme-point reduction of `robustObj` on a compact convex polyhedron `U`
when `ξ ↦ f x ξ i` is quasiconvex on `U`. -/
theorem robustObj_apply_eq_extremePoints_of_quasiconvexOn {U_dec E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : U_dec → E → ι → ℝ} {U : Set E} (hU : Convex.IsCompactPolyhedron U)
    {x : U_dec} {i : ι} (hqc : QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)) :
    robustObj f U x i = robustObj f (U.extremePoints ℝ) x i := by
  simp only [robustObj_apply]
  exact sSup_image_eq_extremePoints_of_quasiconvexOn hU hqc

/-- Extreme-point reduction of `robustObj` on a feasible set `X` for a compact convex polyhedron
`U` when every `ξ ↦ f x ξ i` (`x ∈ X`) is quasiconvex on `U`. -/
theorem robustObj_eqOn_extremePoints_of_quasiconvexOn {U_dec E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : U_dec → E → ι → ℝ} {X : Set U_dec} {U : Set E} (hU : Convex.IsCompactPolyhedron U)
    (hqc : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)) :
    Set.EqOn (robustObj f U) (robustObj f (U.extremePoints ℝ)) X :=
  fun x hx ↦ funext fun i ↦ robustObj_apply_eq_extremePoints_of_quasiconvexOn hU (hqc x hx i)

/-- Global extreme-point reduction `robustObj f U = robustObj f (U.extremePoints ℝ)` when `U` is
a compact convex polyhedron and `ξ ↦ f x ξ i` is quasiconvex on `U` for all `x` and `i`. -/
theorem robustObj_eq_extremePoints_of_quasiconvexOn {U_dec E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : U_dec → E → ι → ℝ} {U : Set E} (hU : Convex.IsCompactPolyhedron U)
    (hqc : ∀ x i, QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)) :
    robustObj f U = robustObj f (U.extremePoints ℝ) :=
  funext fun x ↦ funext fun i ↦ robustObj_apply_eq_extremePoints_of_quasiconvexOn hU (hqc x i)

/-- Under `IsBROPolytopeObj X U f`, restricting `U` to its extreme points `U.extremePoints ℝ`
satisfies `IsBROFiniteObj X (U.extremePoints ℝ) f`. -/
theorem IsBROPolytopeObj.isBROFiniteObj_extremePoints {n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hf : IsBROPolytopeObj X U f) :
    IsBROFiniteObj X (U.extremePoints ℝ) f :=
  ⟨fun ξ hξ i ↦ hf.1 ξ (extremePoints_subset hξ) i,
    fun x hx i ↦ hf.isBROFiniteObj.2 x hx i |>.mono extremePoints_subset⟩

/-- For a compact convex polyhedron `U` and `IsBROPolytopeObj X U f`, the robust objective
`robustObj f U` agrees with `robustObj f (U.extremePoints ℝ)` on `X`. -/
theorem IsBROPolytopeObj.robustObj_eqOn_extremePoints {n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU : Convex.IsCompactPolyhedron U) (hf : IsBROPolytopeObj X U f) :
    Set.EqOn (robustObj f U) (robustObj f (U.extremePoints ℝ)) X :=
  robustObj_eqOn_extremePoints_of_quasiconvexOn hU fun _ hx i ↦
    hf.quasiconvexOn_of_convex hU.convex hx i

end BROAssumptions

/-! ### Relaxation monotonicity, domination, and ideal-point properties -/

section DominationAndIdeal

/-- Monotonicity of the robust counterpart objective under uncertainty-set inclusion: for
nonempty `U' ⊆ U` with `f x · i` bounded above on `U` for every `i`, `f^{U'}(x) ≤ f^{U}(x)`. -/
theorem robustObj_le_robustObj_of_subset {U_dec Ξ ι : Type*} {f : U_dec → Ξ → ι → ℝ}
    {U' U : Set Ξ} {x : U_dec} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hbdd : ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U)) :
    robustObj f U' x ≤ robustObj f U x :=
  robustObj_vec_le_of_subset hsub hU' hbdd

/-- Monotonicity of `robustObj` under `U' ⊆ U` when `U'` is nonempty, `U` is compact, and
`f x · i` is continuous on `U`. -/
theorem robustObj_le_robustObj_of_subset_of_isCompact {U_dec Ξ ι : Type*} [TopologicalSpace Ξ]
    {f : U_dec → Ξ → ι → ℝ} {U' U : Set Ξ} {x : U_dec} (hsub : U' ⊆ U) (hU' : U'.Nonempty)
    (hU_comp : IsCompact U) (hcont : ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U) :
    robustObj f U' x ≤ robustObj f U x :=
  robustObj_le_robustObj_of_subset hsub hU' fun i ↦ hU_comp.bddAbove_image (hcont i)

/-- Finite deterministic multiobjective problems on nonempty finite feasible sets satisfy both
`HasDominationProperty` and `HasIdealPoint`. -/
theorem lem_domProperty_idealPoint_finite {U_dec ι : Type*} [Finite ι]
    {X : Set U_dec} {g : U_dec → ι → ℝ} (hX_ne : X.Nonempty) (hX_fin : X.Finite) :
    HasDominationProperty X g ∧ HasIdealPoint X g :=
  ⟨hasDominationProperty_of_finite hX_fin, hasIdealPoint_of_finite hX_ne hX_fin⟩

/-- Compact-continuous deterministic multiobjective problems on nonempty compact feasible sets
satisfy both `HasDominationProperty` and `HasIdealPoint`. -/
theorem lem_domProperty_idealPoint_compact {U_dec ι : Type*} [TopologicalSpace U_dec] [Finite ι]
    {X : Set U_dec} {g : U_dec → ι → ℝ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hg : ContinuousOn g X) :
    HasDominationProperty X g ∧ HasIdealPoint X g :=
  ⟨hasDominationProperty_of_isCompact hX_comp hg,
    hasIdealPoint_of_isCompact hX_ne hX_comp fun i ↦ (continuous_apply i).comp_continuousOn hg⟩

/-- All four finite/compact regimes for `HasDominationProperty` and `HasIdealPoint` of the
point-based minmax robust counterpart `robustObj f U`:
(i) `X`, `U` compact and `f` jointly continuous on `X ×ˢ U`;
(ii) `X` finite, `U` compact, and `f x ·` continuous on `U` for all `x ∈ X`;
(iii) `U` finite, `X` compact, and `f · ξ` continuous on `X` for all `ξ ∈ U`;
(iv) `X` and `U` both finite. -/
theorem thm_domProperty_idealPoint {U_dec Ξ ι : Type*}
    [TopologicalSpace U_dec] [TopologicalSpace Ξ] [Finite ι]
    {f : U_dec → Ξ → ι → ℝ} {X : Set U_dec} {U : Set Ξ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty)
    (hreg :
      (IsCompact X ∧ IsCompact U ∧ ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U)) ∨
      (X.Finite ∧ IsCompact U ∧ ∀ x ∈ X, ContinuousOn (fun ξ ↦ f x ξ) U) ∨
      (U.Finite ∧ IsCompact X ∧ ∀ ξ ∈ U, ContinuousOn (fun x ↦ f x ξ) X) ∨
      (X.Finite ∧ U.Finite)) :
    HasDominationProperty X (robustObj f U) ∧ HasIdealPoint X (robustObj f U) := by
  rcases hreg with ⟨hXc, hUc, hf⟩ | ⟨hXf, hUc, hf⟩ | ⟨hUf, hXc, hf⟩ | ⟨hXf, hUf⟩
  · exact ⟨hasDominationProperty_robustObj_of_isCompact_isCompact hXc hU_ne hUc hf,
      hasIdealPoint_robustObj_of_isCompact_isCompact hX_ne hXc hU_ne hUc hf⟩
  · exact ⟨(hasDominationProperty_robustObj_of_finite_isCompact hXf hU_ne hUc hf).1,
      (hasIdealPoint_robustObj_of_finite_isCompact hX_ne hXf hU_ne hUc hf).1⟩
  · exact ⟨hasDominationProperty_robustObj_of_isCompact_finite hXc hUf hU_ne hf,
      hasIdealPoint_robustObj_of_isCompact_finite hX_ne hXc hUf hU_ne hf⟩
  · exact ⟨(hasDominationProperty_robustObj_of_finite_finite hXf hUf hU_ne).1,
      (hasIdealPoint_robustObj_of_finite_finite hX_ne hXf hUf hU_ne).1⟩

/-- Every `(BRO)` instance with a nonempty finite uncertainty set `U` satisfies both
`HasDominationProperty` and `HasIdealPoint`, proved directly from `isCompact_broFeasibleSet` and
`continuousOn_prod_of_isLinearMap_continuousOn`. -/
theorem cor_propertiesForBRO_finite {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k) U f) :
    HasDominationProperty (broFeasibleSet P k) (robustObj f U) ∧
      HasIdealPoint (broFeasibleSet P k) (robustObj f U) := by
  have hX_comp : IsCompact (broFeasibleSet P k) := isCompact_broFeasibleSet hP.isCompact
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hf.1 hf.2
  exact thm_domProperty_idealPoint hX_ne hU_ne (Or.inl ⟨hX_comp, hU_fin.isCompact, hjoint⟩)

/-- Every `(BRO)` instance with a polytopal uncertainty set `U` satisfies both
`HasDominationProperty` and `HasIdealPoint`, proved directly from `isCompact_broFeasibleSet` and
`continuousOn_prod_of_isLinearMap_continuousOn`. -/
theorem cor_propertiesForBRO_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU : Convex.IsCompactPolyhedron U)
    (hf : IsBROPolytopeObj (broFeasibleSet P k) U f) :
    HasDominationProperty (broFeasibleSet P k) (robustObj f U) ∧
      HasIdealPoint (broFeasibleSet P k) (robustObj f U) := by
  have hX_comp : IsCompact (broFeasibleSet P k) := isCompact_broFeasibleSet hP.isCompact
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hf.1 hf.isBROFiniteObj.2
  exact thm_domProperty_idealPoint hX_ne hU.nonempty (Or.inl ⟨hX_comp, hU.isCompact, hjoint⟩)

/-- Every `(BRO)` problem satisfying `(BRO-1)–(BRO-3)` (with either finite or polytopal `U`)
satisfies both `HasDominationProperty` and `HasIdealPoint`. -/
theorem cor_propertiesForBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k U f) :
    HasDominationProperty (broFeasibleSet P k) (robustObj f U) ∧
      HasIdealPoint (broFeasibleSet P k) (robustObj f U) := by
  rcases hbro with ⟨hP, -, hX_ne, ⟨hU_fin, hU_ne, hf⟩ | ⟨hU, hf⟩⟩
  · exact cor_propertiesForBRO_finite hP hX_ne hU_fin hU_ne hf
  · exact cor_propertiesForBRO_polytope hP hX_ne hU hf

/-- Under `IsBRO P k U f`, the supremum defining `robustObj f U x i` is attained at some scenario
`ξ ∈ U` for every `x ∈ broFeasibleSet P k` and `i : Fin 2`. -/
theorem exists_eq_robustObj_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k U f) {x : Fin n → ℝ} (hx : x ∈ broFeasibleSet P k) (i : Fin 2) :
    ∃ ξ ∈ U, f x ξ i = robustObj f U x i := by
  have hcont : ContinuousOn (fun ξ ↦ f x ξ) U := by
    rw [continuousOn_pi]
    exact fun j ↦ hbro.isBROFiniteObj.2 x hx j
  exact exists_eq_robustObj_of_isCompact hbro.nonempty_U hbro.isCompact_U hcont i

end DominationAndIdeal

/-! ### Non-degenerate mixed-integer bilinear `(BRO)` witness -/

section Witness

private lemma isCompactPolyhedron_pi_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hcomp : IsCompact (Set.Icc a b) := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let A : Matrix (Fin (n + n)) (Fin n) ℝ := Matrix.of fun r j ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr i => if i = j then -1 else 0
  let rhs : Fin (n + n) → ℝ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => b i
    | Sum.inr i => -a i
  have heq : Set.Icc a b = Matrix.matrixPolyhedron A rhs := by
    ext x
    simp only [Set.mem_Icc, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
      dotProduct]
    constructor
    · intro ⟨hax, hxb⟩ r
      dsimp only [A, rhs, Matrix.of_apply]
      cases hr : finSumFinEquiv.symm r with
      | inl i =>
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hxb i
      | inr i =>
        simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, neg_le_neg_iff]
        exact hax i
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (finSumFinEquiv (Sum.inr i))
        simp only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_le_neg_iff] at hi
        exact hi
      · have hi := h (finSumFinEquiv (Sum.inl i))
        simp only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
        exact hi
  exact isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr
    ⟨hne, hcomp.isBounded, n + n, A, rhs, heq⟩

/-- Concrete non-degenerate mixed-integer bilinear `(BRO)` witness in `Fin 2 → ℝ`:
with `n = 2`, `m = 2`, `k = 1`, `P = [1, 3] × [1, 3]`, `U = [-1, 1]^2`, and bilinear objectives
`f(x, ξ)_i = ξᵀ M_i x` for linearly independent matrices `M 0, M 1`, `(BRO-1)–(BRO-3)` hold
simultaneously, `broFeasibleSet P 1` strictly separates mixed-integer points from `P`, and
`cor_propertiesForBRO` yields both `HasDominationProperty` and `HasIdealPoint`. -/
theorem exists_nontrivial_bro_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ))
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ξ i ↦ ξ ⬝ᵥ (M i *ᵥ x)
      P = Set.Icc (fun _ ↦ (1 : ℝ)) (fun _ ↦ (3 : ℝ)) ∧
      U = Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      LinearIndependent ℝ M ∧
      (![(1 : ℝ), 3 / 2] ∈ broFeasibleSet P 1) ∧
      (![(3 / 2 : ℝ), 1] ∈ P \ broFeasibleSet P 1) ∧
      IsBRO P 1 U f ∧
      HasDominationProperty (broFeasibleSet P 1) (robustObj f U) ∧
      HasIdealPoint (broFeasibleSet P 1) (robustObj f U) := by
  let P : Set (Fin 2 → ℝ) := Set.Icc (fun _ ↦ (1 : ℝ)) (fun _ ↦ (3 : ℝ))
  let U : Set (Fin 2 → ℝ) := Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    if i = 0 then Matrix.of fun r c : Fin 2 ↦ if r = c then (1 : ℝ) else 0
    else Matrix.of fun r c : Fin 2 ↦
      if r = 0 ∧ c = 1 then (1 : ℝ) else if r = 1 ∧ c = 0 then (-1 : ℝ) else 0
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ξ i ↦ ξ ⬝ᵥ (M i *ᵥ x)
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_pi_Icc fun _ ↦ by norm_num
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_pi_Icc fun _ ↦ by norm_num
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have hc0 : c 0 = 0 := by simpa [M] using h00
    have hc1 : c 1 = 0 := by simpa [M] using h01
    fin_cases i
    · exact hc0
    · exact hc1
  have hmem_mix : ![(1 : ℝ), 3 / 2] ∈ broFeasibleSet P 1 := by
    rw [mem_broFeasibleSet_iff]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i hi ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact ⟨1, by norm_num⟩
  have hnot_mix : ![(3 / 2 : ℝ), 1] ∈ P \ broFeasibleSet P 1 := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun h ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · rw [mem_broFeasibleSet_iff] at h
      obtain ⟨z, hz⟩ := h.2 0 (by decide)
      have hz' : (z : ℝ) = 3 / 2 := by simpa using hz
      have h2z : ((2 * z : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by push_cast; linarith
      have hz2 : 2 * z = 3 := Int.cast_injective h2z
      omega
  have hlin_f : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i) := fun ξ _ i ↦
    { map_add := fun x y ↦ by dsimp [f]; rw [Matrix.mulVec_add, dotProduct_add]
      map_smul := fun c x ↦ by dsimp [f]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  have hqc_f : ∀ x ∈ broFeasibleSet P 1, ∀ i,
      QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
    intro x _ i
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ U, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : f x (a • ξ₁ + b • ξ₂) i = a * f x ξ₁ i + b * f x ξ₂ i := by
      dsimp [f]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [haff]
    calc
      a * f x ξ₁ i + b * f x ξ₂ i
          ≤ a * max (f x ξ₁ i) (f x ξ₂ i) + b * max (f x ξ₁ i) (f x ξ₂ i) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (f x ξ₁ i) (f x ξ₂ i) := (add_mul a b _).symm
      _ = max (f x ξ₁ i) (f x ξ₂ i) := by rw [hab, one_mul]
  have hcont_f : ∀ x ∈ broFeasibleSet P 1, ∀ i,
      ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) := fun x _ i ↦ by
    have hcont : Continuous (fun ξ : Fin 2 → ℝ ↦ f x ξ i) := by
      change Continuous fun ξ : Fin 2 → ℝ ↦ ∑ j : Fin 2, ξ j * (M i *ᵥ x) j
      fun_prop
    exact hcont.continuousOn
  have hbro : IsBRO P 1 U f := by
    rw [isBRO_iff]
    exact ⟨hP, by omega, ⟨![1, 3 / 2], hmem_mix⟩,
      Or.inr ⟨hU, isBROPolytopeObj_iff.mpr ⟨hlin_f, fun x hx i ↦ ⟨hqc_f x hx i, hcont_f x hx i⟩⟩⟩⟩
  obtain ⟨hdom, hideal⟩ := cor_propertiesForBRO hbro
  exact ⟨P, U, M, rfl, rfl, hli, hmem_mix, hnot_mix, hbro, hdom, hideal⟩

end Witness

end Papers.arxiv_2311_01883
