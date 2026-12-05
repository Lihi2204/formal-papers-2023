module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.GramMatrix
public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.Realization
public import Papers.arxiv_2309_02457.Combinatorics
public import Papers.arxiv_2309_02457.PentagonHessian
public import Papers.arxiv_2309_02457.Section2Admissible
public import Papers.arxiv_2309_02457.Section2Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Thurston's Sphere Packing Metrics, Curvatures, and Energy Functionals

This module bridges the single-tetrahedron hyperbolic geometry and algebraic admissibility theory
to global generalized Thurston's sphere packing metrics on ideally triangulated compact
$3$-manifolds with boundary `IdealTriangulation3 V`. It formalizes Definitions 1.1, 1.2, and 1.4,
Remark 1.5, the geometric bridge for Proposition 2.1 and Lemma 2.2 (including the ultraparallel
counterexample), and the Section 3 energy functionals $G$ and $\widetilde{G}$ together with their
tetrahedral co-volume rewrite. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.tetraEdgeLengths`, `Papers.arxiv_2309_02457.prop_2_1_luo_yang`,
  `Papers.arxiv_2309_02457.gramNegDet_tetraEdgeLengths`,
  `Papers.arxiv_2309_02457.lemma_2_2_nondegenerate`,
  `Papers.arxiv_2309_02457.lemma_2_2_realizable_iff`,
  `Papers.arxiv_2309_02457.mem_tetraGeometricSpace_iff_lengthSpace`,
  `Papers.arxiv_2309_02457.erratum_lemma_2_2_counterexample`: Section 2 geometric bridge between
  sphere-packing edge lengths, `HyperidealTetrahedron.lengthSpace`, and `polyQ2`.
- `Papers.arxiv_2309_02457.IsHalfPiWeight`, `Papers.arxiv_2309_02457.IsArccosOneThirdWeight`,
  `Papers.arxiv_2309_02457.tetraWeight`, `Papers.arxiv_2309_02457.tetraRadii`,
  `Papers.arxiv_2309_02457.tetraLengths`, `Papers.arxiv_2309_02457.IsSpherePackingMetric`,
  `Papers.arxiv_2309_02457.admissibleSpace`,
  `Papers.arxiv_2309_02457.mem_admissibleSpace_iff_forall_tetra`,
  `Papers.arxiv_2309_02457.isOpen_admissibleSpace`,
  `Papers.arxiv_2309_02457.const_one_mem_admissibleSpace`,
  `Papers.arxiv_2309_02457.nonempty_admissibleSpace`: global sphere packing metrics and
  admissible space on `IdealTriangulation3 V` (Definition 1.1).
- `Papers.arxiv_2309_02457.edgeLength`, `Papers.arxiv_2309_02457.tetraDihedralAngle`,
  `Papers.arxiv_2309_02457.tetraVolume`, `Papers.arxiv_2309_02457.ricciCurvature`,
  `Papers.arxiv_2309_02457.vertexCoshTheta`, `Papers.arxiv_2309_02457.scalarCurvature`,
  `Papers.arxiv_2309_02457.vertexBoundaryArea`,
  `Papers.arxiv_2309_02457.vertexBoundaryArea_pos`,
  `Papers.arxiv_2309_02457.scalarCurvature_eq_euler_add_area_of_zero_weight`: combinatorial
  Ricci curvature (Definition 1.2), combinatorial scalar curvature (Definition 1.4), and the
  tangential boundary-area identity (Remark 1.5).
- `Papers.arxiv_2309_02457.energyG`, `Papers.arxiv_2309_02457.shiftedEnergyG`,
  `Papers.arxiv_2309_02457.energyG_eq_sum_covolume`,
  `Papers.arxiv_2309_02457.energyG_eq_sum_covolume_fin6`: Section 3 energy functionals and
  tetrahedral co-volume sum rewrites.

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`):
  - Section 1, Definition 1.1 (lines 151--162): `IsHalfPiWeight`, `IsArccosOneThirdWeight`,
    `IsSpherePackingMetric`, `admissibleSpace`.
  - Section 1, Definition 1.2 (lines 196--204): `ricciCurvature`.
  - Section 1, Definition 1.4 (lines 216--224): `vertexCoshTheta`, `scalarCurvature`.
  - Section 1, Remark 1.5 (lines 226--235): `vertexBoundaryArea`, `vertexBoundaryArea_pos`,
    `scalarCurvature_eq_euler_add_area_of_zero_weight`.
  - Section 2, Proposition 2.1 and Lemma 2.2 (lines 281--358): `prop_2_1_luo_yang`,
    `gramNegDet_tetraEdgeLengths`, `lemma_2_2_nondegenerate`, `lemma_2_2_realizable_iff`,
    `erratum_lemma_2_2_counterexample`.
  - Section 3 (lines 854--868 and 1032--1036): `energyG`, `shiftedEnergyG`,
    `energyG_eq_sum_covolume`, `energyG_eq_sum_covolume_fin6`.

## Formalization Notes

- Lemma 2.2 (lines 356--358) omits the ultraparallel edge condition `1 < tetraEdgeCosh Φ r e`
  required for the inverse hyperbolic cosine formula to yield strictly positive edge lengths;
  `erratum_lemma_2_2_counterexample` demonstrates that at `Φ ≡ arccos (1 / 3)` and `r ≡ 1 / 10`,
  `0 < polyQ2 Φ (tanhVec r)` holds while `tetraEdgeLengths Φ r ∉ HyperidealTetrahedron.lengthSpace`.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Section 2 Geometric Bridge (Proposition 2.1 and Lemma 2.2) -/

/-- The six hyperbolic sphere-packing edge lengths of a truncated tetrahedron with edge weights
`Φ : Fin 6 → ℝ` and vertex radii `r : Fin 4 → ℝ`. -/
noncomputable def tetraEdgeLengths (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ spEdgeLength (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e))

/-- Definitional equation for `tetraEdgeLengths`. -/
theorem tetraEdgeLengths_def :
    tetraEdgeLengths = fun Φ r e ↦
      spEdgeLength (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by
  rfl

/-- Pointwise evaluation of `tetraEdgeLengths`. -/
@[simp]
theorem tetraEdgeLengths_apply (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) (e : Fin 6) :
    tetraEdgeLengths Φ r e = spEdgeLength (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by
  rfl

/-- Strict positivity of sphere-packing edge lengths under the ultraparallel condition
`1 < tetraEdgeCosh Φ r e`. -/
theorem tetraEdgeLengths_pos {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hcosh : ∀ e, 1 < tetraEdgeCosh Φ r e) (e : Fin 6) :
    0 < tetraEdgeLengths Φ r e := by
  rw [tetraEdgeLengths_apply]
  exact spEdgeLength_pos (by simpa only [tetraEdgeCosh_apply] using hcosh e)

/-- Recovering `tetraEdgeCosh Φ r e` as `cosh (tetraEdgeLengths Φ r e)` whenever
`1 ≤ tetraEdgeCosh Φ r e`. -/
theorem cosh_tetraEdgeLengths {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ} {e : Fin 6}
    (hcosh : 1 ≤ tetraEdgeCosh Φ r e) :
    Real.cosh (tetraEdgeLengths Φ r e) = tetraEdgeCosh Φ r e := by
  rw [tetraEdgeLengths_apply, tetraEdgeCosh_apply]
  exact cosh_spEdgeLength (by simpa only [tetraEdgeCosh_apply] using hcosh)

/-- **Proposition 2.1 (Luo--Yang characterization)**: for strictly positive tetrahedral edge
lengths `ℓ : Fin 6 → ℝ`, admissible realization in `ℍ³`, positivity of the negated Gram
determinant, non-degeneracy of all four vertex triangles, and non-degeneracy of at least one
vertex triangle are pairwise equivalent. -/
theorem prop_2_1_luo_yang {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) :
    List.TFAE
      [∃ u, HyperidealTetrahedron.IsAdmissibleRealization ℓ u,
        0 < HyperidealTetrahedron.gramNegDet ℓ,
        ∀ i j k h : Fin 4, i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
          HyperidealTetrahedron.IsStrictVertexTriangle ℓ i j k h,
        ∃ i j k h : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h ∧
          HyperidealTetrahedron.IsStrictVertexTriangle ℓ i j k h] :=
  HyperidealTetrahedron.luo_yang_tfae hpos

/-- Identification of the negated Gram determinant `gramNegDet` of sphere-packing edge lengths
with the cosine polynomial `polyQ1` under the ultraparallel condition. -/
theorem gramNegDet_tetraEdgeLengths {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hcosh : ∀ e, 1 < tetraEdgeCosh Φ r e) :
    HyperidealTetrahedron.gramNegDet (tetraEdgeLengths Φ r) = polyQ1 (tetraEdgeCosh Φ r) := by
  rw [HyperidealTetrahedron.gramNegDet_eq, polyQ1_apply]
  rw [cosh_tetraEdgeLengths (hcosh 0).le, cosh_tetraEdgeLengths (hcosh 1).le,
    cosh_tetraEdgeLengths (hcosh 2).le, cosh_tetraEdgeLengths (hcosh 3).le,
    cosh_tetraEdgeLengths (hcosh 4).le, cosh_tetraEdgeLengths (hcosh 5).le]
  ring

/-- **Lemma 2.2 (repaired with the ultraparallel hypothesis)**: when every edge satisfies
`1 < tetraEdgeCosh Φ r e`, the sphere-packing edge lengths lie in
`HyperidealTetrahedron.lengthSpace` if and only if `0 < polyQ2 Φ (tanhVec r)`. -/
theorem lemma_2_2_nondegenerate {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hcosh : ∀ e, 1 < tetraEdgeCosh Φ r e) :
    tetraEdgeLengths Φ r ∈ HyperidealTetrahedron.lengthSpace ↔ 0 < polyQ2 Φ (tanhVec r) := by
  rw [HyperidealTetrahedron.mem_lengthSpace, gramNegDet_tetraEdgeLengths hcosh,
    polyQ1_tetraEdgeCosh_eq_cosh_sq_mul_polyQ2]
  have hprod : 0 < ∏ ν : Fin 4, Real.cosh (r ν) ^ 2 :=
    Finset.prod_pos fun ν _ ↦ sq_pos_of_pos (Real.cosh_pos (r ν))
  constructor
  · rintro ⟨-, hdet⟩
    exact (mul_pos_iff_of_pos_left hprod).mp hdet
  · intro hQ2
    exact ⟨tetraEdgeLengths_pos hcosh, mul_pos hprod hQ2⟩

/-- Realizability form of Lemma 2.2: under the ultraparallel condition `1 < tetraEdgeCosh Φ r e`,
`tetraEdgeLengths Φ r` admits a hyperideal tetrahedron realization in `ℍ³` if and only if
`0 < polyQ2 Φ (tanhVec r)`. -/
theorem lemma_2_2_realizable_iff {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hcosh : ∀ e, 1 < tetraEdgeCosh Φ r e) :
    (∃ u, HyperidealTetrahedron.IsAdmissibleRealization (tetraEdgeLengths Φ r) u) ↔
      0 < polyQ2 Φ (tanhVec r) := by
  rw [HyperidealTetrahedron.exists_isAdmissibleRealization_iff_mem_lengthSpace]
  exact lemma_2_2_nondegenerate hcosh

/-- Exact equivalence between membership in `tetraGeometricSpace Φ` and positive radii,
ultraparallel edge cosines, and non-degenerate hyperideal edge lengths. -/
theorem mem_tetraGeometricSpace_iff_lengthSpace (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    r ∈ tetraGeometricSpace Φ ↔
      (∀ ν, 0 < r ν) ∧ (∀ e, 1 < tetraEdgeCosh Φ r e) ∧
        tetraEdgeLengths Φ r ∈ HyperidealTetrahedron.lengthSpace := by
  rw [mem_tetraGeometricSpace_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hcosh ↦ ?_
  exact (lemma_2_2_nondegenerate hcosh).symm

private theorem arcosh_nonpos_of_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.arcosh x ≤ 0 := by
  rw [Real.arcosh]
  have hsq : x ^ 2 - 1 ≤ 0 := by nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos hsq, add_zero]
  exact Real.log_nonpos hx0.le hx1

/-- **Erratum counterexample to the literal statement of Lemma 2.2**: at constant weight
`Φ ≡ arccos (1 / 3)` and radii `r ≡ 1 / 10`, `0 < polyQ2 Φ (tanhVec r)` holds while
`tetraEdgeLengths Φ r ∉ HyperidealTetrahedron.lengthSpace`, showing that the ultraparallel
condition `1 < tetraEdgeCosh Φ r e` cannot be omitted. -/
theorem erratum_lemma_2_2_counterexample :
    let Φ : Fin 6 → ℝ := fun _ ↦ Real.arccos (1 / 3)
    let r : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    (∀ e, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))) ∧
    (∀ ν, 0 < r ν) ∧
    0 < polyQ2 Φ (tanhVec r) ∧
    tetraEdgeLengths Φ r ∉ HyperidealTetrahedron.lengthSpace := by
  dsimp only
  obtain ⟨hΦ, hr, hQ2, hedge, -, -⟩ := erratum_ultraparallel_counterexample
  refine ⟨hΦ, (mem_posQuad4_iff _).mp hr, hQ2, fun hmem ↦ ?_⟩
  have hpos0 : 0 < tetraEdgeLengths (fun _ ↦ Real.arccos (1 / 3)) (fun _ ↦ (1 / 10 : ℝ)) 0 :=
    (HyperidealTetrahedron.mem_lengthSpace.mp hmem).1 0
  have hc0_pos : 0 < spEdgeCosh (Real.arccos (1 / 3)) (1 / 10) (1 / 10) := by
    rw [spEdgeCosh_apply, Real.cos_arccos (by norm_num) (by norm_num)]
    have hs : 0 < Real.sinh (1 / 10 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    have hc : 0 < Real.cosh (1 / 10 : ℝ) := Real.cosh_pos _
    positivity
  have hc0_lt : spEdgeCosh (Real.arccos (1 / 3)) (1 / 10) (1 / 10) < 1 := by
    simpa only [tetraEdgeCosh_apply] using hedge 0
  have hle0 : tetraEdgeLengths (fun _ ↦ Real.arccos (1 / 3)) (fun _ ↦ (1 / 10 : ℝ)) 0 ≤ 0 := by
    rw [tetraEdgeLengths_apply, spEdgeLength_apply]
    exact arcosh_nonpos_of_mem_Ioc hc0_pos hc0_lt.le
  linarith

/-! ### Global Weights, Tetrahedral Pullbacks, and Admissible Space (Definition 1.1) -/

/-- Edge weight condition `Φ : E → [0, π / 2]` on an ideal triangulation `T`. -/
def IsHalfPiWeight {V : Type*} [Fintype V] (T : IdealTriangulation3 V)
    (Φ : Finset V → ℝ) : Prop :=
  ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.pi / 2)

/-- Definitional equation for `IsHalfPiWeight`. -/
theorem isHalfPiWeight_def {V : Type*} [Fintype V] (T : IdealTriangulation3 V)
    (Φ : Finset V → ℝ) :
    IsHalfPiWeight T Φ = ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.pi / 2) := by
  rfl

/-- Characterization of `IsHalfPiWeight`. -/
@[simp]
theorem isHalfPiWeight_iff {V : Type*} [Fintype V] {T : IdealTriangulation3 V}
    {Φ : Finset V → ℝ} :
    IsHalfPiWeight T Φ ↔ ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.pi / 2) := by
  rfl

/-- Stronger edge weight condition `Φ : E → [0, arccos (1 / 3)]` on an ideal triangulation `T`. -/
def IsArccosOneThirdWeight {V : Type*} [Fintype V] (T : IdealTriangulation3 V)
    (Φ : Finset V → ℝ) : Prop :=
  ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3))

/-- Definitional equation for `IsArccosOneThirdWeight`. -/
theorem isArccosOneThirdWeight_def {V : Type*} [Fintype V] (T : IdealTriangulation3 V)
    (Φ : Finset V → ℝ) :
    IsArccosOneThirdWeight T Φ = ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)) := by
  rfl

/-- Characterization of `IsArccosOneThirdWeight`. -/
@[simp]
theorem isArccosOneThirdWeight_iff {V : Type*} [Fintype V] {T : IdealTriangulation3 V}
    {Φ : Finset V → ℝ} :
    IsArccosOneThirdWeight T Φ ↔ ∀ e ∈ T.edges, Φ e ∈ Set.Icc 0 (Real.arccos (1 / 3)) := by
  rfl

private theorem arccos_one_third_le_pi_div_two : Real.arccos (1 / 3) ≤ Real.pi / 2 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.arcsin_pos.mpr (show (0 : ℝ) < 1 / 3 by norm_num)]

/-- Every `[0, arccos (1 / 3)]`-valued edge weight is also `[0, π / 2]`-valued. -/
theorem IsArccosOneThirdWeight.isHalfPiWeight {V : Type*} [Fintype V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} (hΦ : IsArccosOneThirdWeight T Φ) :
    IsHalfPiWeight T Φ :=
  fun e he ↦ ⟨(hΦ e he).1, (hΦ e he).2.trans arccos_one_third_le_pi_div_two⟩

/-- Pullback of a global edge weight `Φ : Finset V → ℝ` to the six edges `Fin 6` of a
tetrahedron `σ`. -/
noncomputable def tetraWeight {V : Type*} {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) : Fin 6 → ℝ :=
  fun k ↦ Φ (tetraEdge hσ k)

/-- Definitional equation for `tetraWeight`. -/
theorem tetraWeight_def {V : Type*} {σ : Finset V} (hσ : σ.card = 4) (Φ : Finset V → ℝ) :
    tetraWeight hσ Φ = fun k ↦ Φ (tetraEdge hσ k) := by
  rfl

/-- Pointwise evaluation of `tetraWeight`. -/
@[simp]
theorem tetraWeight_apply {V : Type*} {σ : Finset V} (hσ : σ.card = 4) (Φ : Finset V → ℝ)
    (k : Fin 6) :
    tetraWeight hσ Φ k = Φ (tetraEdge hσ k) := by
  rfl

/-- Pullback of a global vertex radius assignment `r : V → ℝ` to the four vertices `Fin 4` of a
tetrahedron `σ`. -/
noncomputable def tetraRadii {V : Type*} {σ : Finset V} (hσ : σ.card = 4)
    (r : V → ℝ) : Fin 4 → ℝ :=
  fun a ↦ r (tetraVertex hσ a)

/-- Definitional equation for `tetraRadii`. -/
theorem tetraRadii_def {V : Type*} {σ : Finset V} (hσ : σ.card = 4) (r : V → ℝ) :
    tetraRadii hσ r = fun a ↦ r (tetraVertex hσ a) := by
  rfl

/-- Pointwise evaluation of `tetraRadii`. -/
@[simp]
theorem tetraRadii_apply {V : Type*} {σ : Finset V} (hσ : σ.card = 4) (r : V → ℝ) (a : Fin 4) :
    tetraRadii hσ r a = r (tetraVertex hσ a) := by
  rfl

/-- The six sphere-packing edge lengths of a tetrahedron `σ` induced by global weights `Φ` and
radii `r`. -/
noncomputable def tetraLengths {V : Type*} {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r : V → ℝ) : Fin 6 → ℝ :=
  tetraEdgeLengths (tetraWeight hσ Φ) (tetraRadii hσ r)

/-- Definitional equation for `tetraLengths`. -/
theorem tetraLengths_def {V : Type*} {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r : V → ℝ) :
    tetraLengths hσ Φ r = tetraEdgeLengths (tetraWeight hσ Φ) (tetraRadii hσ r) := by
  rfl

/-- Pointwise evaluation of `tetraLengths`. -/
@[simp]
theorem tetraLengths_apply {V : Type*} {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r : V → ℝ) (k : Fin 6) :
    tetraLengths hσ Φ r k =
      spEdgeLength (Φ (tetraEdge hσ k))
        (r (tetraVertex hσ (tetraEdgeFst k))) (r (tetraVertex hσ (tetraEdgeSnd k))) := by
  rfl

/-- Under `IsHalfPiWeight T Φ`, the pulled-back weights on every tetrahedron `σ ∈ T.tetrahedra`
lie in `[0, π / 2]`. -/
theorem tetraWeight_mem_Icc_halfPi {V : Type*} [Fintype V] {T : IdealTriangulation3 V}
    {Φ : Finset V → ℝ} (hΦ : IsHalfPiWeight T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra)
    (k : Fin 6) :
    tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ k ∈ Set.Icc 0 (Real.pi / 2) :=
  hΦ _ (T.mem_edges_of_mem_powersetCard_two hσ (tetraEdge_mem_powersetCard _ k)).1

/-- Under `IsArccosOneThirdWeight T Φ`, the pulled-back weights on every tetrahedron
`σ ∈ T.tetrahedra` lie in `[0, arccos (1 / 3)]`. -/
theorem tetraWeight_mem_Icc_arccos_one_third {V : Type*} [Fintype V] {T : IdealTriangulation3 V}
    {Φ : Finset V → ℝ} (hΦ : IsArccosOneThirdWeight T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra)
    (k : Fin 6) :
    tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ k ∈ Set.Icc 0 (Real.arccos (1 / 3)) :=
  hΦ _ (T.mem_edges_of_mem_powersetCard_two hσ (tetraEdge_mem_powersetCard _ k)).1

private theorem tetraEdgePair_eq_fst_snd (k : Fin 6) :
    tetraEdgePair k = (tetraEdgeFst k, tetraEdgeSnd k) := by
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp

private theorem edgePair_eq_tetraEdgePair (k : Fin 6) :
    HyperidealTetrahedron.edgePair k = tetraEdgePair k := by
  match k with
  | 0 => simp [HyperidealTetrahedron.edgePair_zero]
  | 1 => simp [HyperidealTetrahedron.edgePair_one]
  | 2 => simp [HyperidealTetrahedron.edgePair_two]
  | 3 => simp [HyperidealTetrahedron.edgePair_three]
  | 4 => simp [HyperidealTetrahedron.edgePair_four]
  | 5 => simp [HyperidealTetrahedron.edgePair_five]

private theorem pair_eq_pair_iff {V : Type*} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) (h : ({a, b} : Finset V) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset V) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset V) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hab rfl).elim

/-- **Definition 1.1**: A generalized Thurston's sphere packing metric on `(T, Φ)` is a positive
vertex radius assignment `r : V → (0, ∞)` whose edge cosines are ultraparallel (`> 1`) on every
edge and whose induced six edge lengths on every tetrahedron `σ ∈ T.tetrahedra` determine a
non-degenerate hyperideal tetrahedron (`∈ HyperidealTetrahedron.lengthSpace`). -/
def IsSpherePackingMetric {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) : Prop :=
  (∀ v : V, 0 < r v) ∧
    (∀ e ∈ T.edges, ∀ i j, e = {i, j} → i ≠ j → 1 < spEdgeCosh (Φ e) (r i) (r j)) ∧
    (∀ σ (hσ : σ ∈ T.tetrahedra),
      tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r ∈ HyperidealTetrahedron.lengthSpace)

/-- Definitional equation for `IsSpherePackingMetric`. -/
theorem isSpherePackingMetric_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    IsSpherePackingMetric T Φ r =
      ((∀ v : V, 0 < r v) ∧
        (∀ e ∈ T.edges, ∀ i j, e = {i, j} → i ≠ j → 1 < spEdgeCosh (Φ e) (r i) (r j)) ∧
        (∀ σ (hσ : σ ∈ T.tetrahedra),
          tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r ∈
            HyperidealTetrahedron.lengthSpace)) := by
  rfl

/-- Characterization of `IsSpherePackingMetric`. -/
@[simp]
theorem isSpherePackingMetric_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ} :
    IsSpherePackingMetric T Φ r ↔
      (∀ v : V, 0 < r v) ∧
        (∀ e ∈ T.edges, ∀ i j, e = {i, j} → i ≠ j → 1 < spEdgeCosh (Φ e) (r i) (r j)) ∧
        (∀ σ (hσ : σ ∈ T.tetrahedra),
          tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r ∈
            HyperidealTetrahedron.lengthSpace) := by
  rfl

/-- Global admissible space `Ω(Φ) ⊆ ℝ^V` of generalized Thurston's sphere packing metrics on
`(T, Φ)`. -/
def admissibleSpace {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) : Set (V → ℝ) :=
  {r | IsSpherePackingMetric T Φ r}

/-- Definitional equation for `admissibleSpace`. -/
theorem admissibleSpace_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) :
    admissibleSpace T Φ = {r | IsSpherePackingMetric T Φ r} := by
  rfl

/-- Membership characterization for `admissibleSpace`. -/
@[simp]
theorem mem_admissibleSpace_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ} :
    r ∈ admissibleSpace T Φ ↔ IsSpherePackingMetric T Φ r := by
  rfl

/-- Characterization of `admissibleSpace T Φ` as the intersection over all tetrahedra
`σ ∈ T.tetrahedra` of the local tetrahedral admissible spaces `tetraGeometricSpace`. -/
theorem mem_admissibleSpace_iff_forall_tetra {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ} :
    r ∈ admissibleSpace T Φ ↔
      ∀ σ (hσ : σ ∈ T.tetrahedra),
        tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r ∈
          tetraGeometricSpace (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ) := by
  constructor
  · rintro ⟨hr, hedge, hlen⟩ σ hσ
    set hcard := (T.mem_tetrahedra_iff.mp hσ).2
    rw [mem_tetraGeometricSpace_iff_lengthSpace]
    refine ⟨fun a ↦ hr (tetraVertex hcard a), fun k ↦ ?_, hlen σ hσ⟩
    have he : tetraEdge hcard k ∈ T.edges :=
      (T.mem_edges_of_mem_powersetCard_two hσ (tetraEdge_mem_powersetCard hcard k)).1
    have hpair : tetraEdge hcard k =
        {tetraVertex hcard (tetraEdgeFst k), tetraVertex hcard (tetraEdgeSnd k)} := by
      rw [tetraEdge_eq_pair, tetraEdgePair_eq_fst_snd]
    have hne : tetraVertex hcard (tetraEdgeFst k) ≠ tetraVertex hcard (tetraEdgeSnd k) :=
      (tetraVertex_injective hcard).ne
        (by simpa only [tetraEdgePair_eq_fst_snd] using tetraEdgePair_ne k)
    simpa only [tetraEdgeCosh_apply, tetraWeight_apply, tetraRadii_apply] using
      hedge (tetraEdge hcard k) he _ _ hpair hne
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro v
      obtain ⟨σ, hσ, hvσ⟩ := T.exists_tetrahedron_of_vertex v
      set hcard := (T.mem_tetrahedra_iff.mp hσ).2
      let a : Fin 4 := (tetraEquiv hcard).symm ⟨v, hvσ⟩
      have hva : tetraVertex hcard a = v := by
        rw [tetraVertex_apply]
        exact congrArg Subtype.val ((tetraEquiv hcard).apply_symm_apply ⟨v, hvσ⟩)
      have hpos := ((mem_tetraGeometricSpace_iff _ _).mp (hall σ hσ)).1 a
      simpa only [tetraRadii_apply, hva] using hpos
    · intro e he i j heij hij
      obtain ⟨σ, hσ, heσ⟩ := T.exists_tetrahedron_of_edge he
      set hcard := (T.mem_tetrahedra_iff.mp hσ).2
      have hepow : e ∈ σ.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨heσ, (T.mem_edges_iff.mp he).2⟩
      obtain ⟨k, hk⟩ := exists_tetraEdge_of_mem_powersetCard hcard hepow
      have hcosh : 1 < tetraEdgeCosh (tetraWeight hcard Φ) (tetraRadii hcard r) k :=
        ((mem_tetraGeometricSpace_iff _ _).mp (hall σ hσ)).2.1 k
      rw [tetraEdgeCosh_apply, tetraWeight_apply, tetraRadii_apply, tetraRadii_apply, hk] at hcosh
      have hpair :
          ({tetraVertex hcard (tetraEdgeFst k), tetraVertex hcard (tetraEdgeSnd k)} : Finset V) =
            {i, j} := by
        rw [← heij, ← hk, tetraEdge_eq_pair, tetraEdgePair_eq_fst_snd]
      have hne : tetraVertex hcard (tetraEdgeFst k) ≠ tetraVertex hcard (tetraEdgeSnd k) :=
        (tetraVertex_injective hcard).ne
          (by simpa only [tetraEdgePair_eq_fst_snd] using tetraEdgePair_ne k)
      rcases pair_eq_pair_iff hne hij hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hcosh
      · rw [h1, h2, spEdgeCosh_comm] at hcosh
        exact hcosh
    · intro σ hσ
      exact (mem_tetraGeometricSpace_iff_lengthSpace _ _).mp (hall σ hσ) |>.2.2

private theorem continuous_tanh_real : Continuous Real.tanh := by
  have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

private theorem isOpen_tetraGeometricSpace_any (Φ : Fin 6 → ℝ) :
    IsOpen (tetraGeometricSpace Φ) := by
  have hpos : IsOpen {r : Fin 4 → ℝ | ∀ ν, 0 < r ν} := by
    have heq : {r : Fin 4 → ℝ | ∀ ν, 0 < r ν} = ⋂ ν : Fin 4, {r : Fin 4 → ℝ | 0 < r ν} := by
      ext r; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun ν ↦ isOpen_lt continuous_const (continuous_apply ν)
  have hQ2 : Continuous (fun r : Fin 4 → ℝ ↦ polyQ2 Φ (tanhVec r)) := by
    have ht : ∀ ν : Fin 4, Continuous (fun r : Fin 4 → ℝ ↦ tanhVec r ν) := fun ν ↦ by
      simp only [tanhVec_apply]
      exact continuous_tanh_real.comp (continuous_apply ν)
    simp only [polyQ2_apply]
    fun_prop
  have hcosh : ∀ e : Fin 6, Continuous (fun r : Fin 4 → ℝ ↦ tetraEdgeCosh Φ r e) := fun e ↦ by
    simp only [tetraEdgeCosh_apply, spEdgeCosh_apply]
    have h1 : Continuous (fun r : Fin 4 → ℝ ↦ r (tetraEdgeFst e)) := continuous_apply _
    have h2 : Continuous (fun r : Fin 4 → ℝ ↦ r (tetraEdgeSnd e)) := continuous_apply _
    exact ((Real.continuous_sinh.comp h1).mul (Real.continuous_sinh.comp h2)).add
      ((continuous_const.mul (Real.continuous_cosh.comp h1)).mul (Real.continuous_cosh.comp h2))
  have heq : tetraGeometricSpace Φ =
      {r : Fin 4 → ℝ | ∀ ν, 0 < r ν} ∩
        (⋂ e : Fin 6, {r : Fin 4 → ℝ | 1 < tetraEdgeCosh Φ r e}) ∩
        {r : Fin 4 → ℝ | 0 < polyQ2 Φ (tanhVec r)} := by
    ext r
    simp only [mem_tetraGeometricSpace_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (hpos.inter (isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (hcosh e))).inter
    (isOpen_lt continuous_const hQ2)

/-- The global admissible space `admissibleSpace T Φ` is an open subset of `V → ℝ`. -/
theorem isOpen_admissibleSpace {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) :
    IsOpen (admissibleSpace T Φ) := by
  have heq : admissibleSpace T Φ =
      ⋂ σ : {σ // σ ∈ T.tetrahedra},
        (fun r : V → ℝ ↦ tetraRadii (T.mem_tetrahedra_iff.mp σ.2).2 r) ⁻¹'
          tetraGeometricSpace (tetraWeight (T.mem_tetrahedra_iff.mp σ.2).2 Φ) := by
    ext r
    simp only [mem_admissibleSpace_iff_forall_tetra, Set.mem_iInter, Set.mem_preimage,
      Subtype.forall]
  rw [heq]
  refine isOpen_iInter_of_finite fun σ ↦ (isOpen_tetraGeometricSpace_any _).preimage ?_
  exact continuous_pi fun a ↦ continuous_apply (tetraVertex (T.mem_tetrahedra_iff.mp σ.2).2 a)

private theorem one_lt_sinh_one : (1 : ℝ) < Real.sinh 1 := by
  have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hinv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  rw [Real.sinh_eq]
  linarith

/-- For every `[0, arccos (1 / 3)]`-valued edge weight `Φ`, the constant radius vector
`r ≡ 1` lies in `admissibleSpace T Φ`. -/
theorem const_one_mem_admissibleSpace {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} (hΦ : IsArccosOneThirdWeight T Φ) :
    (fun _ : V ↦ (1 : ℝ)) ∈ admissibleSpace T Φ := by
  rw [mem_admissibleSpace_iff_forall_tetra]
  intro σ hσ
  have hW : ∀ k, tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ k ∈
      Set.Icc 0 (Real.arccos (1 / 3)) :=
    tetraWeight_mem_Icc_arccos_one_third hΦ hσ
  rw [tetraGeometricSpace_eq_ultraparallel_of_arccos_one_third hW]
  refine ⟨fun _ ↦ zero_lt_one, fun k ↦ ?_⟩
  simp only [tetraEdgeCosh_apply, spEdgeCosh_apply, tetraRadii_apply]
  have hcos : 0 ≤ Real.cos (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ k) := by
    have hpi := (hW k).2.trans arccos_one_third_le_pi_div_two
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hW k).1, Real.pi_pos], hpi⟩
  have hsinh : 1 < Real.sinh 1 * Real.sinh 1 := by nlinarith [one_lt_sinh_one]
  have hcosh : 0 ≤ Real.cos (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ k) *
      Real.cosh 1 * Real.cosh 1 := by positivity
  linarith

/-- For every `[0, arccos (1 / 3)]`-valued edge weight `Φ`, `admissibleSpace T Φ` is nonempty. -/
theorem nonempty_admissibleSpace {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} (hΦ : IsArccosOneThirdWeight T Φ) :
    (admissibleSpace T Φ).Nonempty :=
  ⟨fun _ ↦ 1, const_one_mem_admissibleSpace hΦ⟩

/-! ### Edge Lengths, Dihedral Angles, Curvatures, and Remark 1.5 -/

/-- Order-independent edge length `l_e` on a finset edge `e : Finset V`, equal to
`spEdgeLength (Φ {i, j}) (r i) (r j)` on any $2$-element pair `{i, j}` with `i ≠ j`. -/
noncomputable def edgeLength {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (e : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ e, ∑ j ∈ e.erase i, spEdgeLength (Φ e) (r i) (r j)

/-- Definitional equation for `edgeLength`. -/
theorem edgeLength_def {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ) :
    edgeLength Φ r = fun e ↦
      (1 / 2 : ℝ) * ∑ i ∈ e, ∑ j ∈ e.erase i, spEdgeLength (Φ e) (r i) (r j) := by
  rfl

/-- Pointwise evaluation of `edgeLength`. -/
theorem edgeLength_apply {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (e : Finset V) :
    edgeLength Φ r e =
      (1 / 2 : ℝ) * ∑ i ∈ e, ∑ j ∈ e.erase i, spEdgeLength (Φ e) (r i) (r j) := by
  rfl

/-- Evaluation of `edgeLength` on an unordered pair `{i, j}` with `i ≠ j`. -/
@[simp]
theorem edgeLength_pair {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ)
    {i j : V} (hij : i ≠ j) :
    edgeLength Φ r {i, j} = spEdgeLength (Φ {i, j}) (r i) (r j) := by
  rw [edgeLength_apply, Finset.sum_pair hij]
  have hi : ({i, j} : Finset V).erase i = {j} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxi, rfl | rfl⟩
      · exact (hxi rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hij.symm, Or.inr rfl⟩
  have hj : ({i, j} : Finset V).erase j = {i} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxj, rfl | rfl⟩
      · rfl
      · exact (hxj rfl).elim
    · rintro rfl
      exact ⟨hij, Or.inl rfl⟩
  rw [hi, hj, Finset.sum_singleton, Finset.sum_singleton, spEdgeLength_comm (Φ {i, j}) (r j) (r i)]
  ring

/-- Consistency of `edgeLength` with `tetraLengths` on every indexed edge `tetraEdge hσ k`. -/
theorem edgeLength_tetraEdge {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ)
    {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    edgeLength Φ r (tetraEdge hσ k) = tetraLengths hσ Φ r k := by
  have hne : tetraVertex hσ (tetraEdgePair k).1 ≠ tetraVertex hσ (tetraEdgePair k).2 :=
    (tetraVertex_injective hσ).ne (tetraEdgePair_ne k)
  rw [tetraEdge_eq_pair hσ k, edgeLength_pair Φ r hne, ← tetraEdge_eq_pair hσ k,
    tetraEdgePair_eq_fst_snd, tetraLengths_apply]

/-- Dihedral angle `β_{e, σ}` of the hyperideal tetrahedron `σ` at edge `e`, defaulting to `0`
when `σ.card ≠ 4` or `e` is not an edge of `σ`. -/
noncomputable def tetraDihedralAngle {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (σ e : Finset V) : ℝ :=
  if hσ : σ.card = 4 then
    ∑ k : Fin 6,
      if tetraEdge hσ k = e then HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k else 0
  else 0

/-- Definitional equation for `tetraDihedralAngle`. -/
theorem tetraDihedralAngle_def {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ) :
    tetraDihedralAngle Φ r = fun σ e ↦
      if hσ : σ.card = 4 then
        ∑ k : Fin 6,
          if tetraEdge hσ k = e then
            HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k
          else 0
      else 0 := by
  rfl

/-- Pointwise evaluation of `tetraDihedralAngle`. -/
theorem tetraDihedralAngle_apply {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (σ e : Finset V) :
    tetraDihedralAngle Φ r σ e =
      if hσ : σ.card = 4 then
        ∑ k : Fin 6,
          if tetraEdge hσ k = e then
            HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k
          else 0
      else 0 := by
  rfl

/-- Evaluation of `tetraDihedralAngle` on an indexed edge `tetraEdge hσ k`. -/
theorem tetraDihedralAngle_tetraEdge {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ)
    {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    tetraDihedralAngle Φ r σ (tetraEdge hσ k) =
      HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k := by
  simp only [tetraDihedralAngle_apply, hσ, ↓reduceDIte]
  have hcongr :
      ∀ k' ∈ (Finset.univ : Finset (Fin 6)),
        (if tetraEdge hσ k' = tetraEdge hσ k then
          HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k'
        else 0) =
        if k' = k then
          HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k'
        else 0 := by
    intro k' _
    simp only [(tetraEdge_injective hσ).eq_iff]
  rw [Finset.sum_congr rfl hcongr]
  simp

/-- Evaluation of `tetraDihedralAngle` on a pair of indexed vertices
`{tetraVertex hσ a, tetraVertex hσ b}` (`a ≠ b`) as `HyperidealTetrahedron.dihedralAngle`. -/
theorem tetraDihedralAngle_eq_dihedralAngle {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) {σ : Finset V} (hσ : σ.card = 4)
    {a b : Fin 4} (hab : a ≠ b) :
    tetraDihedralAngle Φ r σ {tetraVertex hσ a, tetraVertex hσ b} =
      HyperidealTetrahedron.dihedralAngle (tetraLengths hσ Φ r) a b := by
  let k : Fin 6 := HyperidealTetrahedron.edgeIndexOfNe a b hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hp : tetraEdgePair k = (a, b) := by
      rw [← edgePair_eq_tetraEdgePair]
      exact HyperidealTetrahedron.edgePair_edgeIndexOfNe hlt
    have hedge : tetraEdge hσ k = {tetraVertex hσ a, tetraVertex hσ b} := by
      rw [tetraEdge_eq_pair hσ k, hp]
    rw [← hedge, tetraDihedralAngle_tetraEdge Φ r hσ k, HyperidealTetrahedron.dihedralMap_apply,
      edgePair_eq_tetraEdgePair, hp]
  · have hk_eq : k = HyperidealTetrahedron.edgeIndexOfNe b a hgt.ne :=
      (HyperidealTetrahedron.edgeIndexOfNe_comm hab).symm
    have hp : tetraEdgePair k = (b, a) := by
      rw [← edgePair_eq_tetraEdgePair, hk_eq]
      exact HyperidealTetrahedron.edgePair_edgeIndexOfNe hgt
    have hedge : tetraEdge hσ k = {tetraVertex hσ a, tetraVertex hσ b} := by
      rw [tetraEdge_eq_pair hσ k, hp, Finset.pair_comm]
    rw [← hedge, tetraDihedralAngle_tetraEdge Φ r hσ k, HyperidealTetrahedron.dihedralMap_apply,
      edgePair_eq_tetraEdgePair, hp, HyperidealTetrahedron.dihedralAngle_comm]

/-- Every dihedral angle of a tetrahedron in an admissible sphere packing metric lies in
`(0, π)`. -/
theorem tetraDihedralAngle_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ e : Finset V}
    (hσ : σ ∈ T.tetrahedra) (he : e ∈ σ.powersetCard 2) :
    tetraDihedralAngle Φ r σ e ∈ Set.Ioo 0 Real.pi := by
  set hcard := (T.mem_tetrahedra_iff.mp hσ).2
  obtain ⟨k, rfl⟩ := exists_tetraEdge_of_mem_powersetCard hcard he
  rw [tetraDihedralAngle_tetraEdge Φ r hcard k, HyperidealTetrahedron.dihedralMap_apply]
  exact HyperidealTetrahedron.dihedralAngle_mem_Ioo (hr.2.2 σ hσ)
    (HyperidealTetrahedron.edgePair_ne k)

/-- Hyperbolic volume of the hyperideal tetrahedron `σ` under `(Φ, r)`, defaulting to `0` when
`σ.card ≠ 4`. -/
noncomputable def tetraVolume {V : Type*} (Φ : Finset V → ℝ) (r : V → ℝ) (σ : Finset V) : ℝ :=
  if hσ : σ.card = 4 then HyperidealTetrahedron.volume (tetraLengths hσ Φ r) else 0

/-- Definitional equation for `tetraVolume`. -/
theorem tetraVolume_def {V : Type*} (Φ : Finset V → ℝ) (r : V → ℝ) :
    tetraVolume Φ r = fun σ ↦
      if hσ : σ.card = 4 then HyperidealTetrahedron.volume (tetraLengths hσ Φ r) else 0 := by
  rfl

/-- Pointwise evaluation of `tetraVolume`. -/
theorem tetraVolume_apply {V : Type*} (Φ : Finset V → ℝ) (r : V → ℝ) (σ : Finset V) :
    tetraVolume Φ r σ =
      if hσ : σ.card = 4 then HyperidealTetrahedron.volume (tetraLengths hσ Φ r) else 0 := by
  rfl

/-- Evaluation of `tetraVolume` on a $4$-vertex tetrahedron `σ`. -/
@[simp]
theorem tetraVolume_of_card_eq_four {V : Type*} (Φ : Finset V → ℝ) (r : V → ℝ)
    {σ : Finset V} (hσ : σ.card = 4) :
    tetraVolume Φ r σ = HyperidealTetrahedron.volume (tetraLengths hσ Φ r) := by
  simp only [tetraVolume_apply, hσ, ↓reduceDIte]

/-- Strict positivity of `tetraVolume Φ r σ` for every tetrahedron `σ ∈ T.tetrahedra` in an
admissible sphere packing metric. -/
theorem tetraVolume_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) :
    0 < tetraVolume Φ r σ := by
  rw [tetraVolume_of_card_eq_four Φ r (T.mem_tetrahedra_iff.mp hσ).2]
  exact HyperidealTetrahedron.volume_pos (hr.2.2 σ hσ)

/-- **Definition 1.2**: Combinatorial Ricci curvature along an edge `e : Finset V`,
`K_e = 2π - ∑_{σ ⊇ e} β_{e, σ}`. -/
noncomputable def ricciCurvature {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (e : Finset V) : ℝ :=
  2 * Real.pi - ∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e

/-- Definitional equation for `ricciCurvature`. -/
theorem ricciCurvature_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    ricciCurvature T Φ r = fun e ↦
      2 * Real.pi - ∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e := by
  rfl

/-- Pointwise evaluation of `ricciCurvature`. -/
theorem ricciCurvature_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (e : Finset V) :
    ricciCurvature T Φ r e =
      2 * Real.pi - ∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e := by
  rfl

/-- Hyperbolic pentagon cosine `cosh θ_{ij}` associated with an ordered vertex pair `(i, j)`. -/
noncomputable def vertexCoshTheta {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (i j : V) : ℝ :=
  coshTheta (Φ {i, j}) (r i) (r j)

/-- Definitional equation for `vertexCoshTheta`. -/
theorem vertexCoshTheta_def {V : Type*} [DecidableEq V] (Φ : Finset V → ℝ) (r : V → ℝ) :
    vertexCoshTheta Φ r = fun i j ↦ coshTheta (Φ {i, j}) (r i) (r j) := by
  rfl

/-- Pointwise evaluation of `vertexCoshTheta`. -/
theorem vertexCoshTheta_apply {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) (i j : V) :
    vertexCoshTheta Φ r i j = coshTheta (Φ {i, j}) (r i) (r j) := by
  rfl

/-- **Definition 1.4**: Combinatorial scalar curvature at a hyperideal vertex `i : V`,
`K_i = ∑_{j ∈ N(i)} K_{ij} cosh θ_{ij}`. -/
noncomputable def scalarCurvature {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ T.neighbors i, ricciCurvature T Φ r {i, j} * vertexCoshTheta Φ r i j

/-- Definitional equation for `scalarCurvature`. -/
theorem scalarCurvature_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    scalarCurvature T Φ r = fun i ↦
      ∑ j ∈ T.neighbors i, ricciCurvature T Φ r {i, j} * vertexCoshTheta Φ r i j := by
  rfl

/-- Pointwise evaluation of `scalarCurvature`. -/
theorem scalarCurvature_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (i : V) :
    scalarCurvature T Φ r i =
      ∑ j ∈ T.neighbors i, ricciCurvature T Φ r {i, j} * vertexCoshTheta Φ r i j := by
  rfl

/-- Hyperbolic area `Area(Σ_i)` of the boundary surface component at vertex `i`, computed via
Gauss--Bonnet as the sum of angle defects `π - (β_{ij} + β_{ik} + β_{ih})` over the vertex
triangles of all tetrahedra incident to `i`. -/
noncomputable def vertexBoundaryArea {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (i : V) : ℝ :=
  ∑ σ ∈ T.incidentTetrahedra {i},
    (Real.pi - ∑ j ∈ σ.erase i, tetraDihedralAngle Φ r σ {i, j})

/-- Definitional equation for `vertexBoundaryArea`. -/
theorem vertexBoundaryArea_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    vertexBoundaryArea T Φ r = fun i ↦
      ∑ σ ∈ T.incidentTetrahedra {i},
        (Real.pi - ∑ j ∈ σ.erase i, tetraDihedralAngle Φ r σ {i, j}) := by
  rfl

/-- Pointwise evaluation of `vertexBoundaryArea`. -/
theorem vertexBoundaryArea_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) (i : V) :
    vertexBoundaryArea T Φ r i =
      ∑ σ ∈ T.incidentTetrahedra {i},
        (Real.pi - ∑ j ∈ σ.erase i, tetraDihedralAngle Φ r σ {i, j}) := by
  rfl

private theorem sum_dihedralAngle_erase_lt_pi {ℓ : Fin 6 → ℝ}
    (hℓ : ℓ ∈ HyperidealTetrahedron.lengthSpace) (a : Fin 4) :
    ∑ b ∈ (Finset.univ : Finset (Fin 4)).erase a,
      HyperidealTetrahedron.dihedralAngle ℓ a b < Real.pi := by
  match a with
  | 0 =>
    have hset : ((Finset.univ : Finset (Fin 4)).erase 0) = {1, 2, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hlt := HyperidealTetrahedron.dihedralAngle_sum_lt_pi hℓ
      (i := 0) (j := 1) (k := 2) (h := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  | 1 =>
    have hset : ((Finset.univ : Finset (Fin 4)).erase 1) = {0, 2, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hlt := HyperidealTetrahedron.dihedralAngle_sum_lt_pi hℓ
      (i := 1) (j := 0) (k := 2) (h := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  | 2 =>
    have hset : ((Finset.univ : Finset (Fin 4)).erase 2) = {0, 1, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hlt := HyperidealTetrahedron.dihedralAngle_sum_lt_pi hℓ
      (i := 2) (j := 0) (k := 1) (h := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith
  | 3 =>
    have hset : ((Finset.univ : Finset (Fin 4)).erase 3) = {0, 1, 2} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hlt := HyperidealTetrahedron.dihedralAngle_sum_lt_pi hℓ
      (i := 3) (j := 0) (k := 1) (h := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linarith

/-- Strict positivity of the boundary-component area `vertexBoundaryArea T Φ r i` for any
admissible sphere packing metric `r ∈ admissibleSpace T Φ`. -/
theorem vertexBoundaryArea_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (i : V) :
    0 < vertexBoundaryArea T Φ r i := by
  rw [vertexBoundaryArea_apply]
  have hne : (T.incidentTetrahedra {i}).Nonempty := by
    obtain ⟨σ, hσ, hiσ⟩ := T.exists_tetrahedron_of_vertex i
    exact ⟨σ, T.mem_incidentTetrahedra_iff.mpr ⟨hσ, Finset.singleton_subset_iff.mpr hiσ⟩⟩
  refine Finset.sum_pos (fun σ hσ_inc ↦ ?_) hne
  obtain ⟨hσ, hiσ_sub⟩ := T.mem_incidentTetrahedra_iff.mp hσ_inc
  have hiσ : i ∈ σ := Finset.singleton_subset_iff.mp hiσ_sub
  set hcard := (T.mem_tetrahedra_iff.mp hσ).2
  let a : Fin 4 := (tetraEquiv hcard).symm ⟨i, hiσ⟩
  have ha : tetraVertex hcard a = i := by
    rw [tetraVertex_apply]
    exact congrArg Subtype.val ((tetraEquiv hcard).apply_symm_apply ⟨i, hiσ⟩)
  have hsum :
      ∑ j ∈ σ.erase i, tetraDihedralAngle Φ r σ {i, j} =
        ∑ b ∈ (Finset.univ : Finset (Fin 4)).erase a,
          HyperidealTetrahedron.dihedralAngle (tetraLengths hcard Φ r) a b := by
    symm
    refine Finset.sum_bij (fun b _ ↦ tetraVertex hcard b) ?_ ?_ ?_ ?_
    · intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hba (tetraVertex_injective hcard (h.trans ha.symm)), tetraVertex_mem hcard b⟩
    · intro b₁ _ b₂ _ heq
      exact tetraVertex_injective hcard heq
    · intro j hj
      obtain ⟨hji, hjσ⟩ := Finset.mem_erase.mp hj
      let b : Fin 4 := (tetraEquiv hcard).symm ⟨j, hjσ⟩
      have hb : tetraVertex hcard b = j := by
        rw [tetraVertex_apply]
        exact congrArg Subtype.val ((tetraEquiv hcard).apply_symm_apply ⟨j, hjσ⟩)
      have hba : b ≠ a := fun h ↦ hji (by rw [← hb, h, ha])
      exact ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, hb⟩
    · intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [← ha, tetraDihedralAngle_eq_dihedralAngle Φ r hcard hba.symm]
  rw [hsum]
  linarith [sum_dihedralAngle_erase_lt_pi (hr.2.2 σ hσ) a]

/-- **Remark 1.5**: In the tangential case `Φ ≡ 0` on all edges, `cosh θ_{ij} = 1` and the
combinatorial scalar curvature simplifies to
`K_i = 2π χ(Σ_i) + Area(Σ_i)`. -/
theorem scalarCurvature_eq_euler_add_area_of_zero_weight {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hΦ : ∀ e ∈ T.edges, Φ e = 0) (hr : r ∈ admissibleSpace T Φ) (i : V) :
    scalarCurvature T Φ r i =
      2 * Real.pi * (T.linkEulerChar i : ℝ) + vertexBoundaryArea T Φ r i := by
  rw [scalarCurvature_apply, vertexBoundaryArea_apply]
  have hterm : ∀ j ∈ T.neighbors i,
      ricciCurvature T Φ r {i, j} * vertexCoshTheta Φ r i j = ricciCurvature T Φ r {i, j} := by
    intro j hj
    have he : ({i, j} : Finset V) ∈ T.edges := T.mem_neighbors_iff.mp hj
    have hcos : vertexCoshTheta Φ r i j = 1 := by
      rw [vertexCoshTheta_apply, hΦ _ he]
      exact coshTheta_zero_weight (hr.1 i).le (hr.1 j).le (add_pos (hr.1 i) (hr.1 j))
    rw [hcos, mul_one]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [ricciCurvature_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    T.sum_neighbors_incidentTetrahedra_eq i (fun j σ ↦ tetraDihedralAngle Φ r σ {i, j}),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have heuler := T.two_mul_card_neighbors_eq i
  have hpi :
      ((T.neighbors i).card : ℝ) * (2 * Real.pi) =
        2 * Real.pi * (T.linkEulerChar i : ℝ) +
          ((T.incidentTetrahedra {i}).card : ℝ) * Real.pi := by
    linear_combination Real.pi * heuler
  linarith

/-! ### Section 3 Energy Functionals and Co-Volume Rewrite -/

/-- Section 3 energy functional
`G(r) = ∑_{e ∈ E} K_e(r) l_e(r) - 2 ∑_{σ ∈ T} vol(σ)`. -/
noncomputable def energyG {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) : ℝ :=
  ∑ e ∈ T.edges, ricciCurvature T Φ r e * edgeLength Φ r e -
    2 * ∑ σ ∈ T.tetrahedra, tetraVolume Φ r σ

/-- Definitional equation for `energyG`. -/
theorem energyG_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) :
    energyG T Φ = fun r ↦
      ∑ e ∈ T.edges, ricciCurvature T Φ r e * edgeLength Φ r e -
        2 * ∑ σ ∈ T.tetrahedra, tetraVolume Φ r σ := by
  rfl

/-- Pointwise evaluation of `energyG`. -/
theorem energyG_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    energyG T Φ r =
      ∑ e ∈ T.edges, ricciCurvature T Φ r e * edgeLength Φ r e -
        2 * ∑ σ ∈ T.tetrahedra, tetraVolume Φ r σ := by
  rfl

/-- Section 3 shifted energy functional
`G̃(r) = G(r) - ∑_{e ∈ E} K_e(r₀) l_e(r)` anchored at a reference metric `r₀`. -/
noncomputable def shiftedEnergyG {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ r : V → ℝ) : ℝ :=
  energyG T Φ r - ∑ e ∈ T.edges, ricciCurvature T Φ r₀ e * edgeLength Φ r e

/-- Definitional equation for `shiftedEnergyG`. -/
theorem shiftedEnergyG_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ : V → ℝ) :
    shiftedEnergyG T Φ r₀ = fun r ↦
      energyG T Φ r - ∑ e ∈ T.edges, ricciCurvature T Φ r₀ e * edgeLength Φ r e := by
  rfl

/-- Pointwise evaluation of `shiftedEnergyG`. -/
theorem shiftedEnergyG_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ r : V → ℝ) :
    shiftedEnergyG T Φ r₀ r =
      energyG T Φ r - ∑ e ∈ T.edges, ricciCurvature T Φ r₀ e * edgeLength Φ r e := by
  rfl

/-- Reindexing the six-edge dihedral-angle times edge-length sum on a tetrahedron `σ` from
`σ.powersetCard 2` to `Fin 6`. -/
theorem sum_powersetCard_two_dihedral_mul_length {V : Type*} [DecidableEq V]
    (Φ : Finset V → ℝ) (r : V → ℝ) {σ : Finset V} (hσ : σ.card = 4) :
    ∑ e ∈ σ.powersetCard 2, tetraDihedralAngle Φ r σ e * edgeLength Φ r e =
      ∑ k : Fin 6,
        HyperidealTetrahedron.dihedralMap (tetraLengths hσ Φ r) k * tetraLengths hσ Φ r k := by
  rw [sum_powersetCard_two_eq_sum_fin6 hσ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tetraDihedralAngle_tetraEdge Φ r hσ k, edgeLength_tetraEdge Φ r hσ k]

/-- Exact tetrahedral co-volume rewrite of `energyG`:
`G(r) = 2π ∑_{e ∈ E} l_e - ∑_{σ ∈ T} (2 vol(σ) + ∑_{e ∈ σ⁽²⁾} β_{e,σ} l_e)`. -/
theorem energyG_eq_sum_covolume {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    energyG T Φ r =
      2 * Real.pi * ∑ e ∈ T.edges, edgeLength Φ r e -
        ∑ σ ∈ T.tetrahedra,
          (2 * tetraVolume Φ r σ +
            ∑ e ∈ σ.powersetCard 2, tetraDihedralAngle Φ r σ e * edgeLength Φ r e) := by
  rw [energyG_apply]
  simp_rw [ricciCurvature_apply, sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    T.sum_edges_incidentTetrahedra_eq (fun e σ ↦ tetraDihedralAngle Φ r σ e * edgeLength Φ r e),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `Fin 6`-indexed co-volume rewrite of `energyG`, directly matching the Schläfli co-volume
functional on each tetrahedron `σ ∈ T.tetrahedra`. -/
theorem energyG_eq_sum_covolume_fin6 {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    energyG T Φ r =
      2 * Real.pi * ∑ e ∈ T.edges, edgeLength Φ r e -
        ∑ σ ∈ T.tetrahedra.attach,
          (2 * HyperidealTetrahedron.volume (tetraLengths (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
            ∑ k : Fin 6,
              HyperidealTetrahedron.dihedralMap
                  (tetraLengths (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) k *
                tetraLengths (T.mem_tetrahedra_iff.mp σ.2).2 Φ r k) := by
  rw [energyG_eq_sum_covolume]
  congr 1
  rw [← Finset.sum_attach (s := T.tetrahedra)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcard : σ.1.card = 4 := (T.mem_tetrahedra_iff.mp σ.2).2
  rw [tetraVolume_of_card_eq_four Φ r hcard, sum_powersetCard_two_dihedral_mul_length Φ r hcard]

end Papers.arxiv_2309_02457
