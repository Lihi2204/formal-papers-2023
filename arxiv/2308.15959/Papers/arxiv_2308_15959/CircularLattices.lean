module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.DiscreteConjugateNets
public import PaperLib.Geometry.Euclidean.Concircular.Miquel
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Circular Lattices and Miquel Consistency

This module formalizes the geometric theory of multidimensional circular lattices (the integrable
discrete analogue of orthogonal conjugate nets) in Euclidean space under standard Lean axioms:

* Opposite-angle sum, perpendicular-bisector concurrency, and equivalence between quadrilateral
  concircularity and vanishing sum of inner products of unit-normalized adjacent edge tangents
  (`unitEdgeTangent`, `concyclic_iff_unitTangent_inner_add_eq_zero`).
* Definition of multidimensional circular lattices (`IsCircularLattice`) on `Fin N → ℤ` and their
  inclusion into discrete conjugate nets (`IsCircularLattice.isDiscreteConjugateNet`).
* Multidimensional consistency of circular lattices around an elementary $3$-cube via Miquel's
  theorem, both in general Euclidean position (`circularCube_consistency_euclidean`) and in
  non-coplanar three-dimensional general position
  (`existsUnique_circularCube_vertex_of_not_coplanar`), proving that the unique intersection point
  of the three shifted face planes simultaneously makes all three shifted quadrilaterals
  concircular.
* Genuine three-dimensional circular-cube counterexample
  (`circularCube_repeated_triplet_counterexample_fin3`) for the repeated-triplet display in
  Section 4, together with an explicit global three-dimensional circular lattice witness
  (`circularWitnessRFin3`, `circularWitnessFin3_valid`).

## Main declarations

* `Papers.arxiv_2308_15959.unitEdgeTangent`,
  `Papers.arxiv_2308_15959.unitEdgeTangent_def`,
  `Papers.arxiv_2308_15959.unitEdgeTangent_apply`,
  `Papers.arxiv_2308_15959.circularQuad_opposite_angles_add_eq_pi`,
  `Papers.arxiv_2308_15959.circularQuad_unitTangent_inner_add_eq_zero`,
  `Papers.arxiv_2308_15959.concyclic_iff_unitTangent_inner_add_eq_zero`,
  `Papers.arxiv_2308_15959.circularQuad_four_perpBisectors_iff`
* `Papers.arxiv_2308_15959.IsCircularLattice`,
  `Papers.arxiv_2308_15959.isCircularLattice_def`,
  `Papers.arxiv_2308_15959.isCircularLattice_iff`,
  `Papers.arxiv_2308_15959.IsCircularLattice.isDiscreteConjugateNet`,
  `Papers.arxiv_2308_15959.IsCircularLattice.unitTangent_inner_add_eq_zero`
* `Papers.arxiv_2308_15959.circularCube_consistency_euclidean`,
  `Papers.arxiv_2308_15959.existsUnique_circularCube_vertex_of_not_coplanar`
* `Papers.arxiv_2308_15959.circularCube_repeated_triplet_counterexample_fin3`,
  `Papers.arxiv_2308_15959.circularWitnessRFin3`,
  `Papers.arxiv_2308_15959.circularWitnessFin3_valid`

## Source correspondence

* `OCNMP_Special_1_Doliwa.tex` (`arXiv:2308.15959v1`):
  - Section 4, `\label{eq:circ-X-X}` and `\label{fig:Rib-circ}`: `unitEdgeTangent`,
    `circularQuad_opposite_angles_add_eq_pi`, `circularQuad_unitTangent_inner_add_eq_zero`,
    `concyclic_iff_unitTangent_inner_add_eq_zero`, `circularQuad_four_perpBisectors_iff`.
  - Section 4, Definition 4.1: `IsCircularLattice`, `isCircularLattice_def`,
    `isCircularLattice_iff`, `IsCircularLattice.isDiscreteConjugateNet`,
    `IsCircularLattice.unitTangent_inner_add_eq_zero`.
  - Section 4, lines 919–932 (Miquel consistency of circular lattices):
    `circularCube_consistency_euclidean`, `existsUnique_circularCube_vertex_of_not_coplanar`.

## Formalization Notes

* In Section 4, lines 927–929 (`arXiv:2308.15959v1`), the unnumbered display listing the three
  point triplets whose circumcircles concur at $\mathbf{r}^{\{a,b,c\}}$ prints
  $\{\mathbf{r}^{\{a\}}, \mathbf{r}^{\{a,b\}}, \mathbf{r}^{\{a,c\}}\}$ three times instead of the
  three distinct shifted triplets
  $\{\mathbf{r}^{\{a\}}, \mathbf{r}^{\{a,b\}}, \mathbf{r}^{\{a,c\}}\}$,
  $\{\mathbf{r}^{\{b\}}, \mathbf{r}^{\{a,b\}}, \mathbf{r}^{\{b,c\}}\}$, and
  $\{\mathbf{r}^{\{c\}}, \mathbf{r}^{\{a,c\}}, \mathbf{r}^{\{b,c\}}\}$. The theorem
  `circularCube_repeated_triplet_counterexample_fin3` exhibits a non-coplanar three-dimensional
  circular cube with two distinct points `p₁ ≠ p₂` (both distinct from `r_abc`) on the circle
  through `{r_a, r_ab, r_ac}` that do not lie in `affineSpan ℝ {r_b, r_ab, r_bc}` or
  `affineSpan ℝ {r_c, r_ac, r_bc}` and fail concircularity on both remaining shifted faces;
  `existsUnique_circularCube_vertex_of_not_coplanar` formalizes the repaired three-triplet
  concurrence and plane-intersection uniqueness.
-/

public section

namespace Papers.arxiv_2308_15959

open LatticePotential EuclideanGeometry Set AffineSubspace
open scoped Affine EuclideanSpace Real RealInnerProductSpace

section Helpers

private lemma range_vec3_eq_triple {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma quad_perm_ab {α : Type*} (r a b ab : α) :
    ({r, a, ab, b} : Set α) = {r, a, b, ab} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma norm_vsub_swap {V P : Type*} [SeminormedAddCommGroup V] [PseudoMetricSpace P]
    [NormedAddTorsor V P] (x y : P) : ‖x -ᵥ y‖ = ‖y -ᵥ x‖ := by
  rw [← neg_vsub_eq_vsub_rev y x, norm_neg]

private lemma two_zsmul_eq_of_abs_toReal_add_eq_pi {θ₁ θ₃ : Real.Angle}
    (hsum : |θ₁.toReal| + |θ₃.toReal| = Real.pi)
    (hsign : θ₃.sign = -θ₁.sign) (hne : θ₁.sign ≠ 0) :
    (2 : ℤ) • θ₁ = (2 : ℤ) • θ₃ := by
  cases hs₁ : θ₁.sign with
  | zero => exact absurd hs₁ hne
  | pos =>
    have hs₃ : θ₃.sign = -1 := by rw [hsign, hs₁]; rfl
    have h1_pos : 0 < θ₁.toReal :=
      (Real.Angle.toReal_mem_Ioo_iff_sign_pos.2 hs₁).1
    have h3_neg : θ₃.toReal < 0 := Real.Angle.toReal_neg_iff_sign_neg.2 hs₃
    rw [abs_of_pos h1_pos, abs_of_neg h3_neg] at hsum
    have hreal : θ₁.toReal = θ₃.toReal + Real.pi := by linarith
    have hang : θ₁ = θ₃ + (Real.pi : Real.Angle) := by
      have hc := congrArg (fun x : ℝ ↦ (x : Real.Angle)) hreal
      simpa only [Real.Angle.coe_add, Real.Angle.coe_toReal] using hc
    rw [hang, smul_add, Real.Angle.two_zsmul_coe_pi, add_zero]
  | neg =>
    have hs₃ : θ₃.sign = 1 := by rw [hsign, hs₁]; rfl
    have h1_neg : θ₁.toReal < 0 := Real.Angle.toReal_neg_iff_sign_neg.2 hs₁
    have h3_pos : 0 < θ₃.toReal :=
      (Real.Angle.toReal_mem_Ioo_iff_sign_pos.2 hs₃).1
    rw [abs_of_neg h1_neg, abs_of_pos h3_pos] at hsum
    have hreal : θ₃.toReal = θ₁.toReal + Real.pi := by linarith
    have hang : θ₃ = θ₁ + (Real.pi : Real.Angle) := by
      have hc := congrArg (fun x : ℝ ↦ (x : Real.Angle)) hreal
      simpa only [Real.Angle.coe_add, Real.Angle.coe_toReal] using hc
    rw [hang, smul_add, Real.Angle.two_zsmul_coe_pi, add_zero]

private lemma finrank_affineSpan_triple_of_not_collinear {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {u v w : P}
    (h : ¬ Collinear ℝ ({u, v, w} : Set P)) :
    Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set P)).direction = 2 := by
  have hind : AffineIndependent ℝ ![u, v, w] := affineIndependent_iff_not_collinear_set.2 h
  rw [direction_affineSpan, ← range_vec3_eq_triple u v w]
  exact hind.finrank_vectorSpan (Fintype.card_fin 3)

private lemma plane_eq_of_subset_of_not_collinear {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {u v w : P} {pl : AffineSubspace ℝ P} [FiniteDimensional ℝ pl.direction]
    (htri : ¬ Collinear ℝ ({u, v, w} : Set P))
    (hsub : ({u, v, w} : Set P) ⊆ (pl : Set P))
    (hdim : Module.finrank ℝ pl.direction ≤ 2) :
    affineSpan ℝ ({u, v, w} : Set P) = pl := by
  have hle : affineSpan ℝ ({u, v, w} : Set P) ≤ pl := affineSpan_le.2 hsub
  have hdir_le : (affineSpan ℝ ({u, v, w} : Set P)).direction ≤ pl.direction :=
    AffineSubspace.direction_le hle
  have hfr2 : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set P)).direction = 2 :=
    finrank_affineSpan_triple_of_not_collinear htri
  have hdir_eq : (affineSpan ℝ ({u, v, w} : Set P)).direction = pl.direction :=
    Submodule.eq_of_le_of_finrank_le hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq
    ⟨u, mem_affineSpan ℝ (by simp), hsub (by simp)⟩

private lemma not_collinear_of_concyclic_of_ne {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {S : Set P} {x y z : P} (hS : Concyclic S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set P) := by
  obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 hS.Cospherical
  exact not_collinear_of_mem_sphere_of_pairwise_ne (hs hx) (hs hy) (hs hz) hxy hxz hyz

end Helpers

section CyclicQuadrilateralCharacterization

/-- Unit-normalized directed chord vector `‖q -ᵥ p‖⁻¹ • (q -ᵥ p)` from `p` to `q`. -/
noncomputable def unitEdgeTangent {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q : P) : V :=
  ‖q -ᵥ p‖⁻¹ • (q -ᵥ p)

/-- Definitional expansion of `unitEdgeTangent`. -/
theorem unitEdgeTangent_def {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q : P) :
    unitEdgeTangent p q = ‖q -ᵥ p‖⁻¹ • (q -ᵥ p) := by rfl

/-- Pointwise evaluation of `unitEdgeTangent`. -/
@[simp, grind =]
theorem unitEdgeTangent_apply {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q : P) :
    unitEdgeTangent p q = ‖q -ᵥ p‖⁻¹ • (q -ᵥ p) := by rfl

/-- Opposite interior angles at `r_a` and `r_b` in a concircular quadrilateral
`{r, r_a, r_b, r_ab}` separated by the diagonal `line[ℝ, r, r_ab]` sum to `π`. -/
theorem circularQuad_opposite_angles_add_eq_pi {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_ab : P}
    (hcirc : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (hopp : line[ℝ, r, r_ab].SOppSide r_a r_b) :
    InnerProductGeometry.angle (r -ᵥ r_a) (r_ab -ᵥ r_a) +
      InnerProductGeometry.angle (r -ᵥ r_b) (r_ab -ᵥ r_b) = Real.pi := by
  have hcirc' : Concyclic ({r, r_a, r_ab, r_b} : Set P) := by rwa [quad_perm_ab]
  have hsum := cyclicQuad_opposite_angles_add_eq_pi hcirc' hopp
  rw [← neg_vsub_eq_vsub_rev r r_a, ← neg_vsub_eq_vsub_rev r_ab r_a,
    InnerProductGeometry.angle_neg_neg,
    ← neg_vsub_eq_vsub_rev r r_b, ← neg_vsub_eq_vsub_rev r_ab r_b,
    InnerProductGeometry.angle_neg_neg] at hsum
  exact hsum

/-- Unit-tangent inner-product identity `⟪X_a, X_b^a⟫ + ⟪X_b, X_a^b⟫ = 0` for a concircular
quadrilateral `{r, r_a, r_b, r_ab}` separated by `line[ℝ, r, r_ab]`. -/
theorem circularQuad_unitTangent_inner_add_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_ab : P}
    (hcirc : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (hopp : line[ℝ, r, r_ab].SOppSide r_a r_b) :
    ⟪unitEdgeTangent r r_a, unitEdgeTangent r_a r_ab⟫ +
      ⟪unitEdgeTangent r r_b, unitEdgeTangent r_b r_ab⟫ = 0 := by
  have hcirc' : Concyclic ({r, r_a, r_ab, r_b} : Set P) := by rwa [quad_perm_ab]
  have hinner := cyclicQuad_opposite_inner_add_eq_zero hcirc' hopp
  have hv_a : ‖r_a -ᵥ r_ab‖⁻¹ • (r_a -ᵥ r_ab) = -unitEdgeTangent r_a r_ab := by
    rw [unitEdgeTangent_apply, norm_vsub_swap r_a r_ab, ← neg_vsub_eq_vsub_rev r_ab r_a, smul_neg]
  have hv_b : ‖r_b -ᵥ r_ab‖⁻¹ • (r_b -ᵥ r_ab) = -unitEdgeTangent r_b r_ab := by
    rw [unitEdgeTangent_apply, norm_vsub_swap r_b r_ab, ← neg_vsub_eq_vsub_rev r_ab r_b, smul_neg]
  rw [hv_a, hv_b, inner_neg_right, inner_neg_right] at hinner
  change -⟪unitEdgeTangent r r_a, unitEdgeTangent r_a r_ab⟫ +
    -⟪unitEdgeTangent r r_b, unitEdgeTangent r_b r_ab⟫ = 0 at hinner
  linarith

open scoped Module.Oriented.Arbitrary in
/-- Equivalence between concircularity of a coplanar quadrilateral `{r, r_a, r_b, r_ab}` (with
`r_a, r_b` on strictly opposite sides of `line[ℝ, r, r_ab]`) and the unit-tangent orthogonality
sum `⟪X_a, X_b^a⟫ + ⟪X_b, X_a^b⟫ = 0`. -/
theorem concyclic_iff_unitTangent_inner_add_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_ab : P}
    (hcop : Coplanar ℝ ({r, r_a, r_b, r_ab} : Set P))
    (hopp : line[ℝ, r, r_ab].SOppSide r_a r_b) :
    Concyclic ({r, r_a, r_b, r_ab} : Set P) ↔
      ⟪unitEdgeTangent r r_a, unitEdgeTangent r_a r_ab⟫ +
        ⟪unitEdgeTangent r r_b, unitEdgeTangent r_b r_ab⟫ = 0 := by
  refine ⟨fun hcirc ↦ circularQuad_unitTangent_inner_add_eq_zero hcirc hopp, fun hzero ↦ ?_⟩
  have hzero' :
      ⟪‖r_a -ᵥ r‖⁻¹ • (r_a -ᵥ r), ‖r_a -ᵥ r_ab‖⁻¹ • (r_a -ᵥ r_ab)⟫ +
        ⟪‖r_b -ᵥ r‖⁻¹ • (r_b -ᵥ r), ‖r_b -ᵥ r_ab‖⁻¹ • (r_b -ᵥ r_ab)⟫ = 0 := by
    have hv_a : ‖r_a -ᵥ r_ab‖⁻¹ • (r_a -ᵥ r_ab) = -unitEdgeTangent r_a r_ab := by
      rw [unitEdgeTangent_apply, norm_vsub_swap r_a r_ab, ← neg_vsub_eq_vsub_rev r_ab r_a, smul_neg]
    have hv_b : ‖r_b -ᵥ r_ab‖⁻¹ • (r_b -ᵥ r_ab) = -unitEdgeTangent r_b r_ab := by
      rw [unitEdgeTangent_apply, norm_vsub_swap r_b r_ab, ← neg_vsub_eq_vsub_rev r_ab r_b, smul_neg]
    rw [hv_a, hv_b, inner_neg_right, inner_neg_right]
    change -⟪unitEdgeTangent r r_a, unitEdgeTangent r_a r_ab⟫ +
      -⟪unitEdgeTangent r r_b, unitEdgeTangent r_b r_ab⟫ = 0
    linarith
  have hang :
      InnerProductGeometry.angle (r_a -ᵥ r) (r_a -ᵥ r_ab) +
        InnerProductGeometry.angle (r_b -ᵥ r) (r_b -ᵥ r_ab) = Real.pi :=
    (angle_add_angle_eq_pi_iff_inner_unit_add_eq_zero _ _ _ _).2 hzero'
  have hr_ne_ab : r ≠ r_ab := by
    rintro rfl
    have hra : r_a -ᵥ r ≠ 0 := vsub_ne_zero.2 fun h ↦
      hopp.left_notMem (h ▸ left_mem_affineSpan_pair ℝ r r)
    have hrb : r_b -ᵥ r ≠ 0 := vsub_ne_zero.2 fun h ↦
      hopp.right_notMem (h ▸ left_mem_affineSpan_pair ℝ r r)
    rw [InnerProductGeometry.angle_self hra, InnerProductGeometry.angle_self hrb, add_zero] at hang
    exact Real.pi_ne_zero hang.symm
  have hncol : ¬ Collinear ℝ ({r, r_a, r_ab} : Set P) := fun hcol ↦
    hopp.left_notMem (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hr_ne_ab)
  let pl : AffineSubspace ℝ P := affineSpan ℝ ({r, r_a, r_b, r_ab} : Set P)
  have hfd_pl : FiniteDimensional ℝ pl.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdim_pl : Module.finrank ℝ pl.direction = 2 := by
    have hfr2 : Module.finrank ℝ (affineSpan ℝ ({r, r_a, r_ab} : Set P)).direction = 2 :=
      finrank_affineSpan_triple_of_not_collinear hncol
    have hle : (affineSpan ℝ ({r, r_a, r_ab} : Set P)).direction ≤ pl.direction :=
      AffineSubspace.direction_le (affineSpan_mono ℝ (by rintro x (rfl | rfl | rfl) <;> simp))
    have hle2 : Module.finrank ℝ pl.direction ≤ 2 := by
      rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]; exact hcop
    exact le_antisymm hle2 (hfr2 ▸ Submodule.finrank_mono hle)
  have : Nonempty pl := ⟨⟨r, mem_affineSpan ℝ (by simp)⟩⟩
  have : Fact (Module.finrank ℝ pl.direction = 2) := ⟨hdim_pl⟩
  let q₀ : pl := ⟨r, mem_affineSpan ℝ (by simp)⟩
  let q₁ : pl := ⟨r_a, mem_affineSpan ℝ (by simp)⟩
  let q₂ : pl := ⟨r_ab, mem_affineSpan ℝ (by simp)⟩
  let q₃ : pl := ⟨r_b, mem_affineSpan ℝ (by simp)⟩
  have hqopp : line[ℝ, q₀, q₂].SOppSide q₁ q₃ := by
    refine (Function.Injective.sOppSide_map_iff (f := pl.subtype) Subtype.coe_injective).1 ?_
    rw [AffineSubspace.map_span, Set.image_pair]; exact hopp
  have hq₁₀ : q₁ ≠ q₀ := fun h ↦ hqopp.left_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hqopp.left_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₀ : q₃ ≠ q₀ := fun h ↦ hqopp.right_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₂ : q₃ ≠ q₂ := fun h ↦ hqopp.right_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have hmap₁ : ∠ q₀ q₁ q₂ = InnerProductGeometry.angle (r_a -ᵥ r) (r_a -ᵥ r_ab) := by
    rw [← pl.subtypeₐᵢ.angle_map q₀ q₁ q₂]; change ∠ r r_a r_ab = _
    rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev r_a r, ← neg_vsub_eq_vsub_rev r_a r_ab,
      InnerProductGeometry.angle_neg_neg]
  have hmap₃ : ∠ q₀ q₃ q₂ = InnerProductGeometry.angle (r_b -ᵥ r) (r_b -ᵥ r_ab) := by
    rw [← pl.subtypeₐᵢ.angle_map q₀ q₃ q₂]; change ∠ r r_b r_ab = _
    rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev r_b r, ← neg_vsub_eq_vsub_rev r_b r_ab,
      InnerProductGeometry.angle_neg_neg]
  have hang_q : |(∡ q₀ q₁ q₂).toReal| + |(∡ q₀ q₃ q₂).toReal| = Real.pi := by
    rw [← angle_eq_abs_oangle_toReal hq₁₀.symm hq₁₂.symm,
      ← angle_eq_abs_oangle_toReal hq₃₀.symm hq₃₂.symm]
    linarith
  have hsign : (∡ q₀ q₃ q₂).sign = -(∡ q₀ q₁ q₂).sign :=
    hqopp.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ q₀ q₂)
      (right_mem_affineSpan_pair ℝ q₀ q₂)
  have hqncol : ¬ Collinear ℝ ({q₀, q₁, q₂} : Set pl) := by
    intro hcolq
    have hq₀₂ : q₀ ≠ q₂ := fun h ↦ hr_ne_ab (congrArg Subtype.val h)
    exact hqopp.left_notMem (hcolq.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hq₀₂)
  have hsign_ne : (∡ q₀ q₁ q₂).sign ≠ 0 :=
    fun h0 ↦ hqncol (oangle_sign_eq_zero_iff_collinear.1 h0)
  have h2z := two_zsmul_eq_of_abs_toReal_add_eq_pi hang_q hsign hsign_ne
  have hcosph : Cospherical ({q₀, q₁, q₃, q₂} : Set pl) :=
    cospherical_of_two_zsmul_oangle_eq_of_not_collinear h2z hqncol
  obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 hcosph
  have hsub_sphere : ({r, r_a, r_b, r_ab} : Set P) ⊆ Metric.sphere (s.center : P) s.radius := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Metric.mem_sphere.2 (Sphere.mem_coe.1 (hs (Set.mem_insert _ _)))
    · exact Metric.mem_sphere.2
        (Sphere.mem_coe.1 (hs (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Metric.mem_sphere.2 (Sphere.mem_coe.1 (hs (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    · exact Metric.mem_sphere.2 (Sphere.mem_coe.1 (hs (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))
  have hsub_pl : ({r, r_a, r_b, r_ab} : Set P) ⊆ (pl : Set P) := by
    rintro x (rfl | rfl | rfl | rfl) <;> exact mem_affineSpan ℝ (by simp)
  exact concyclic_of_subset_sphere_of_le hsub_sphere hsub_pl (le_of_eq hdim_pl)

/-- Four-side perpendicular-bisector characterization of a non-degenerate concircular
quadrilateral `{r, r_a, r_b, r_ab}`: concircularity holds if and only if `r_ab` lies in the plane
`affineSpan ℝ {r, r_a, r_b}` and the perpendicular bisectors of all four sides `[r, r_a]`,
`[r, r_b]`, `[r_a, r_ab]`, and `[r_b, r_ab]` intersect at a common center in that plane. -/
theorem circularQuad_four_perpBisectors_iff {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_ab : P} (hncol : ¬ Collinear ℝ ({r, r_a, r_b} : Set P)) :
    Concyclic ({r, r_a, r_b, r_ab} : Set P) ↔
      r_ab ∈ affineSpan ℝ ({r, r_a, r_b} : Set P) ∧
      ∃ c ∈ affineSpan ℝ ({r, r_a, r_b} : Set P),
        c ∈ AffineSubspace.perpBisector r r_a ∧
        c ∈ AffineSubspace.perpBisector r r_b ∧
        c ∈ AffineSubspace.perpBisector r_a r_ab ∧
        c ∈ AffineSubspace.perpBisector r_b r_ab := by
  rw [concyclic_four_iff_of_not_collinear hncol]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc_mem, h01, h12, h23⟩
    rw [mem_perpBisector_iff_dist_eq] at h01 h12 h23
    refine ⟨c, hc_mem, ?_, ?_, ?_, ?_⟩ <;> rw [mem_perpBisector_iff_dist_eq]
    · exact h01
    · exact h01.trans h12
    · exact h12.trans h23
    · exact h23
  · rintro ⟨c, hc_mem, hra, hrb, _, hbab⟩
    rw [mem_perpBisector_iff_dist_eq] at hra hrb hbab
    refine ⟨c, hc_mem, ?_, ?_, ?_⟩ <;> rw [mem_perpBisector_iff_dist_eq]
    · exact hra
    · exact hra.symm.trans hrb
    · exact hbab

end CyclicQuadrilateralCharacterization

section CircularLattices

/-- A multidimensional circular lattice in a Euclidean affine space `P` is a lattice map
`r : (Fin N → ℤ) → P` such that for every site `n` and every pair of distinct coordinate
directions `a ≠ b`, the four vertices of the elementary `(a, b)`-quadrilateral are concircular. -/
def IsCircularLattice {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) : Prop :=
  ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
    Concyclic
      ({r n, r (latticeShift n a), r (latticeShift n b),
        r (latticeShift (latticeShift n a) b)} : Set P)

/-- Definitional characterization of `IsCircularLattice`. -/
theorem isCircularLattice_def {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) :
    IsCircularLattice r ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        Concyclic
          ({r n, r (latticeShift n a), r (latticeShift n b),
            r (latticeShift (latticeShift n a) b)} : Set P) := Iff.rfl

/-- Pointwise characterization of `IsCircularLattice`. -/
@[simp, grind =]
theorem isCircularLattice_iff {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) :
    IsCircularLattice r ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        Concyclic
          ({r n, r (latticeShift n a), r (latticeShift n b),
            r (latticeShift (latticeShift n a) b)} : Set P) := Iff.rfl

/-- Every circular lattice is a discrete conjugate net over `ℝ`. -/
theorem IsCircularLattice.isDiscreteConjugateNet {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {N : ℕ}
    {r : (Fin N → ℤ) → P} (h : IsCircularLattice r) :
    IsDiscreteConjugateNet (K := ℝ) r :=
  (isDiscreteConjugateNet_iff r).mpr fun a b n hab ↦ (h a b n hab).Coplanar

/-- On any elementary quadrilateral of a circular lattice where `r(n + e_a)` and `r(n + e_b)` lie
on strictly opposite sides of the diagonal `line[ℝ, r n, r(n + e_a + e_b)]`, the unit-normalized
edge tangents satisfy `⟪X_a, X_b^a⟫ + ⟪X_b, X_a^b⟫ = 0`. -/
theorem IsCircularLattice.unitTangent_inner_add_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {N : ℕ}
    {r : (Fin N → ℤ) → P} (h : IsCircularLattice r) {a b : Fin N} {n : Fin N → ℤ}
    (hab : a ≠ b)
    (hopp : line[ℝ, r n, r (latticeShift (latticeShift n a) b)].SOppSide
      (r (latticeShift n a)) (r (latticeShift n b))) :
    ⟪unitEdgeTangent (r n) (r (latticeShift n a)),
        unitEdgeTangent (r (latticeShift n a)) (r (latticeShift (latticeShift n a) b))⟫ +
      ⟪unitEdgeTangent (r n) (r (latticeShift n b)),
        unitEdgeTangent (r (latticeShift n b)) (r (latticeShift (latticeShift n b) a))⟫ = 0 := by
  rw [latticeShift_comm n b a]
  exact circularQuad_unitTangent_inner_add_eq_zero (h a b n hab) hopp

end CircularLattices

section MiquelConsistency

/-- Multidimensional consistency of circular lattices around an elementary `(a, b, c)`-cube in an
arbitrary Euclidean affine space: if the three initial faces `{r, r_a, r_b, r_ab}`,
`{r, r_a, r_c, r_ac}`, and `{r, r_b, r_c, r_bc}` are concircular in generic position, there exists
a fourth vertex `r_abc` simultaneously making all three shifted faces `{r_a, r_ab, r_ac, r_abc}`,
`{r_b, r_ab, r_bc, r_abc}`, and `{r_c, r_ac, r_bc, r_abc}` concircular. -/
theorem circularCube_consistency_euclidean {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (h_bc : Concyclic ({r, r_b, r_c, r_bc} : Set P))
    (h_base : ¬ Concyclic ({r, r_a, r_b, r_c} : Set P))
    (hra : r_a ≠ r) (hrb : r_b ≠ r) (hrc : r_c ≠ r)
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (hrbc : r_bc ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b)
    (ha₂ : r_ac ≠ r_a) (hc₁ : r_ac ≠ r_c)
    (hb₂ : r_bc ≠ r_b) (hc₂ : r_bc ≠ r_c)
    (h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P))
    (h_triB : ¬ Collinear ℝ ({r_b, r_ab, r_bc} : Set P))
    (h_triC : ¬ Collinear ℝ ({r_c, r_ac, r_bc} : Set P)) :
    ∃ r_abc : P,
      Concyclic ({r_a, r_ab, r_ac, r_abc} : Set P) ∧
      Concyclic ({r_b, r_ab, r_bc, r_abc} : Set P) ∧
      Concyclic ({r_c, r_ac, r_bc, r_abc} : Set P) :=
  miquel_theorem_euclidean h_ab h_ac h_bc h_base hra hrb hrc hrab hrac hrbc
    ha₁ hb₁ ha₂ hc₁ hb₂ hc₂ h_triA h_triB h_triC

private lemma top_face_not_collinear_aux {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (ha₁ : r_ab ≠ r_a) (ha₂ : r_ac ≠ r_a) :
    ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P) := by
  intro hcol
  apply h3d
  have hra : r_a ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have hncol1 : ¬ Collinear ℝ ({r, r_a, r_ab} : Set P) :=
    not_collinear_of_concyclic_of_ne h_ab (by simp) (by simp) (by simp)
      hra.symm hrab.symm ha₁.symm
  have hncol2 : ¬ Collinear ℝ ({r, r_a, r_ac} : Set P) :=
    not_collinear_of_concyclic_of_ne h_ac (by simp) (by simp) (by simp)
      hra.symm hrac.symm ha₂.symm
  let pl := affineSpan ℝ ({r, r_a, r_ab} : Set P)
  have hfd_pl : FiniteDimensional ℝ pl.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdim_pl : Module.finrank ℝ pl.direction ≤ 2 :=
    le_of_eq (finrank_affineSpan_triple_of_not_collinear hncol1)
  have hac_pl : r_ac ∈ pl := affineSpan_mono ℝ (by rintro x (rfl | rfl) <;> simp)
    (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha₁.symm)
  have hpl_eq : affineSpan ℝ ({r, r_a, r_ac} : Set P) = pl :=
    plane_eq_of_subset_of_not_collinear hncol2
      (by rintro x (rfl | rfl | rfl)
          · exact mem_affineSpan ℝ (by simp)
          · exact mem_affineSpan ℝ (by simp)
          · exact hac_pl) hdim_pl
  have hb_mem : r_b ∈ pl := (concyclic_four_iff r r_a r_ab r_b).1
    (h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol1
  have hc_mem : r_c ∈ pl := by
    rw [← hpl_eq]
    exact (concyclic_four_iff r r_a r_ac r_c).1
      (h_ac.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol2
  have hle : vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P) ≤ pl.direction := by
    rw [← direction_affineSpan ℝ ({r, r_a, r_b, r_c} : Set P)]
    exact AffineSubspace.direction_le (affineSpan_le.2 (by
      rintro x (rfl | rfl | rfl | rfl)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact hb_mem
      · exact hc_mem))
  have : FiniteDimensional ℝ (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P)) :=
    Submodule.finiteDimensional_of_le hle
  exact coplanar_iff_finrank_le_two.2 ((Submodule.finrank_mono hle).trans hdim_pl)

private lemma base_notMem_top_plane_aux {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (ha₁ : r_ab ≠ r_a) (ha₂ : r_ac ≠ r_a) :
    r ∉ affineSpan ℝ ({r_a, r_ab, r_ac} : Set P) := by
  intro hr_pl
  apply h3d
  have hra : r_a ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P) :=
    top_face_not_collinear_aux h3d h_ab h_ac hrab hrac ha₁ ha₂
  let plA := affineSpan ℝ ({r_a, r_ab, r_ac} : Set P)
  have hfdA : FiniteDimensional ℝ plA.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdimA : Module.finrank ℝ plA.direction ≤ 2 :=
    le_of_eq (finrank_affineSpan_triple_of_not_collinear h_triA)
  have hncol1 : ¬ Collinear ℝ ({r, r_a, r_ab} : Set P) :=
    not_collinear_of_concyclic_of_ne h_ab (by simp) (by simp) (by simp)
      hra.symm hrab.symm ha₁.symm
  have hncol2 : ¬ Collinear ℝ ({r, r_a, r_ac} : Set P) :=
    not_collinear_of_concyclic_of_ne h_ac (by simp) (by simp) (by simp)
      hra.symm hrac.symm ha₂.symm
  have hpl1 : affineSpan ℝ ({r, r_a, r_ab} : Set P) = plA :=
    plane_eq_of_subset_of_not_collinear hncol1
      (by rintro x (rfl | rfl | rfl)
          · exact hr_pl
          · exact mem_affineSpan ℝ (by simp)
          · exact mem_affineSpan ℝ (by simp)) hdimA
  have hpl2 : affineSpan ℝ ({r, r_a, r_ac} : Set P) = plA :=
    plane_eq_of_subset_of_not_collinear hncol2
      (by rintro x (rfl | rfl | rfl)
          · exact hr_pl
          · exact mem_affineSpan ℝ (by simp)
          · exact mem_affineSpan ℝ (by simp)) hdimA
  have hb_mem : r_b ∈ plA := by
    rw [← hpl1]
    exact (concyclic_four_iff r r_a r_ab r_b).1
      (h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol1
  have hc_mem : r_c ∈ plA := by
    rw [← hpl2]
    exact (concyclic_four_iff r r_a r_ac r_c).1
      (h_ac.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol2
  have hle : vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P) ≤ plA.direction := by
    rw [← direction_affineSpan ℝ ({r, r_a, r_b, r_c} : Set P)]
    exact AffineSubspace.direction_le (affineSpan_le.2 (by
      rintro x (rfl | rfl | rfl | rfl)
      · exact hr_pl
      · exact mem_affineSpan ℝ (by simp)
      · exact hb_mem
      · exact hc_mem))
  have : FiniteDimensional ℝ (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P)) :=
    Submodule.finiteDimensional_of_le hle
  exact coplanar_iff_finrank_le_two.2 ((Submodule.finrank_mono hle).trans hdimA)

private lemma top_planes_ne_aux {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b) (ha₂ : r_ac ≠ r_a) :
    affineSpan ℝ ({r_a, r_ab, r_ac} : Set P) ≠ affineSpan ℝ ({r_b, r_ab, r_bc} : Set P) := by
  intro hpl_eq
  have hab : r_a ≠ r_b := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P) :=
    top_face_not_collinear_aux h3d h_ab h_ac hrab hrac ha₁ ha₂
  let plA := affineSpan ℝ ({r_a, r_ab, r_ac} : Set P)
  have hfdA : FiniteDimensional ℝ plA.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdimA : Module.finrank ℝ plA.direction ≤ 2 :=
    le_of_eq (finrank_affineSpan_triple_of_not_collinear h_triA)
  have hncol_ab : ¬ Collinear ℝ ({r_a, r_b, r_ab} : Set P) :=
    not_collinear_of_concyclic_of_ne h_ab (by simp) (by simp) (by simp) hab ha₁.symm hb₁.symm
  have hrb_plA : r_b ∈ plA := by
    change r_b ∈ affineSpan ℝ ({r_a, r_ab, r_ac} : Set P)
    rw [hpl_eq]
    exact mem_affineSpan ℝ (by simp)
  have hpl_ab : affineSpan ℝ ({r_a, r_b, r_ab} : Set P) = plA :=
    plane_eq_of_subset_of_not_collinear hncol_ab
      (by rintro x (rfl | rfl | rfl)
          · exact mem_affineSpan ℝ (by simp)
          · exact hrb_plA
          · exact mem_affineSpan ℝ (by simp)) hdimA
  have hr_mem : r ∈ affineSpan ℝ ({r_a, r_b, r_ab} : Set P) :=
    (concyclic_four_iff r_a r_b r_ab r).1
      (h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol_ab
  have hr_plA : r ∈ affineSpan ℝ ({r_a, r_ab, r_ac} : Set P) := by
    change r ∈ plA; rw [← hpl_ab]; exact hr_mem
  exact base_notMem_top_plane_aux h3d h_ab h_ac hrab hrac ha₁ ha₂ hr_plA

private lemma not_mem_line_bc_of_not_coplanar {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (h_bc : Concyclic ({r, r_b, r_c, r_bc} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (hrbc : r_bc ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b)
    (ha₂ : r_ac ≠ r_a) (hc₁ : r_ac ≠ r_c)
    (hb₂ : r_bc ≠ r_b) (hc₂ : r_bc ≠ r_c) :
    r_bc ∉ line[ℝ, r_ab, r_ac] := by
  intro hrbc_line
  have h3d_b : ¬ Coplanar ℝ ({r, r_b, r_a, r_c} : Set P) := fun h ↦ h3d
    (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h3d_c : ¬ Coplanar ℝ ({r, r_c, r_a, r_b} : Set P) := fun h ↦ h3d
    (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h_triA := top_face_not_collinear_aux h3d h_ab h_ac hrab hrac ha₁ ha₂
  have h_triB := top_face_not_collinear_aux h3d_b
    (h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) h_bc hrab hrbc hb₁ hb₂
  have h_triC := top_face_not_collinear_aux h3d_c
    (h_ac.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
    (h_bc.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) hrac hrbc hc₁ hc₂
  have hab_ne_ac : r_ab ≠ r_ac := fun h ↦ h_triA (by
    have hset : ({r_a, r_ab, r_ac} : Set P) = {r_a, r_ab} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact collinear_pair ℝ r_a r_ab)
  have hab_ne_bc : r_ab ≠ r_bc := fun h ↦ h_triB (by
    have hset : ({r_b, r_ab, r_bc} : Set P) = {r_b, r_ab} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact collinear_pair ℝ r_b r_ab)
  have hac_ne_bc : r_ac ≠ r_bc := fun h ↦ h_triC (by
    have hset : ({r_c, r_ac, r_bc} : Set P) = {r_c, r_ac} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact collinear_pair ℝ r_c r_ac)
  have hra : r_a ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have hrb : r_b ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_a} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_a).coplanar_insert r_c)
  have hrc : r_c ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_b ({r, r_a} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_a).coplanar_insert r_b)
  have hab : r_a ≠ r_b := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have hac : r_a ≠ r_c := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_b ({r, r_c} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_c).coplanar_insert r_b)
  have hbc : r_b ≠ r_c := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_a ({r, r_c} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_c).coplanar_insert r_a)
  have hr_not_line : r ∉ line[ℝ, r_ab, r_ac] := fun hr_mem ↦
    base_notMem_top_plane_aux h3d h_ab h_ac hrab hrac ha₁ ha₂
      (affineSpan_mono ℝ (by rintro x (rfl | rfl) <;> simp) hr_mem)
  obtain ⟨f, hf_eq⟩ : ∃ f : P → P, f = inversion r 1 := ⟨_, rfl⟩
  have hf_inv : Function.Involutive f := hf_eq ▸ inversion_inversion r one_ne_zero
  have hcirc_inv : Concyclic ({r, f r_ab, f r_ac, f r_bc} : Set P) := by
    have hc := concyclic_insert_inversion_line r r_ab r_ac 1 hr_not_line
    rw [← hf_eq] at hc
    exact hc.subset (by
      rintro x (rfl | rfl | rfl | rfl)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨r_ab, left_mem_affineSpan_pair _ _ _, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨r_ac, right_mem_affineSpan_pair _ _ _, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨r_bc, hrbc_line, rfl⟩)
  have hncol_inv3 : ¬ Collinear ℝ ({f r_ab, f r_ac, f r_bc} : Set P) :=
    not_collinear_of_concyclic_of_ne hcirc_inv (by simp) (by simp) (by simp)
      (fun h ↦ hab_ne_ac (hf_inv.injective h))
      (fun h ↦ hab_ne_bc (hf_inv.injective h))
      (fun h ↦ hac_ne_bc (hf_inv.injective h))
  have hr_mem_inv3 : r ∈ affineSpan ℝ ({f r_ab, f r_ac, f r_bc} : Set P) :=
    (concyclic_four_iff (f r_ab) (f r_ac) (f r_bc) r).1
      (hcirc_inv.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) |>.2.resolve_left hncol_inv3
  have hmem_inv_line : ∀ {u v uv : P}, Concyclic ({r, u, v, uv} : Set P) →
      u ≠ v → u ≠ r → v ≠ r → uv ≠ r → f uv ∈ line[ℝ, f u, f v] := by
    intro u v uv hcirc huv hur hvr huvr
    have hcol := collinear_inversion_sdiff_of_mem (r := 1) hcirc (Set.mem_insert r _)
    rw [← hf_eq] at hcol
    exact hcol.mem_affineSpan_of_mem_of_ne ⟨u, ⟨by simp, hur⟩, rfl⟩ ⟨v, ⟨by simp, hvr⟩, rfl⟩
      ⟨uv, ⟨by simp, huvr⟩, rfl⟩ (fun h ↦ huv (hf_inv.injective h))
  let pl' := affineSpan ℝ ({f r_a, f r_b, f r_c} : Set P)
  have hfd_pl' : FiniteDimensional ℝ pl'.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdim_pl' : Module.finrank ℝ pl'.direction ≤ 2 := by
    rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
    exact (collinear_pair ℝ (f r_b) (f r_c)).coplanar_insert (f r_a)
  have hsub_inv : ({f r_ab, f r_ac, f r_bc} : Set P) ⊆ (pl' : Set P) := by
    rintro x (rfl | rfl | rfl)
    · exact affineSpan_mono ℝ (by rintro y (rfl | rfl) <;> simp)
        (hmem_inv_line h_ab hab hra hrb hrab)
    · exact affineSpan_mono ℝ (by rintro y (rfl | rfl) <;> simp)
        (hmem_inv_line h_ac hac hra hrc hrac)
    · exact affineSpan_mono ℝ (by rintro y (rfl | rfl) <;> simp)
        (hmem_inv_line h_bc hbc hrb hrc hrbc)
  have hpl'_eq : affineSpan ℝ ({f r_ab, f r_ac, f r_bc} : Set P) = pl' :=
    plane_eq_of_subset_of_not_collinear hncol_inv3 hsub_inv hdim_pl'
  have hr_pl' : r ∈ pl' := by rw [← hpl'_eq]; exact hr_mem_inv3
  have hmaps : Set.MapsTo f pl' pl' := hf_eq ▸ mapsTo_inversion_affineSubspace_of_mem (R :=
    1) hr_pl'
  have hle_base : vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P) ≤ pl'.direction := by
    rw [← direction_affineSpan ℝ ({r, r_a, r_b, r_c} : Set P)]
    exact AffineSubspace.direction_le (affineSpan_le.2 (by
      intro x hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact hr_pl'
      · rw [← hf_inv r_a]; exact hmaps (mem_affineSpan ℝ (by simp))
      · rw [← hf_inv r_b]; exact hmaps (mem_affineSpan ℝ (by simp))
      · rw [← hf_inv r_c]; exact hmaps (mem_affineSpan ℝ (by simp))))
  have : FiniteDimensional ℝ (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P)) :=
    Submodule.finiteDimensional_of_le hle_base
  exact h3d (coplanar_iff_finrank_le_two.2 ((Submodule.finrank_mono hle_base).trans hdim_pl'))

private lemma inter_planes_eq_line_aux {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {Q₁ Q₂ : AffineSubspace ℝ P} [FiniteDimensional ℝ Q₁.direction]
    [FiniteDimensional ℝ Q₂.direction]
    (hd₁ : Module.finrank ℝ Q₁.direction = 2) (hd₂ : Module.finrank ℝ Q₂.direction = 2)
    (hne : Q₁ ≠ Q₂) {p q : P} (hpq : p ≠ q)
    (hp₁ : p ∈ Q₁) (hq₁ : q ∈ Q₁) (hp₂ : p ∈ Q₂) (hq₂ : q ∈ Q₂) :
    Q₁ ⊓ Q₂ = line[ℝ, p, q] := by
  let L := line[ℝ, p, q]
  have hL_le : L ≤ Q₁ ⊓ Q₂ := le_inf
    (affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption))
    (affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption))
  have hfd_inf : FiniteDimensional ℝ (Q₁ ⊓ Q₂).direction :=
    Submodule.finiteDimensional_of_le (AffineSubspace.direction_le inf_le_left)
  have hdir_lt : Module.finrank ℝ (Q₁ ⊓ Q₂).direction < 2 := by
    by_contra! hge
    have heq₁ : (Q₁ ⊓ Q₂).direction = Q₁.direction :=
      Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le inf_le_left) (by omega)
    have heq₂ : (Q₁ ⊓ Q₂).direction = Q₂.direction :=
      Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le inf_le_right) (by omega)
    exact hne (AffineSubspace.ext_of_direction_eq (heq₁.symm.trans heq₂) ⟨p, hp₁, hp₂⟩)
  have hind : AffineIndependent ℝ ![p, q] := affineIndependent_of_ne ℝ hpq
  have hrng : Set.range ![p, q] = ({p, q} : Set P) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hdimL : Module.finrank ℝ L.direction = 1 := by
    rw [direction_affineSpan, ← hrng, hind.finrank_vectorSpan (Fintype.card_fin 2)]
  exact (AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hL_le) (by omega))
    ⟨p, left_mem_affineSpan_pair ℝ p q, hp₁, hp₂⟩).symm

/-- **Three-dimensional Miquel consistency and three-plane intersection uniqueness for circular
lattices**: when `{r, r_a, r_b, r_c}` is non-coplanar and the three initial faces
`{r, r_a, r_b, r_ab}`, `{r, r_a, r_c, r_ac}`, and `{r, r_b, r_c, r_bc}` are concircular with
distinct edge endpoints, the three shifted planes `affineSpan ℝ {r_a, r_ab, r_ac}`,
`affineSpan ℝ {r_b, r_ab, r_bc}`, and `affineSpan ℝ {r_c, r_ac, r_bc}` intersect in a **unique**
point `r_abc`, and that point simultaneously makes all three shifted quadrilaterals
`{r_a, r_ab, r_ac, r_abc}`, `{r_b, r_ab, r_bc, r_abc}`, and `{r_c, r_ac, r_bc, r_abc}`
concircular. -/
theorem existsUnique_circularCube_vertex_of_not_coplanar {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (h_bc : Concyclic ({r, r_b, r_c, r_bc} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (hrbc : r_bc ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b)
    (ha₂ : r_ac ≠ r_a) (hc₁ : r_ac ≠ r_c)
    (hb₂ : r_bc ≠ r_b) (hc₂ : r_bc ≠ r_c) :
    ∃! r_abc : P,
      (r_abc ∈ affineSpan ℝ ({r_a, r_ab, r_ac} : Set P) ∧
        r_abc ∈ affineSpan ℝ ({r_b, r_ab, r_bc} : Set P) ∧
        r_abc ∈ affineSpan ℝ ({r_c, r_ac, r_bc} : Set P)) ∧
      Concyclic ({r_a, r_ab, r_ac, r_abc} : Set P) ∧
      Concyclic ({r_b, r_ab, r_bc, r_abc} : Set P) ∧
      Concyclic ({r_c, r_ac, r_bc, r_abc} : Set P) := by
  obtain ⟨r_abc, hMA, hMB, hMC⟩ := miquel_theorem_euclidean_of_not_coplanar
    h3d h_ab h_ac h_bc hrab hrac hrbc ha₁ hb₁ ha₂ hc₁ hb₂ hc₂
  have h3d_b : ¬ Coplanar ℝ ({r, r_b, r_a, r_c} : Set P) := fun h ↦ h3d
    (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h3d_c : ¬ Coplanar ℝ ({r, r_c, r_a, r_b} : Set P) := fun h ↦ h3d
    (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h_ab' : Concyclic ({r, r_b, r_a, r_ab} : Set P) :=
    h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)
  have h_ac' : Concyclic ({r, r_c, r_a, r_ac} : Set P) :=
    h_ac.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)
  have h_bc' : Concyclic ({r, r_c, r_b, r_bc} : Set P) :=
    h_bc.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)
  have h_triA := top_face_not_collinear_aux h3d h_ab h_ac hrab hrac ha₁ ha₂
  have h_triB := top_face_not_collinear_aux h3d_b h_ab' h_bc hrab hrbc hb₁ hb₂
  have h_triC := top_face_not_collinear_aux h3d_c h_ac' h_bc' hrac hrbc hc₁ hc₂
  let plA := affineSpan ℝ ({r_a, r_ab, r_ac} : Set P)
  let plB := affineSpan ℝ ({r_b, r_ab, r_bc} : Set P)
  let plC := affineSpan ℝ ({r_c, r_ac, r_bc} : Set P)
  have hmA : r_abc ∈ plA := (concyclic_four_iff r_a r_ab r_ac r_abc).1 hMA |>.2.resolve_left
    h_triA
  have hmB : r_abc ∈ plB := (concyclic_four_iff r_b r_ab r_bc r_abc).1 hMB |>.2.resolve_left
    h_triB
  have hmC : r_abc ∈ plC := (concyclic_four_iff r_c r_ac r_bc r_abc).1 hMC |>.2.resolve_left
    h_triC
  suffices huniq_planes : ∀ p : P, p ∈ plA → p ∈ plB → p ∈ plC → p = r_abc by
    exact ⟨r_abc, ⟨⟨hmA, hmB, hmC⟩, hMA, hMB, hMC⟩,
      fun p ⟨⟨hpA, hpB, hpC⟩, _⟩ ↦ huniq_planes p hpA hpB hpC⟩
  intro p hpA hpB hpC
  by_contra hp_ne
  have hplAB : plA ≠ plB := top_planes_ne_aux h3d h_ab h_ac hrab hrac ha₁ hb₁ ha₂
  have hplAC : plA ≠ plC := by
    intro heq
    have h3d_ac : ¬ Coplanar ℝ ({r, r_a, r_c, r_b} : Set P) := fun h ↦ h3d
      (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
    have h1 : affineSpan ℝ ({r_a, r_ac, r_ab} : Set P) = plA := by
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact top_planes_ne_aux (r_bc := r_bc) h3d_ac h_ac h_ab hrac hrab ha₂ hc₁ ha₁
      (by rw [h1, heq])
  have hplBC : plB ≠ plC := by
    intro heq
    have h3d_bc : ¬ Coplanar ℝ ({r, r_b, r_c, r_a} : Set P) := fun h ↦ h3d
      (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
    have h1 : affineSpan ℝ ({r_b, r_bc, r_ab} : Set P) = plB := by
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h2 : affineSpan ℝ ({r_c, r_bc, r_ac} : Set P) = plC := by
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact top_planes_ne_aux (r_bc := r_ac) h3d_bc h_bc h_ab' hrbc hrab hb₂ hc₂ hb₁
      (by rw [h1, h2, heq])
  have hfdA : FiniteDimensional ℝ plA.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hfdB : FiniteDimensional ℝ plB.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hfdC : FiniteDimensional ℝ plC.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdA : Module.finrank ℝ plA.direction = 2 := finrank_affineSpan_triple_of_not_collinear h_triA
  have hdB : Module.finrank ℝ plB.direction = 2 := finrank_affineSpan_triple_of_not_collinear h_triB
  have hdC : Module.finrank ℝ plC.direction = 2 := finrank_affineSpan_triple_of_not_collinear h_triC
  have hAB_L := inter_planes_eq_line_aux hdA hdB hplAB hp_ne hpA hmA hpB hmB
  have hAC_L := inter_planes_eq_line_aux hdA hdC hplAC hp_ne hpA hmA hpC hmC
  have hBC_L := inter_planes_eq_line_aux hdB hdC hplBC hp_ne hpB hmB hpC hmC
  have hrab_L : r_ab ∈ line[ℝ, p, r_abc] := by
    rw [← hAB_L]; exact ⟨mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp)⟩
  have hrac_L : r_ac ∈ line[ℝ, p, r_abc] := by
    rw [← hAC_L]; exact ⟨mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp)⟩
  have hrbc_L : r_bc ∈ line[ℝ, p, r_abc] := by
    rw [← hBC_L]; exact ⟨mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp)⟩
  have hab_ne_ac : r_ab ≠ r_ac := fun h ↦ h_triA (by
    have hset : ({r_a, r_ab, r_ac} : Set P) = {r_a, r_ab} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact collinear_pair ℝ r_a r_ab)
  have hcol_L : Collinear ℝ ({r_ab, r_ac, r_bc} : Set P) := by
    have : FiniteDimensional ℝ (line[ℝ, p, r_abc] : AffineSubspace ℝ P).direction := by
      rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
    have hle : vectorSpan ℝ ({r_ab, r_ac, r_bc} : Set P) ≤
        (line[ℝ, p, r_abc] : AffineSubspace ℝ P).direction := by
      rw [← direction_affineSpan]
      exact AffineSubspace.direction_le
        (affineSpan_le.2 (by rintro x (rfl | rfl | rfl) <;> assumption))
    have : FiniteDimensional ℝ (vectorSpan ℝ ({r_ab, r_ac, r_bc} : Set P)) :=
      Submodule.finiteDimensional_of_le hle
    have hd1 : Module.finrank ℝ (line[ℝ, p, r_abc] : AffineSubspace ℝ P).direction ≤ 1 := by
      rw [direction_affineSpan, ← collinear_iff_finrank_le_one]
      exact collinear_pair ℝ p r_abc
    exact collinear_iff_finrank_le_one.2 ((Submodule.finrank_mono hle).trans hd1)
  exact not_mem_line_bc_of_not_coplanar h3d h_ab h_ac h_bc hrab hrac hrbc ha₁ hb₁ ha₂ hc₁ hb₂ hc₂
    (hcol_L.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab_ne_ac)

end MiquelConsistency

section CounterexampleAndWitness

/-- Genuine three-dimensional circular-cube counterexample for the repeated-triplet display in
Section 4, lines 927–929: on the non-coplanar unit circular cube in `EuclideanSpace ℝ (Fin 3)`,
the two distinct points `p₁ = !₂[1, 6 / 5, 3 / 5]` and `p₂ = !₂[1, 3 / 5, 6 / 5]` (both distinct
from the unique Miquel point `r_abc = !₂[1, 1, 1]`) lie on the circle through `{r_a, r_ab, r_ac}`,
yet neither lies in `affineSpan ℝ {r_b, r_ab, r_bc}` or `affineSpan ℝ {r_c, r_ac, r_bc}` and
neither makes `{r_b, r_ab, r_bc, p}` or `{r_c, r_ac, r_bc, p}` concircular. -/
theorem circularCube_repeated_triplet_counterexample_fin3 :
    let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let r_a : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let r_b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let r_c : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let r_ab : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    let r_ac : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
    let r_bc : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 1]
    let r_abc : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 6 / 5, 3 / 5]
    let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, 3 / 5, 6 / 5]
    ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_a, r_b, r_ab} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_a, r_c, r_ac} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_b, r_c, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    p₁ ≠ p₂ ∧ p₁ ≠ r_abc ∧ p₂ ≠ r_abc ∧
    Concyclic ({r_a, r_ab, r_ac, p₁} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r_a, r_ab, r_ac, p₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    p₁ ∉ affineSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    p₂ ∉ affineSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Concyclic ({r_b, r_ab, r_bc, p₁} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Concyclic ({r_b, r_ab, r_bc, p₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Concyclic ({r_c, r_ac, r_bc, p₁} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Concyclic ({r_c, r_ac, r_bc, p₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro r r_a r_b r_c r_ab r_ac r_bc r_abc p₁ p₂
  obtain ⟨h3d, h_ab, h_ac, h_bc, _, _, _⟩ := miquel_euclidean_cube_witness_fin3
  change ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) at h3d
  change Concyclic ({r, r_a, r_b, r_ab} : Set (EuclideanSpace ℝ (Fin 3))) at h_ab
  change Concyclic ({r, r_a, r_c, r_ac} : Set (EuclideanSpace ℝ (Fin 3))) at h_ac
  change Concyclic ({r, r_b, r_c, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) at h_bc
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [p₁, p₂] at h1
  have hp1_abc : p₁ ≠ r_abc := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [p₁, r_abc] at h1
  have hp2_abc : p₂ ≠ r_abc := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [p₂, r_abc] at h1
  have hcirc_p : ∀ q : EuclideanSpace ℝ (Fin 3),
      q 0 = 1 → (q 1 - 1 / 2) ^ 2 + (q 2 - 1 / 2) ^ 2 = 1 / 2 →
      Concyclic ({r_a, r_ab, r_ac, q} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro q hq0 hq_rad
    let pl := affineSpan ℝ ({r_a, r_ab, r_ac} : Set (EuclideanSpace ℝ (Fin 3)))
    have hq_eq : q = (q 1 • (r_ab -ᵥ r_a) + q 2 • (r_ac -ᵥ r_a)) +ᵥ r_a := by
      ext i; fin_cases i <;> simp [r_a, r_ab, r_ac, hq0]
    have hq_pl : q ∈ pl := hq_eq ▸ AffineSubspace.vadd_mem_of_mem_direction
      (pl.direction.add_mem
        (pl.direction.smul_mem _ (vsub_mem_direction (mem_affineSpan ℝ (by simp))
          (mem_affineSpan ℝ (by simp))))
        (pl.direction.smul_mem _ (vsub_mem_direction (mem_affineSpan ℝ (by simp))
          (mem_affineSpan ℝ (by simp)))))
      (mem_affineSpan ℝ (by simp))
    have hfd_pl : FiniteDimensional ℝ pl.direction := by
      rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
    have hdim_pl : Module.finrank ℝ pl.direction ≤ 2 := by
      rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
      exact (collinear_pair ℝ r_ab r_ac).coplanar_insert r_a
    refine concyclic_of_subset_sphere_of_le (c := !₂[1, 1 / 2, 1 / 2]) (R := √(1 / 2)) ?_
      (by intro x hx; rcases hx with hx | hx | hx | hx <;> rw [hx]
          · exact mem_affineSpan ℝ (by simp)
          · exact mem_affineSpan ℝ (by simp)
          · exact mem_affineSpan ℝ (by simp)
          · exact hq_pl) hdim_pl
    intro x hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_a, Fin.sum_univ_three]; norm_num
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_ab, Fin.sum_univ_three]; norm_num
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_ac, Fin.sum_univ_three]; norm_num
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      suffices √((q 1 - 1 / 2) ^ 2 + (q 2 - 1 / 2) ^ 2) = √(1 / 2) by
        simpa [Fin.sum_univ_three, hq0] using this
      rw [hq_rad]
  have hB_coord : ∀ x ∈ affineSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))),
      x 1 = 1 := by
    intro x hx
    have hv : x -ᵥ r_b ∈ vectorSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← direction_affineSpan]
      exact vsub_mem_direction hx (mem_affineSpan ℝ (by simp))
    have hle : vectorSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ≤
        LinearMap.ker ((EuclideanSpace.proj (1 : Fin 3)).toLinearMap :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨u, hu, v, hv', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp [r_b, r_ab, r_bc]
    have h0 : (x -ᵥ r_b) 1 = 0 := hle hv
    simp [r_b] at h0; linarith
  have hC_coord : ∀ x ∈ affineSpan ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))),
      x 2 = 1 := by
    intro x hx
    have hv : x -ᵥ r_c ∈ vectorSpan ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← direction_affineSpan]
      exact vsub_mem_direction hx (mem_affineSpan ℝ (by simp))
    have hle : vectorSpan ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ≤
        LinearMap.ker ((EuclideanSpace.proj (2 : Fin 3)).toLinearMap :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨u, hu, v, hv', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp [r_c, r_ac, r_bc]
    have h0 : (x -ᵥ r_c) 2 = 0 := hle hv
    simp [r_c] at h0; linarith
  have h3d_b : ¬ Coplanar ℝ ({r, r_b, r_a, r_c} : Set (EuclideanSpace ℝ (Fin 3))) := fun h ↦
    h3d (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h3d_c : ¬ Coplanar ℝ ({r, r_c, r_a, r_b} : Set (EuclideanSpace ℝ (Fin 3))) := fun h ↦
    h3d (h.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
  have h_triB : ¬ Collinear ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    top_face_not_collinear_aux h3d_b
      (h_ab.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) h_bc
      (fun h ↦ by have h0 := congrArg (· 0) h; norm_num [r_ab, r] at h0)
      (fun h ↦ by have h1 := congrArg (· 1) h; norm_num [r_bc, r] at h1)
      (fun h ↦ by have h0 := congrArg (· 0) h; norm_num [r_ab, r_b] at h0)
      (fun h ↦ by have h2 := congrArg (· 2) h; norm_num [r_bc, r_b] at h2)
  have h_triC : ¬ Collinear ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    top_face_not_collinear_aux h3d_c
      (h_ac.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
      (h_bc.subset (by rintro x (rfl | rfl | rfl | rfl) <;> simp))
      (fun h ↦ by have h0 := congrArg (· 0) h; norm_num [r_ac, r] at h0)
      (fun h ↦ by have h1 := congrArg (· 1) h; norm_num [r_bc, r] at h1)
      (fun h ↦ by have h0 := congrArg (· 0) h; norm_num [r_ac, r_c] at h0)
      (fun h ↦ by have h1 := congrArg (· 1) h; norm_num [r_bc, r_c] at h1)
  have hp1_notB : p₁ ∉ affineSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun hm ↦ by have h := hB_coord p₁ hm; norm_num [p₁] at h
  have hp2_notB : p₂ ∉ affineSpan ℝ ({r_b, r_ab, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun hm ↦ by have h := hB_coord p₂ hm; norm_num [p₂] at h
  have hp1_notC : p₁ ∉ affineSpan ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun hm ↦ by have h := hC_coord p₁ hm; norm_num [p₁] at h
  have hp2_notC : p₂ ∉ affineSpan ℝ ({r_c, r_ac, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun hm ↦ by have h := hC_coord p₂ hm; norm_num [p₂] at h
  refine ⟨h3d, h_ab, h_ac, h_bc, hp12, hp1_abc, hp2_abc,
    hcirc_p p₁ (by simp [p₁]) (by simp [p₁]; norm_num),
    hcirc_p p₂ (by simp [p₂]) (by simp [p₂]; norm_num),
    hp1_notB, hp2_notB,
    fun hc ↦ hp1_notB ((concyclic_four_iff r_b r_ab r_bc p₁).1 hc |>.2.resolve_left h_triB),
    fun hc ↦ hp2_notB ((concyclic_four_iff r_b r_ab r_bc p₂).1 hc |>.2.resolve_left h_triB),
    fun hc ↦ hp1_notC ((concyclic_four_iff r_c r_ac r_bc p₁).1 hc |>.2.resolve_left h_triC),
    fun hc ↦ hp2_notC ((concyclic_four_iff r_c r_ac r_bc p₂).1 hc |>.2.resolve_left h_triC)⟩

/-- Explicit three-dimensional circular lattice `r(n) = !₂[2^(n 0), 3^(n 1), 5^(n 2)]` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def circularWitnessRFin3 (n : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 : ℝ) ^ n 0, (3 : ℝ) ^ n 1, (5 : ℝ) ^ n 2]

private lemma concyclic_orth_rect {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p₀ u v : V) (huv : ⟪u, v⟫ = 0) :
    Concyclic ({p₀, p₀ + u, p₀ + v, p₀ + u + v} : Set V) := by
  let c : V := p₀ + (1 / 2 : ℝ) • (u + v)
  let R : ℝ := ‖(1 / 2 : ℝ) • (u + v)‖
  let pl : AffineSubspace ℝ V := affineSpan ℝ ({p₀, p₀ + u, p₀ + v} : Set V)
  have hfd_pl : FiniteDimensional ℝ pl.direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdim_pl : Module.finrank ℝ pl.direction ≤ 2 := by
    rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
    exact (collinear_pair ℝ (p₀ + u) (p₀ + v)).coplanar_insert p₀
  have hp3_pl : p₀ + u + v ∈ pl := by
    have hp0 : p₀ ∈ pl := mem_affineSpan ℝ (by simp)
    have hpu : p₀ + u ∈ pl := mem_affineSpan ℝ (by simp)
    have hpv : p₀ + v ∈ pl := mem_affineSpan ℝ (by simp)
    have hdir : u + v ∈ pl.direction := by
      have hu : u = (p₀ + u) -ᵥ p₀ := by simp
      have hv : v = (p₀ + v) -ᵥ p₀ := by simp
      rw [hu, hv]
      exact pl.direction.add_mem (vsub_mem_direction hpu hp0) (vsub_mem_direction hpv hp0)
    simpa only [vadd_eq_add, add_comm p₀ (u + v), add_assoc] using
      AffineSubspace.vadd_mem_of_mem_direction hdir hp0
  have hnorm_diff : ‖(1 / 2 : ℝ) • (u - v)‖ = R := by
    dsimp [R]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul, norm_smul, mul_pow, mul_pow,
      norm_sub_sq_real, norm_add_sq_real, huv]
    ring
  refine concyclic_of_subset_sphere_of_le (c := c) (R := R) ?_
    (by intro x hx; rcases hx with rfl | rfl | rfl | rfl
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact hp3_pl) hdim_pl
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm_vsub, vsub_eq_sub]
  rcases hx with hx | hx | hx | hx <;> rw [hx]
  · have h : p₀ - c = -((1 / 2 : ℝ) • (u + v)) := by dsimp [c]; module
    rw [h, norm_neg]
  · have h : p₀ + u - c = (1 / 2 : ℝ) • (u - v) := by dsimp [c]; module
    rw [h, hnorm_diff]
  · have h : p₀ + v - c = -((1 / 2 : ℝ) • (u - v)) := by dsimp [c]; module
    rw [h, norm_neg, hnorm_diff]
  · have h : p₀ + u + v - c = (1 / 2 : ℝ) • (u + v) := by dsimp [c]; module
    rw [h]

/-- Global three-dimensional non-vacuity witness: `circularWitnessRFin3` is a circular lattice
(hence a discrete conjugate net) whose elementary $3$-stars are non-coplanar at every site `n`. -/
theorem circularWitnessFin3_valid :
    IsCircularLattice circularWitnessRFin3 ∧
      IsDiscreteConjugateNet (K := ℝ) circularWitnessRFin3 ∧
      ∀ n : Fin 3 → ℤ,
        ¬ Coplanar ℝ
          ({circularWitnessRFin3 n,
            circularWitnessRFin3 (latticeShift n 0),
            circularWitnessRFin3 (latticeShift n 1),
            circularWitnessRFin3 (latticeShift n 2)} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hcirc : IsCircularLattice circularWitnessRFin3 := by
    intro a b n hab
    let p₀ := circularWitnessRFin3 n
    let u := circularWitnessRFin3 (latticeShift n a) - p₀
    let v := circularWitnessRFin3 (latticeShift n b) - p₀
    have huv_orth : ⟪u, v⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> dsimp only [Fin.isValue] at hab ⊢
      · exact absurd rfl hab
      · simp [u, v, p₀, circularWitnessRFin3]
      · simp [u, v, p₀, circularWitnessRFin3]
      · simp [u, v, p₀, circularWitnessRFin3]
      · exact absurd rfl hab
      · simp [u, v, p₀, circularWitnessRFin3]
      · simp [u, v, p₀, circularWitnessRFin3]
      · simp [u, v, p₀, circularWitnessRFin3]
      · exact absurd rfl hab
    have hpa : circularWitnessRFin3 (latticeShift n a) = p₀ + u := by dsimp [u]; abel
    have hpb : circularWitnessRFin3 (latticeShift n b) = p₀ + v := by dsimp [v]; abel
    have hpab : circularWitnessRFin3 (latticeShift (latticeShift n a) b) = p₀ + u + v := by
      ext k
      simp only [p₀, u, v, circularWitnessRFin3, PiLp.add_apply, PiLp.sub_apply]
      fin_cases a <;> fin_cases b <;> dsimp only [Fin.isValue] at hab ⊢
      · exact absurd rfl hab
      · fin_cases k <;> simp
      · fin_cases k <;> simp
      · fin_cases k <;> simp
      · exact absurd rfl hab
      · fin_cases k <;> simp
      · fin_cases k <;> simp
      · fin_cases k <;> simp
      · exact absurd rfl hab
    rw [hpa, hpb, hpab]
    exact concyclic_orth_rect p₀ u v huv_orth
  refine ⟨hcirc, hcirc.isDiscreteConjugateNet, fun n hcop ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {circularWitnessRFin3 n,
      circularWitnessRFin3 (latticeShift n 0),
      circularWitnessRFin3 (latticeShift n 1),
      circularWitnessRFin3 (latticeShift n 2)}
  have hle2 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := coplanar_iff_finrank_le_two.1 hcop
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ vectorSpan ℝ S := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro w ⟨i, rfl⟩
    rw [OrthonormalBasis.coe_toBasis]
    have h0 : circularWitnessRFin3 (latticeShift n 0) -ᵥ circularWitnessRFin3 n ∈ vectorSpan ℝ S :=
      vsub_mem_vectorSpan ℝ (by simp [S]) (by simp [S])
    have h1 : circularWitnessRFin3 (latticeShift n 1) -ᵥ circularWitnessRFin3 n ∈ vectorSpan ℝ S :=
      vsub_mem_vectorSpan ℝ (by simp [S]) (by simp [S])
    have h2 : circularWitnessRFin3 (latticeShift n 2) -ᵥ circularWitnessRFin3 n ∈ vectorSpan ℝ S :=
      vsub_mem_vectorSpan ℝ (by simp [S]) (by simp [S])
    fin_cases i
    · have hp : (2 : ℝ) ^ (n 0 + 1) = (2 : ℝ) ^ n 0 * 2 :=
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (n 0)
      have hne : (2 : ℝ) ^ n 0 ≠ 0 := by positivity
      have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 0 : EuclideanSpace ℝ (Fin 3)) =
          ((2 : ℝ) ^ n 0)⁻¹ •
            (circularWitnessRFin3 (latticeShift n 0) -ᵥ circularWitnessRFin3 n) := by
        ext j; fin_cases j <;> simp [circularWitnessRFin3, hp]; field_simp; ring
      dsimp; rw [heq]; exact Submodule.smul_mem _ _ h0
    · have hp : (3 : ℝ) ^ (n 1 + 1) = (3 : ℝ) ^ n 1 * 3 :=
        zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) (n 1)
      have hne : 2 * (3 : ℝ) ^ n 1 ≠ 0 := by positivity
      have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 1 : EuclideanSpace ℝ (Fin 3)) =
          (2 * (3 : ℝ) ^ n 1)⁻¹ •
            (circularWitnessRFin3 (latticeShift n 1) -ᵥ circularWitnessRFin3 n) := by
        ext j; fin_cases j <;> simp [circularWitnessRFin3, hp]; field_simp; ring
      dsimp; rw [heq]; exact Submodule.smul_mem _ _ h1
    · have hp : (5 : ℝ) ^ (n 2 + 1) = (5 : ℝ) ^ n 2 * 5 :=
        zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) (n 2)
      have hne : 4 * (5 : ℝ) ^ n 2 ≠ 0 := by positivity
      have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 2 : EuclideanSpace ℝ (Fin 3)) =
          (4 * (5 : ℝ) ^ n 2)⁻¹ •
            (circularWitnessRFin3 (latticeShift n 2) -ᵥ circularWitnessRFin3 n) := by
        ext j; fin_cases j <;> simp [circularWitnessRFin3, hp]; field_simp; ring
      dsimp; rw [heq]; exact Submodule.smul_mem _ _ h2
  have hfin3 : 3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, finrank_euclideanSpace_fin] at h1
    exact h1
  omega

end CounterexampleAndWitness

end Papers.arxiv_2308_15959
