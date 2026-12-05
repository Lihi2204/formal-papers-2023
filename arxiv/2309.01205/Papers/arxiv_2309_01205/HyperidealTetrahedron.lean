module
/- Source paper attribution (adapted work):
   Adapted from Xu Xu, Chao Zheng (https://arxiv.org/abs/2309.01205); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2309.01205/README.md. -/
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
/-!
# Hyper-Ideal Tetrahedra, Luo–Yang Characterization, and Dihedral Angles
This module formalizes the single-tetrahedron hyperbolic geometry from Sections 2 and 3 of
Xu Xu and Chao Zheng, *Rigidity and deformation of generalized sphere packings on 3-dimensional
manifolds with boundary* (`tangential_sphere_packing.tex`), built
over `TauCeti.Hyperboloid` and `PaperLib.Topology.LowDimensional.HyperbolicHexagon`.
## Main declarations
- `Papers.arxiv_2309_01205.tetrahedronGram`, `Papers.arxiv_2309_01205.tetrahedronGram_def`,
  `Papers.arxiv_2309_01205.tetrahedronGram_apply_self`,
  `Papers.arxiv_2309_01205.tetrahedronGram_apply_of_ne`,
  `Papers.arxiv_2309_01205.tetrahedronGram_isSymm`: Lorentzian Gram matrix of edge lengths
  `l : W → W → ℝ`.
- `Papers.arxiv_2309_01205.IsHyperidealTetrahedron`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_def`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_iff`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_equiv_iff`: genuine non-degenerate hyper-ideal
  tetrahedron realized by linearly independent outward unit spacelike normals in `ℝ × ℝ³` with
  a strict interior hyperboloid point.
- `Papers.arxiv_2309_01205.vertexEdgeLength`, `Papers.arxiv_2309_01205.vertexEdgeLength_def`,
  `Papers.arxiv_2309_01205.vertexEdgeLength_pos`, `Papers.arxiv_2309_01205.cosh_vertexEdgeLength`,
  `Papers.arxiv_2309_01205.sinh_sq_vertexEdgeLength`,
  `Papers.arxiv_2309_01205.sinh_vertexEdgeLength`,
  `Papers.arxiv_2309_01205.vertexEdgeLength_comm`,
  `Papers.arxiv_2309_01205.StrictTriangleInequalities`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_def`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_iff`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_comm_left`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_comm_right`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_rotate`: vertex-triangle edge lengths and
  strict triangle inequalities.
- `Papers.arxiv_2309_01205.tetraQ1`, `Papers.arxiv_2309_01205.tetraQ1_def`,
  `Papers.arxiv_2309_01205.tetraQ1_eq_sinh_form`,
  `Papers.arxiv_2309_01205.det_tetrahedronGram_fin4_eq_neg_tetraQ1`,
  `Papers.arxiv_2309_01205.cosh_triangle_poly_vertexEdgeLength`,
  `Papers.arxiv_2309_01205.four_mul_prod_sinh_vertexEdgeLength`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_iff_prod_sinh_pos`,
  `Papers.arxiv_2309_01205.strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_fin4_iff_tetraQ1_pos`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_iff_vertexTriangles`: Gram discriminant
  `tetraQ1`, trigonometric identities, and constructive Luo–Yang characterization under standard
  Lean axioms.
- `Papers.arxiv_2309_01205.tetraQ2`, `Papers.arxiv_2309_01205.tetraQ2_def`,
  `Papers.arxiv_2309_01205.tetraQ2_comm_12`, `Papers.arxiv_2309_01205.tetraQ2_comm_23`,
  `Papers.arxiv_2309_01205.tetraQ2_comm_34`, `Papers.arxiv_2309_01205.tetraQ2_swap_pairs`,
  `Papers.arxiv_2309_01205.tetraQ1_spherePacking_eq`,
  `Papers.arxiv_2309_01205.tetraQ2_eq_div_tetraQ1`, `Papers.arxiv_2309_01205.tetraQ2_pos`,
  `Papers.arxiv_2309_01205.tetraQ1_spherePacking_pos`,
  `Papers.arxiv_2309_01205.isHyperidealTetrahedron_spherePacking`,
  `Papers.arxiv_2309_01205.tetraAdmissibleSpace`,
  `Papers.arxiv_2309_01205.tetraAdmissibleSpace_def`,
  `Papers.arxiv_2309_01205.mem_tetraAdmissibleSpace_iff`,
  `Papers.arxiv_2309_01205.tetraAdmissibleSpace_eq_posOrthant`,
  `Papers.arxiv_2309_01205.convex_tetraAdmissibleSpace`,
  `Papers.arxiv_2309_01205.isOpen_tetraAdmissibleSpace`: sphere-packing edge parametrization,
  `tetraQ2`, and identification of the single-tetrahedron admissible space with `ℝ_{>0}⁴`.
- `Papers.arxiv_2309_01205.hyperbolicTriangleAngle`,
  `Papers.arxiv_2309_01205.hyperbolicTriangleAngle_def`,
  `Papers.arxiv_2309_01205.hyperbolicTriangleAngle_comm`,
  `Papers.arxiv_2309_01205.abs_cosh_mul_cosh_sub_cosh_div_lt_one`,
  `Papers.arxiv_2309_01205.cos_hyperbolicTriangleAngle`,
  `Papers.arxiv_2309_01205.hyperbolicTriangleAngle_mem_Ioo`,
  `Papers.arxiv_2309_01205.sin_hyperbolicTriangleAngle_pos`,
  `Papers.arxiv_2309_01205.sin_hyperbolicTriangleAngle_eq`,
  `Papers.arxiv_2309_01205.hyperbolicTriangleAngle_sum_lt_pi`,
  `Papers.arxiv_2309_01205.dihedralAngle`, `Papers.arxiv_2309_01205.dihedralAngle_def`,
  `Papers.arxiv_2309_01205.dihedralAngle_comm_back`,
  `Papers.arxiv_2309_01205.dihedralAngle_mem_Ioo`,
  `Papers.arxiv_2309_01205.cos_dihedralAngle`, `Papers.arxiv_2309_01205.dihedralAngle_comm_front`,
  `Papers.arxiv_2309_01205.spDihedralAngle`, `Papers.arxiv_2309_01205.spDihedralAngle_def`,
  `Papers.arxiv_2309_01205.spDihedralAngle_comm_back`,
  `Papers.arxiv_2309_01205.spDihedralAngle_comm_front`,
  `Papers.arxiv_2309_01205.spDihedralAngle_mem_Ioo`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_def`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_pos`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_comm_23`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_comm_34`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_comm_24`: hyperbolic cosine-law angles,
  angle-sum bound `< π`, dihedral angle cosine formula, and positive vertex-triangle area.
- `Papers.arxiv_2309_01205.isHyperidealTetrahedron_const_two`,
  `Papers.arxiv_2309_01205.exists_isHyperidealTetrahedron`,
  `Papers.arxiv_2309_01205.exists_pos_symm_not_isHyperidealTetrahedron`: positive and negative
  non-vacuity witnesses on `Fin 4`.
## Source correspondence
Read against `tangential_sphere_packing.tex`:
- `\label{Def: GSP metric}` (single tetrahedron): `tetraAdmissibleSpace`,
  `isHyperidealTetrahedron_spherePacking`.
- `\label{Prop: L-Y}`: `isHyperidealTetrahedron_fin4_iff_tetraQ1_pos`,
  `isHyperidealTetrahedron_iff_vertexTriangles`.
- `\label{Eq: F11}`: `vertexEdgeLength`, `cosh_vertexEdgeLength`, `sinh_sq_vertexEdgeLength`.
- `\label{Eq: Q_1}`: `tetraQ1`, `tetraQ1_eq_sinh_form`, `four_mul_prod_sinh_vertexEdgeLength`,
  `det_tetrahedronGram_fin4_eq_neg_tetraQ1`.
- `\label{Eq: Q 2}`: `tetraQ2`, `tetraQ1_spherePacking_eq`, `tetraQ2_eq_div_tetraQ1`, `tetraQ2_pos`.
- `\label{Thm: AS connected}`: `tetraAdmissibleSpace_eq_posOrthant`,
  `convex_tetraAdmissibleSpace`, `isOpen_tetraAdmissibleSpace`.
- `\label{Eq: F12}`: `dihedralAngle`, `cos_dihedralAngle`.
-/
@[expose] public section

namespace Papers.arxiv_2309_01205

open TauCeti TauCeti.Hyperboloid

/-! ### Lorentzian Gram matrix and genuine hyper-ideal tetrahedron predicate -/

section GramAndPredicate

/-- The Lorentzian Gram matrix of edge lengths `l : W → W → ℝ`, with `1` on the diagonal and
`-cosh (l a b)` off the diagonal. -/
noncomputable def tetrahedronGram {W : Type*} (l : W → W → ℝ) : Matrix W W ℝ := by
  classical
  exact Matrix.of fun a b ↦ if a = b then 1 else -Real.cosh (l a b)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetrahedronGram`. -/
lemma tetrahedronGram_def {W : Type*} [DecidableEq W] (l : W → W → ℝ) :
    tetrahedronGram l = Matrix.of fun a b ↦ if a = b then 1 else -Real.cosh (l a b) := by
  classical
  ext a b
  dsimp only [tetrahedronGram, Matrix.of_apply]
  split_ifs <;> rfl

/-- Diagonal entries of `tetrahedronGram l` equal `1`. -/
@[simp, grind =]
theorem tetrahedronGram_apply_self {W : Type*} (l : W → W → ℝ) (a : W) :
    tetrahedronGram l a a = 1 := by
  classical
  change (if a = a then (1 : ℝ) else -Real.cosh (l a a)) = 1
  simp

/-- Off-diagonal entries of `tetrahedronGram l` equal `-Real.cosh (l a b)`. -/
theorem tetrahedronGram_apply_of_ne {W : Type*} (l : W → W → ℝ) {a b : W} (hab : a ≠ b) :
    tetrahedronGram l a b = -Real.cosh (l a b) := by
  classical
  change (if a = b then (1 : ℝ) else -Real.cosh (l a b)) = -Real.cosh (l a b)
  simp [hab]

/-- Symmetry of `tetrahedronGram l` for symmetric edge lengths `l`. -/
theorem tetrahedronGram_isSymm {W : Type*} {l : W → W → ℝ} (hl : ∀ a b, l a b = l b a) :
    (tetrahedronGram l).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [tetrahedronGram_apply_of_ne l (Ne.symm hab), tetrahedronGram_apply_of_ne l hab, hl a b]

/-- Predicate that symmetric positive edge lengths `l : W → W → ℝ` on a 4-vertex type `W`
determine a genuine non-degenerate hyper-ideal tetrahedron in `ℝ^{1,3}`: there exist four
linearly independent unit spacelike outward normals `u : W → ℝ × EuclideanSpace ℝ (Fin 3)` with
`lorentzForm (u a) (u b) = -cosh (l a b)` for `a ≠ b` and an interior point `p` on the upper
unit hyperboloid satisfying `lorentzForm p (u a) < 0` for all `a`. -/
def IsHyperidealTetrahedron {W : Type*} [Fintype W] (l : W → W → ℝ) : Prop :=
  Fintype.card W = 4 ∧ (∀ a b, l a b = l b a) ∧ (∀ a b, a ≠ b → 0 < l a b) ∧
  ∃ u : W → ℝ × EuclideanSpace ℝ (Fin 3),
    LinearIndependent ℝ u ∧ (∀ a, IsSpacelikeUnit (u a)) ∧
    (∀ a b, a ≠ b → lorentzForm (u a) (u b) = -Real.cosh (l a b)) ∧
    (∃ p : hyperboloid (EuclideanSpace ℝ (Fin 3)),
      ∀ a, lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) (u a) < 0)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.IsHyperidealTetrahedron`. -/
lemma isHyperidealTetrahedron_def {W : Type*} [Fintype W] (l : W → W → ℝ) :
    IsHyperidealTetrahedron l ↔
      Fintype.card W = 4 ∧ (∀ a b, l a b = l b a) ∧ (∀ a b, a ≠ b → 0 < l a b) ∧
      ∃ u : W → ℝ × EuclideanSpace ℝ (Fin 3),
        LinearIndependent ℝ u ∧ (∀ a, IsSpacelikeUnit (u a)) ∧
        (∀ a b, a ≠ b → lorentzForm (u a) (u b) = -Real.cosh (l a b)) ∧
        (∃ p : hyperboloid (EuclideanSpace ℝ (Fin 3)),
          ∀ a, lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) (u a) < 0) := Iff.rfl

/-- Characterization of `IsHyperidealTetrahedron l`. -/
@[simp, grind =]
theorem isHyperidealTetrahedron_iff {W : Type*} [Fintype W] {l : W → W → ℝ} :
    IsHyperidealTetrahedron l ↔
      Fintype.card W = 4 ∧ (∀ a b, l a b = l b a) ∧ (∀ a b, a ≠ b → 0 < l a b) ∧
      ∃ u : W → ℝ × EuclideanSpace ℝ (Fin 3),
        LinearIndependent ℝ u ∧ (∀ a, IsSpacelikeUnit (u a)) ∧
        (∀ a b, a ≠ b → lorentzForm (u a) (u b) = -Real.cosh (l a b)) ∧
        (∃ p : hyperboloid (EuclideanSpace ℝ (Fin 3)),
          ∀ a, lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) (u a) < 0) := Iff.rfl

/-- Transfer of `IsHyperidealTetrahedron` along a vertex equivalence `e : W₁ ≃ W₂`. -/
theorem isHyperidealTetrahedron_equiv_iff {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (l : W₂ → W₂ → ℝ) :
    IsHyperidealTetrahedron (fun a b ↦ l (e a) (e b)) ↔ IsHyperidealTetrahedron l := by
  constructor
  · rintro ⟨hcard, hsymm, hpos, u, hlin, hunit, hpair, p, hp⟩
    refine ⟨(Fintype.card_congr e).symm.trans hcard, ?_, ?_, u ∘ e.symm,
      hlin.comp e.symm e.symm.injective, fun a ↦ hunit (e.symm a), ?_, p, fun a ↦ hp (e.symm a)⟩
    · intro a b; simpa [e.apply_symm_apply] using hsymm (e.symm a) (e.symm b)
    · intro a b hab
      simpa [e.apply_symm_apply] using hpos (e.symm a) (e.symm b) (e.symm.injective.ne hab)
    · intro a b hab
      simpa [e.apply_symm_apply] using hpair (e.symm a) (e.symm b) (e.symm.injective.ne hab)
  · rintro ⟨hcard, hsymm, hpos, u, hlin, hunit, hpair, p, hp⟩
    exact ⟨(Fintype.card_congr e).trans hcard, fun a b ↦ hsymm (e a) (e b),
      fun a b hab ↦ hpos (e a) (e b) (e.injective.ne hab), u ∘ e, hlin.comp e e.injective,
      fun a ↦ hunit (e a), fun a b hab ↦ hpair (e a) (e b) (e.injective.ne hab), p,
      fun a ↦ hp (e a)⟩

end GramAndPredicate

/-! ### Vertex edge lengths and strict triangle inequalities -/

section VertexEdges

/-- Length `x^i_{jk}` of the vertex edge `△_i ∩ {ijk}` opposite edge `{jk}` in a hyper-ideal
tetrahedron, given the lengths `lij, lik, ljk` of the three edges bounding face `{ijk}`. -/
noncomputable def vertexEdgeLength (lij lik ljk : ℝ) : ℝ :=
  hexagonSeamLength lij lik ljk

/-- Definitional unfolding of `Papers.arxiv_2309_01205.vertexEdgeLength`. -/
lemma vertexEdgeLength_def (lij lik ljk : ℝ) :
    vertexEdgeLength lij lik ljk = hexagonSeamLength lij lik ljk := rfl

/-- Strict positivity of `vertexEdgeLength lij lik ljk` whenever `0 < lij` and `0 < lik`. -/
theorem vertexEdgeLength_pos {lij lik : ℝ} (hij : 0 < lij) (hik : 0 < lik) (ljk : ℝ) :
    0 < vertexEdgeLength lij lik ljk :=
  hexagonSeamLength_pos hij hik ljk

/-- Right-angled hyperbolic hexagon cosine law for the vertex edge length:
`cosh (vertexEdgeLength lij lik ljk) = (cosh lij * cosh lik + cosh ljk) / (sinh lij * sinh lik)`. -/
theorem cosh_vertexEdgeLength {lij lik : ℝ} (hij : 0 < lij) (hik : 0 < lik) (ljk : ℝ) :
    Real.cosh (vertexEdgeLength lij lik ljk) =
      (Real.cosh lij * Real.cosh lik + Real.cosh ljk) / (Real.sinh lij * Real.sinh lik) :=
  cosh_hexagonSeamLength hij hik ljk

/-- Symmetry of `vertexEdgeLength` in its first two arguments `lij` and `lik`. -/
theorem vertexEdgeLength_comm (lij lik ljk : ℝ) :
    vertexEdgeLength lij lik ljk = vertexEdgeLength lik lij ljk :=
  hexagonSeamLength_comm lij lik ljk

private theorem four_add_cosh_poly_pos (a b c : ℝ) :
    0 < 2 * Real.cosh a * Real.cosh b * Real.cosh c +
      Real.cosh a ^ 2 + Real.cosh b ^ 2 + Real.cosh c ^ 2 - 1 := by
  have ha := Real.one_le_cosh a
  have hb := Real.one_le_cosh b
  have hc := Real.one_le_cosh c
  have hab : 1 ≤ Real.cosh a * Real.cosh b := by nlinarith
  nlinarith

/-- Squared hyperbolic sine of `vertexEdgeLength lij lik ljk` for `0 < lij` and `0 < lik`. -/
theorem sinh_sq_vertexEdgeLength {lij lik : ℝ} (hij : 0 < lij) (hik : 0 < lik) (ljk : ℝ) :
    Real.sinh (vertexEdgeLength lij lik ljk) ^ 2 =
      (2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
        Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1) /
        (Real.sinh lij ^ 2 * Real.sinh lik ^ 2) := by
  have hsij : Real.sinh lij ≠ 0 := (Real.sinh_pos_iff.mpr hij).ne'
  have hsik : Real.sinh lik ≠ 0 := (Real.sinh_pos_iff.mpr hik).ne'
  rw [Real.sinh_sq, cosh_vertexEdgeLength hij hik ljk]
  have h1 := Real.cosh_sq_sub_sinh_sq lij
  have h2 := Real.cosh_sq_sub_sinh_sq lik
  field_simp [hsij, hsik]
  rw [Real.sinh_sq, Real.sinh_sq]
  ring

/-- Hyperbolic sine of `vertexEdgeLength lij lik ljk` for `0 < lij` and `0 < lik`. -/
theorem sinh_vertexEdgeLength {lij lik : ℝ} (hij : 0 < lij) (hik : 0 < lik) (ljk : ℝ) :
    Real.sinh (vertexEdgeLength lij lik ljk) =
      Real.sqrt (2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
        Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1) /
        (Real.sinh lij * Real.sinh lik) := by
  have hs_pos : 0 < Real.sinh (vertexEdgeLength lij lik ljk) :=
    Real.sinh_pos_iff.mpr (vertexEdgeLength_pos hij hik ljk)
  have hs_prod : 0 < Real.sinh lij * Real.sinh lik :=
    mul_pos (Real.sinh_pos_iff.mpr hij) (Real.sinh_pos_iff.mpr hik)
  have hrad : 0 ≤ 2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
      Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1 :=
    (four_add_cosh_poly_pos lij lik ljk).le
  rw [← Real.sqrt_sq hs_pos.le, sinh_sq_vertexEdgeLength hij hik ljk,
    show Real.sinh lij ^ 2 * Real.sinh lik ^ 2 = (Real.sinh lij * Real.sinh lik) ^ 2 by ring,
    Real.sqrt_div hrad, Real.sqrt_sq hs_prod.le]

/-- Predicate that three real numbers `a, b, c` satisfy the three strict triangle inequalities. -/
def StrictTriangleInequalities (a b c : ℝ) : Prop :=
  a < b + c ∧ b < a + c ∧ c < a + b

/-- Definitional unfolding of `Papers.arxiv_2309_01205.StrictTriangleInequalities`. -/
lemma strictTriangleInequalities_def (a b c : ℝ) :
    StrictTriangleInequalities a b c ↔ a < b + c ∧ b < a + c ∧ c < a + b := Iff.rfl

/-- Characterization of `StrictTriangleInequalities a b c`. -/
@[simp, grind =]
theorem strictTriangleInequalities_iff {a b c : ℝ} :
    StrictTriangleInequalities a b c ↔ a < b + c ∧ b < a + c ∧ c < a + b := Iff.rfl

/-- Swapping the first two side lengths preserves `StrictTriangleInequalities`. -/
theorem strictTriangleInequalities_comm_left {a b c : ℝ} :
    StrictTriangleInequalities a b c ↔ StrictTriangleInequalities b a c := by
  simp only [strictTriangleInequalities_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Swapping the last two side lengths preserves `StrictTriangleInequalities`. -/
theorem strictTriangleInequalities_comm_right {a b c : ℝ} :
    StrictTriangleInequalities a b c ↔ StrictTriangleInequalities a c b := by
  simp only [strictTriangleInequalities_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Cyclic rotation preserves `StrictTriangleInequalities`. -/
theorem strictTriangleInequalities_rotate {a b c : ℝ} :
    StrictTriangleInequalities a b c ↔ StrictTriangleInequalities b c a := by
  simp only [strictTriangleInequalities_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

end VertexEdges

/-! ### Discriminant `tetraQ1`, Luo–Yang characterization, `tetraQ2`, and admissible space -/

section DiscriminantsAndLY

private def tetraQ1Raw (c01 c02 c03 c12 c13 c23 : ℝ) : ℝ :=
  c01 ^ 2 + c02 ^ 2 + c03 ^ 2 + c12 ^ 2 + c13 ^ 2 + c23 ^ 2 -
    c01 ^ 2 * c23 ^ 2 - c02 ^ 2 * c13 ^ 2 - c03 ^ 2 * c12 ^ 2 +
    2 * c01 * c02 * c12 + 2 * c02 * c03 * c23 + 2 * c12 * c13 * c23 +
    2 * c01 * c03 * c13 + 2 * c02 * c03 * c12 * c13 +
    2 * c01 * c02 * c13 * c23 + 2 * c01 * c03 * c12 * c23 - 1

/-- The hyperbolic cosine polynomial `Q₁` of a 6-tuple of tetrahedron edge lengths, equal to
`-det (tetrahedronGram l)` for symmetric `l`. -/
noncomputable def tetraQ1 (lij lik lih ljk ljh lkh : ℝ) : ℝ :=
  Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh lih ^ 2 +
    Real.cosh ljk ^ 2 + Real.cosh ljh ^ 2 + Real.cosh lkh ^ 2 -
    Real.cosh lij ^ 2 * Real.cosh lkh ^ 2 - Real.cosh lik ^ 2 * Real.cosh ljh ^ 2 -
    Real.cosh lih ^ 2 * Real.cosh ljk ^ 2 + 2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
    2 * Real.cosh lik * Real.cosh lih * Real.cosh lkh +
    2 * Real.cosh ljk * Real.cosh ljh * Real.cosh lkh +
    2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
    2 * Real.cosh lik * Real.cosh lih * Real.cosh ljk * Real.cosh ljh +
    2 * Real.cosh lij * Real.cosh lik * Real.cosh ljh * Real.cosh lkh +
    2 * Real.cosh lij * Real.cosh lih * Real.cosh ljk * Real.cosh lkh - 1

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetraQ1`. -/
lemma tetraQ1_def (lij lik lih ljk ljh lkh : ℝ) :
    tetraQ1 lij lik lih ljk ljh lkh =
      Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh lih ^ 2 +
        Real.cosh ljk ^ 2 + Real.cosh ljh ^ 2 + Real.cosh lkh ^ 2 -
        Real.cosh lij ^ 2 * Real.cosh lkh ^ 2 - Real.cosh lik ^ 2 * Real.cosh ljh ^ 2 -
        Real.cosh lih ^ 2 * Real.cosh ljk ^ 2 +
        2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
        2 * Real.cosh lik * Real.cosh lih * Real.cosh lkh +
        2 * Real.cosh ljk * Real.cosh ljh * Real.cosh lkh +
        2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
        2 * Real.cosh lik * Real.cosh lih * Real.cosh ljk * Real.cosh ljh +
        2 * Real.cosh lij * Real.cosh lik * Real.cosh ljh * Real.cosh lkh +
        2 * Real.cosh lij * Real.cosh lih * Real.cosh ljk * Real.cosh lkh - 1 := rfl

private lemma tetraQ1_eq_raw (lij lik lih ljk ljh lkh : ℝ) :
    tetraQ1 lij lik lih ljk ljh lkh =
      tetraQ1Raw (Real.cosh lij) (Real.cosh lik) (Real.cosh lih)
        (Real.cosh ljk) (Real.cosh ljh) (Real.cosh lkh) := rfl

/-- Mixed `sinh`/`cosh` factorization of `tetraQ1` used in the vertex-triangle reduction. -/
theorem tetraQ1_eq_sinh_form (lij lik lih ljk ljh lkh : ℝ) :
    tetraQ1 lij lik lih ljk ljh lkh =
      Real.sinh lij ^ 2 * Real.sinh lik ^ 2 * Real.sinh lih ^ 2 +
        2 * (Real.cosh lij * Real.cosh lik + Real.cosh ljk) *
          (Real.cosh lij * Real.cosh lih + Real.cosh ljh) *
          (Real.cosh lik * Real.cosh lih + Real.cosh lkh) -
        (Real.cosh lij * Real.cosh lik + Real.cosh ljk) ^ 2 * Real.sinh lih ^ 2 -
        (Real.cosh lij * Real.cosh lih + Real.cosh ljh) ^ 2 * Real.sinh lik ^ 2 -
        (Real.cosh lik * Real.cosh lih + Real.cosh lkh) ^ 2 * Real.sinh lij ^ 2 := by
  rw [tetraQ1_eq_raw, tetraQ1Raw, Real.sinh_sq, Real.sinh_sq, Real.sinh_sq]
  ring

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det A =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
          A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
        A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
          A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
        A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
          A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
        A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
          A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have s00 : (0 : Fin 4).succAbove 0 = 1 := rfl; have s01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have s02 : (0 : Fin 4).succAbove 2 = 3 := rfl; have s10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have s11 : (1 : Fin 4).succAbove 1 = 2 := rfl; have s12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have s20 : (2 : Fin 4).succAbove 0 = 0 := rfl; have s21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s22 : (2 : Fin 4).succAbove 2 = 3 := rfl; have s30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have s31 : (3 : Fin 4).succAbove 1 = 1 := rfl; have s32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have h1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have h2 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have h3 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hv3 : ((-1 : ℝ) ^ ((3 : Fin 4) : ℕ)) = -1 := by norm_num
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, h1, h2, h3, s00, s01, s02, s10, s11,
    s12, s20, s21, s22, s30, s31, s32, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
  ring

/-- The determinant of the `4 × 4` Lorentzian Gram matrix equals `-tetraQ1` for symmetric edge
lengths `l : Fin 4 → Fin 4 → ℝ`. -/
theorem det_tetrahedronGram_fin4_eq_neg_tetraQ1 (l : Fin 4 → Fin 4 → ℝ)
    (hl : ∀ a b, l a b = l b a) :
    Matrix.det (tetrahedronGram l) =
      -tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3) := by
  rw [det_fin_four]
  have hne : ∀ a b : Fin 4, a ≠ b → tetrahedronGram l a b = -Real.cosh (l a b) :=
    fun a b hab ↦ tetrahedronGram_apply_of_ne l hab
  simp only [tetrahedronGram_apply_self, hne 0 1 (by decide), hne 0 2 (by decide),
    hne 0 3 (by decide), hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide), hne 3 0 (by decide),
    hne 3 1 (by decide), hne 3 2 (by decide), hl 1 0, hl 2 0, hl 3 0, hl 2 1, hl 3 1, hl 3 2,
    tetraQ1_eq_raw, tetraQ1Raw]
  ring

private lemma four_mul_prod_sinh_eq (x₁ x₂ x₃ : ℝ) :
    4 * Real.sinh ((x₁ + x₂ + x₃) / 2) * Real.sinh ((x₁ + x₂ - x₃) / 2) *
        Real.sinh ((x₁ - x₂ + x₃) / 2) * Real.sinh ((-x₁ + x₂ + x₃) / 2) =
      1 + 2 * Real.cosh x₁ * Real.cosh x₂ * Real.cosh x₃ -
        Real.cosh x₁ ^ 2 - Real.cosh x₂ ^ 2 - Real.cosh x₃ ^ 2 := by
  have h2 (u v : ℝ) : 2 * Real.sinh u * Real.sinh v = Real.cosh (u + v) - Real.cosh (u - v) := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have hA : 2 * Real.sinh ((x₁ + x₂ + x₃) / 2) * Real.sinh ((x₁ + x₂ - x₃) / 2) =
      Real.cosh (x₁ + x₂) - Real.cosh x₃ := by rw [h2]; ring_nf
  have hB : 2 * Real.sinh ((x₁ - x₂ + x₃) / 2) * Real.sinh ((-x₁ + x₂ + x₃) / 2) =
      Real.cosh x₃ - Real.cosh (x₁ - x₂) := by rw [h2]; ring_nf
  have hprod : 4 * Real.sinh ((x₁ + x₂ + x₃) / 2) * Real.sinh ((x₁ + x₂ - x₃) / 2) *
      Real.sinh ((x₁ - x₂ + x₃) / 2) * Real.sinh ((-x₁ + x₂ + x₃) / 2) =
      (Real.cosh (x₁ + x₂) - Real.cosh x₃) * (Real.cosh x₃ - Real.cosh (x₁ - x₂)) := by
    calc _ = (2 * Real.sinh ((x₁ + x₂ + x₃) / 2) * Real.sinh ((x₁ + x₂ - x₃) / 2)) *
          (2 * Real.sinh ((x₁ - x₂ + x₃) / 2) * Real.sinh ((-x₁ + x₂ + x₃) / 2)) := by ring
      _ = _ := by rw [hA, hB]
  rw [hprod, Real.cosh_add, Real.cosh_sub,
    show (Real.cosh x₁ * Real.cosh x₂ + Real.sinh x₁ * Real.sinh x₂ - Real.cosh x₃) *
        (Real.cosh x₃ - (Real.cosh x₁ * Real.cosh x₂ - Real.sinh x₁ * Real.sinh x₂)) =
      Real.sinh x₁ ^ 2 * Real.sinh x₂ ^ 2 - (Real.cosh x₁ * Real.cosh x₂ - Real.cosh x₃) ^ 2 by
        ring,
    Real.sinh_sq, Real.sinh_sq]
  ring

/-- Expression of the vertex-triangle hyperbolic cosine polynomial in terms of `tetraQ1`. -/
theorem cosh_triangle_poly_vertexEdgeLength {lij lik lih : ℝ}
    (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih) (ljk ljh lkh : ℝ) :
    1 + 2 * Real.cosh (vertexEdgeLength lij lik ljk) *
        Real.cosh (vertexEdgeLength lij lih ljh) *
        Real.cosh (vertexEdgeLength lik lih lkh) -
        Real.cosh (vertexEdgeLength lij lik ljk) ^ 2 -
        Real.cosh (vertexEdgeLength lij lih ljh) ^ 2 -
        Real.cosh (vertexEdgeLength lik lih lkh) ^ 2 =
      tetraQ1 lij lik lih ljk ljh lkh /
        (Real.sinh lij ^ 2 * Real.sinh lik ^ 2 * Real.sinh lih ^ 2) := by
  have hsij : Real.sinh lij ≠ 0 := (Real.sinh_pos_iff.mpr hij).ne'
  have hsik : Real.sinh lik ≠ 0 := (Real.sinh_pos_iff.mpr hik).ne'
  have hsih : Real.sinh lih ≠ 0 := (Real.sinh_pos_iff.mpr hih).ne'
  rw [cosh_vertexEdgeLength hij hik ljk, cosh_vertexEdgeLength hij hih ljh,
    cosh_vertexEdgeLength hik hih lkh, tetraQ1_eq_sinh_form]
  field_simp [hsij, hsik, hsih]

/-- Half-sum `sinh` product of vertex edge lengths expressed via `tetraQ1`. -/
theorem four_mul_prod_sinh_vertexEdgeLength {lij lik lih : ℝ}
    (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih) (ljk ljh lkh : ℝ) :
    4 * Real.sinh ((vertexEdgeLength lij lik ljk + vertexEdgeLength lij lih ljh +
        vertexEdgeLength lik lih lkh) / 2) *
      Real.sinh ((vertexEdgeLength lij lik ljk + vertexEdgeLength lij lih ljh -
        vertexEdgeLength lik lih lkh) / 2) *
      Real.sinh ((vertexEdgeLength lij lik ljk - vertexEdgeLength lij lih ljh +
        vertexEdgeLength lik lih lkh) / 2) *
      Real.sinh ((-vertexEdgeLength lij lik ljk + vertexEdgeLength lij lih ljh +
        vertexEdgeLength lik lih lkh) / 2) =
      tetraQ1 lij lik lih ljk ljh lkh /
        (Real.sinh lij ^ 2 * Real.sinh lik ^ 2 * Real.sinh lih ^ 2) := by
  rw [four_mul_prod_sinh_eq, cosh_triangle_poly_vertexEdgeLength hij hik hih ljk ljh lkh]

/-- For positive `a, b, c`, strict triangle inequalities hold if and only if the symmetric
product of half-sum/difference hyperbolic sines is positive. -/
theorem strictTriangleInequalities_iff_prod_sinh_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictTriangleInequalities a b c ↔
      0 < 4 * Real.sinh ((a + b + c) / 2) * Real.sinh ((a + b - c) / 2) *
        Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2) := by
  have hs0 : 0 < Real.sinh ((a + b + c) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · rintro ⟨habc, hbac, hcab⟩
    have hs1 : 0 < Real.sinh ((a + b - c) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hs2 : 0 < Real.sinh ((a - b + c) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hs3 : 0 < Real.sinh ((-a + b + c) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    positivity
  · intro hpos
    have hprod3 : 0 < Real.sinh ((a + b - c) / 2) * Real.sinh ((a - b + c) / 2) *
        Real.sinh ((-a + b + c) / 2) := by
      have hfac : 4 * Real.sinh ((a + b + c) / 2) * Real.sinh ((a + b - c) / 2) *
          Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2) =
          (4 * Real.sinh ((a + b + c) / 2)) * (Real.sinh ((a + b - c) / 2) *
            Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2)) := by ring
      rw [hfac] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    have hstep : ∀ x y z : ℝ, 0 < x → 0 < y →
        0 < Real.sinh ((x + y - z) / 2) * Real.sinh ((x - y + z) / 2) *
          Real.sinh ((-x + y + z) / 2) → z < x + y := by
      intro x y z hx hy h3
      by_contra hnot
      have hs1 : Real.sinh ((x + y - z) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have hs2 : 0 < Real.sinh ((x - y + z) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hs3 : 0 < Real.sinh ((-x + y + z) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      nlinarith [mul_pos hs2 hs3]
    refine ⟨?_, ?_, hstep a b c ha hb hprod3⟩
    · refine hstep b c a hb hc ?_
      rw [show b + c - a = -a + b + c by ring, show b - c + a = a + b - c by ring,
        show -b + c + a = a - b + c by ring]
      linarith
    · refine hstep a c b ha hc ?_
      rw [show a + c - b = a - b + c by ring, show a - c + b = a + b - c by ring,
        show -a + c + b = -a + b + c by ring]
      linarith

/-- The strict triangle inequalities for a vertex triangle hold iff `0 < tetraQ1`. -/
theorem strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos
    {lij lik lih : ℝ} (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih)
    (ljk ljh lkh : ℝ) :
    StrictTriangleInequalities (vertexEdgeLength lij lik ljk)
        (vertexEdgeLength lij lih ljh) (vertexEdgeLength lik lih lkh) ↔
      0 < tetraQ1 lij lik lih ljk ljh lkh := by
  have hx1 : 0 < vertexEdgeLength lij lik ljk := vertexEdgeLength_pos hij hik ljk
  have hx2 : 0 < vertexEdgeLength lij lih ljh := vertexEdgeLength_pos hij hih ljh
  have hx3 : 0 < vertexEdgeLength lik lih lkh := vertexEdgeLength_pos hik hih lkh
  rw [strictTriangleInequalities_iff_prod_sinh_pos hx1 hx2 hx3,
    four_mul_prod_sinh_vertexEdgeLength hij hik hih ljk ljh lkh]
  have hden : 0 < Real.sinh lij ^ 2 * Real.sinh lik ^ 2 * Real.sinh lih ^ 2 := by
    have := Real.sinh_pos_iff.mpr hij
    have := Real.sinh_pos_iff.mpr hik
    have := Real.sinh_pos_iff.mpr hih
    positivity
  exact div_pos_iff_of_pos_right hden

private lemma lorentzForm_three_apply (x y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzForm x y =
      x.2 0 * y.2 0 + x.2 1 * y.2 1 + x.2 2 * y.2 2 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma cholesky_z3_identity (c01 s01 c02 c03 c12 c13 c23 : ℝ)
    (hs01 : s01 ≠ 0) (hcs01 : c01 ^ 2 - s01 ^ 2 = 1) :
    let t2 := (c02 * c01 + c12) / s01
    let t3 := (c03 * c01 + c13) / s01
    (1 + t3 ^ 2 - c03 ^ 2) * (t2 ^ 2 - c02 ^ 2 + 1) - (t2 * t3 - c02 * c03 - c23) ^ 2 =
      tetraQ1Raw c01 c02 c03 c12 c13 c23 / s01 ^ 2 := by
  intro t2 t3
  dsimp only [t2, t3, tetraQ1Raw]
  field_simp [hs01]
  rw [show s01 ^ 2 = c01 ^ 2 - 1 by linarith]
  ring

private noncomputable def e3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ match i with | 0 => x | 1 => y | 2 => z)

private lemma lorentzForm_e3 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    lorentzForm (t₁, e3 x₁ y₁ z₁) (t₂, e3 x₂ y₂ z₂) =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ - t₁ * t₂ := by
  rw [lorentzForm_three_apply]; rfl

private lemma norm_sq_e3 (x y z : ℝ) : ‖e3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change x * x + y * y + z * z = _
  ring

private lemma isHyperidealTetrahedron_fin4_mp {l : Fin 4 → Fin 4 → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) (htet : IsHyperidealTetrahedron l) :
    0 < tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3) := by
  rcases htet with ⟨_, _, _, u, hu_lin, hu_unit, hu_pair, _⟩
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a j ↦
    match j with
    | 0 => (u a).1
    | 1 => (u a).2 0
    | 2 => (u a).2 1
    | 3 => (u a).2 2
  let d : Fin 4 → ℝ | 0 => -1 | _ => 1
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  have hMJ : M * J = Matrix.of fun a k ↦ M a k * d k := by
    ext a k; dsimp only [J]; rw [Matrix.mul_diagonal]; rfl
  have hG : tetrahedronGram l = M * J * M.transpose := by
    ext a b
    rw [hMJ, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Matrix.transpose_apply, M, d]
    have hlorentz : lorentzForm (u a) (u b) =
        (u a).1 * (-1) * (u b).1 + (u a).2 0 * 1 * (u b).2 0 +
          (u a).2 1 * 1 * (u b).2 1 + (u a).2 2 * 1 * (u b).2 2 := by
      rw [lorentzForm_three_apply]; ring
    rw [← hlorentz]
    by_cases hab : a = b
    · subst hab; rw [tetrahedronGram_apply_self, isSpacelikeUnit_iff.mp (hu_unit a)]
    · rw [tetrahedronGram_apply_of_ne l hab, hu_pair a b hab]
  have hM_det : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hsum : ∑ a : Fin 4, c a • u a = 0 := by
      have hcol (j : Fin 4) : (∑ a : Fin 4, c a * M a j) = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hc_mul j
      refine Prod.ext (by simpa [Fin.sum_univ_four, M] using hcol 0) ?_
      ext k
      fin_cases k
      · simpa [Fin.sum_univ_four, M] using hcol 1
      · simpa [Fin.sum_univ_four, M] using hcol 2
      · simpa [Fin.sum_univ_four, M] using hcol 3
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hu_lin c hsum))
  have hdet_neg : Matrix.det (tetrahedronGram l) < 0 := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_four]
    change M.det * (d 0 * d 1 * d 2 * d 3) * M.det < 0
    have hJ : d 0 * d 1 * d 2 * d 3 = -1 := by norm_num [d]
    have hsq : 0 < M.det ^ 2 := sq_pos_of_ne_zero hM_det
    nlinarith [hJ]
  rw [det_tetrahedronGram_fin4_eq_neg_tetraQ1 l hl_symm] at hdet_neg
  linarith

private lemma isHyperidealTetrahedron_fin4_mpr {l : Fin 4 → Fin 4 → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) (hl_pos : ∀ a b, a ≠ b → 0 < l a b)
    (hQ1 : 0 < tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3)) :
    IsHyperidealTetrahedron l := by
  have h01_pos : 0 < l 0 1 := hl_pos 0 1 (by decide)
  have hs01 : 0 < Real.sinh (l 0 1) := Real.sinh_pos_iff.mpr h01_pos
  have hcs01 : Real.cosh (l 0 1) ^ 2 - Real.sinh (l 0 1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (l 0 1)
  let c01 := Real.cosh (l 0 1)
  let s01 := Real.sinh (l 0 1)
  let c02 := Real.cosh (l 0 2)
  let c03 := Real.cosh (l 0 3)
  let c12 := Real.cosh (l 1 2)
  let c13 := Real.cosh (l 1 3)
  let c23 := Real.cosh (l 2 3)
  have hs01_ne : s01 ≠ 0 := hs01.ne'
  have hcs : c01 ^ 2 - s01 ^ 2 = 1 := hcs01
  let t2 := (c02 * c01 + c12) / s01
  let y2Sq := t2 ^ 2 - c02 ^ 2 + 1
  have hy2Sq_mul : y2Sq * s01 ^ 2 =
      2 * c01 * c02 * c12 + c01 ^ 2 + c02 ^ 2 + c12 ^ 2 - 1 := by
    dsimp only [y2Sq, t2]
    rw [add_mul, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs01_ne),
      show s01 ^ 2 = c01 ^ 2 - 1 by linarith]
    ring
  have hy2Sq_pos : 0 < y2Sq := by
    have hprod : 0 < y2Sq * s01 ^ 2 := by
      rw [hy2Sq_mul]; exact four_add_cosh_poly_pos (l 0 1) (l 0 2) (l 1 2)
    exact pos_of_mul_pos_left hprod (sq_nonneg s01)
  let y2 := Real.sqrt y2Sq
  have hy2_pos : 0 < y2 := Real.sqrt_pos.mpr hy2Sq_pos
  have hy2_ne : y2 ≠ 0 := hy2_pos.ne'
  have hy2_sq : y2 ^ 2 = y2Sq := Real.sq_sqrt hy2Sq_pos.le
  let t3 := (c03 * c01 + c13) / s01
  let y3 := (t2 * t3 - c02 * c03 - c23) / y2
  let z3Sq := 1 + t3 ^ 2 - c03 ^ 2 - y3 ^ 2
  have hz3Sq_mul : z3Sq * y2Sq * s01 ^ 2 =
      tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3) := by
    have hid := cholesky_z3_identity c01 s01 c02 c03 c12 c13 c23 hs01_ne hcs
    have hdiv : y3 ^ 2 * y2Sq = (t2 * t3 - c02 * c03 - c23) ^ 2 := by
      dsimp only [y3]; rw [div_pow, ← hy2_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hy2_ne)]
    have hmul : z3Sq * y2Sq =
        (1 + t3 ^ 2 - c03 ^ 2) * y2Sq - (t2 * t3 - c02 * c03 - c23) ^ 2 := by
      rw [show z3Sq * y2Sq = (1 + t3 ^ 2 - c03 ^ 2) * y2Sq - y3 ^ 2 * y2Sq by
        dsimp only [z3Sq]; ring, hdiv]
    rw [hmul, hid, div_mul_cancel₀ _ (pow_ne_zero 2 hs01_ne)]
    rfl
  have hz3Sq_pos : 0 < z3Sq := by
    have h1 : 0 < z3Sq * y2Sq * s01 ^ 2 := hz3Sq_mul.symm ▸ hQ1
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h1 (sq_nonneg s01)) hy2Sq_pos.le
  let z3 := Real.sqrt z3Sq
  have hz3_sq : z3 ^ 2 = z3Sq := Real.sq_sqrt hz3Sq_pos.le
  let u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)
    | 0 => (0, e3 1 0 0)
    | 1 => (s01, e3 (-c01) 0 0)
    | 2 => (t2, e3 (-c02) y2 0)
    | 3 => (t3, e3 (-c03) y3 z3)
  have hu_gram : ∀ a b : Fin 4, lorentzForm (u a) (u b) = tetrahedronGram l a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only [u] <;> rw [lorentzForm_e3]
    · rw [tetrahedronGram_apply_self]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c01; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c02; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c03; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c01; ring
    · rw [tetrahedronGram_apply_self]; linear_combination hcs
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c12
      dsimp only [t2]; rw [mul_div_cancel₀ _ hs01_ne]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c13
      dsimp only [t3]; rw [mul_div_cancel₀ _ hs01_ne]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c02; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c12
      dsimp only [t2]; rw [div_mul_cancel₀ _ hs01_ne]; ring
    · rw [tetrahedronGram_apply_self, show y2 * y2 = y2 ^ 2 by ring, hy2_sq]
      dsimp only [y2Sq]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide)]; change _ = -c23
      dsimp only [y3]; rw [mul_div_cancel₀ _ hy2_ne]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c03; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c13
      dsimp only [t3]; rw [div_mul_cancel₀ _ hs01_ne]; ring
    · rw [tetrahedronGram_apply_of_ne l (by decide), hl_symm]; change _ = -c23
      dsimp only [y3]; rw [div_mul_cancel₀ _ hy2_ne]; ring
    · rw [tetrahedronGram_apply_self, show z3 * z3 = z3 ^ 2 by ring, hz3_sq]
      dsimp only [z3Sq]; ring
  have hu_lin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : Matrix.mulVec (tetrahedronGram l) g = 0 := by
      ext b
      have h0 : lorentzForm (u b) (∑ a : Fin 4, g a • u a) = 0 := by rw [hg, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul, hu_gram] at h0
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    have hdet_ne : Matrix.det (tetrahedronGram l) ≠ 0 := by
      rw [det_tetrahedronGram_fin4_eq_neg_tetraQ1 l hl_symm]; linarith
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul)
  let pVec : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (Real.cosh (l 0 1 / 2), e3 (-Real.sinh (l 0 1 / 2)) 0 0)
  have hp_mem : pVec ∈ hyperboloid (EuclideanSpace ℝ (Fin 3)) := by
    rw [mem_hyperboloid, minkowskiNormSq_def]
    refine ⟨Real.cosh_pos _, ?_⟩
    dsimp only [pVec]
    rw [norm_sq_e3, show (-Real.sinh (l 0 1 / 2)) ^ 2 + 0 ^ 2 + 0 ^ 2 =
      Real.sinh (l 0 1 / 2) ^ 2 by ring]
    exact Real.cosh_sq_sub_sinh_sq _
  have hp_neg : ∀ a, lorentzForm pVec (u a) < 0 := by
    have hs_half : 0 < Real.sinh (l 0 1 / 2) := Real.sinh_pos_iff.mpr (half_pos h01_pos)
    have hc_half : 0 < Real.cosh (l 0 1 / 2) := Real.cosh_pos _
    have hdiff_s : Real.sinh (l 0 1 / 2) * c01 - Real.cosh (l 0 1 / 2) * s01 =
        -Real.sinh (l 0 1 / 2) := by
      have hs := Real.sinh_sub (l 0 1 / 2) (l 0 1)
      rw [show l 0 1 / 2 - l 0 1 = -(l 0 1 / 2) by ring, Real.sinh_neg] at hs
      exact hs.symm
    have hdiff_c : Real.sinh (l 0 1 / 2) * s01 - Real.cosh (l 0 1 / 2) * c01 =
        -Real.cosh (l 0 1 / 2) := by
      have hc := Real.cosh_sub (l 0 1 / 2) (l 0 1)
      rw [show l 0 1 / 2 - l 0 1 = -(l 0 1 / 2) by ring, Real.cosh_neg] at hc
      linarith
    have htail : ∀ c_a c_b : ℝ, 0 < c_a → 0 < c_b →
        (-Real.sinh (l 0 1 / 2)) * (-c_a) -
          Real.cosh (l 0 1 / 2) * ((c_a * c01 + c_b) / s01) < 0 := by
      intro c_a c_b hca hcb
      have heq : (-Real.sinh (l 0 1 / 2)) * (-c_a) -
          Real.cosh (l 0 1 / 2) * ((c_a * c01 + c_b) / s01) =
          -(Real.cosh (l 0 1 / 2) * (c_a + c_b)) / s01 := by
        rw [eq_div_iff hs01_ne, sub_mul, mul_assoc (Real.cosh (l 0 1 / 2)),
          div_mul_cancel₀ _ hs01_ne]
        linear_combination c_a * hdiff_c
      rw [heq, neg_div, neg_lt_zero]
      exact div_pos (mul_pos hc_half (add_pos hca hcb)) hs01
    intro a
    fin_cases a <;> dsimp only [pVec, u] <;> rw [lorentzForm_e3]
    · linarith
    · linarith
    · simp only [zero_mul, add_zero, t2]
      exact htail c02 c12 (Real.cosh_pos _) (Real.cosh_pos _)
    · simp only [zero_mul, add_zero, t3]
      exact htail c03 c13 (Real.cosh_pos _) (Real.cosh_pos _)
  exact ⟨Fintype.card_fin 4, hl_symm, hl_pos, u, hu_lin,
    fun a ↦ by rw [isSpacelikeUnit_iff, hu_gram a a, tetrahedronGram_apply_self],
    fun a b hab ↦ by rw [hu_gram a b, tetrahedronGram_apply_of_ne l hab],
    ⟨pVec, hp_mem⟩, hp_neg⟩

/-- On `Fin 4`, symmetric positive edge lengths `l` define a genuine hyper-ideal tetrahedron if
and only if `0 < tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3)`. -/
theorem isHyperidealTetrahedron_fin4_iff_tetraQ1_pos {l : Fin 4 → Fin 4 → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) (hl_pos : ∀ a b, a ≠ b → 0 < l a b) :
    IsHyperidealTetrahedron l ↔
      0 < tetraQ1 (l 0 1) (l 0 2) (l 0 3) (l 1 2) (l 1 3) (l 2 3) :=
  ⟨isHyperidealTetrahedron_fin4_mp hl_symm, isHyperidealTetrahedron_fin4_mpr hl_symm hl_pos⟩

/-- **Luo–Yang characterization**: symmetric positive edge lengths `l` on a 4-vertex type `W`
determine a genuine non-degenerate hyper-ideal tetrahedron if and only if the vertex-edge lengths
of every vertex triangle satisfy the strict triangle inequalities. -/
theorem isHyperidealTetrahedron_iff_vertexTriangles {W : Type*} [Fintype W]
    (hW : Fintype.card W = 4) {l : W → W → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) (hl_pos : ∀ a b, a ≠ b → 0 < l a b) :
    IsHyperidealTetrahedron l ↔
      ∀ (i j k h : W), i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
        StrictTriangleInequalities (vertexEdgeLength (l i j) (l i k) (l j k))
          (vertexEdgeLength (l i j) (l i h) (l j h))
          (vertexEdgeLength (l i k) (l i h) (l k h)) := by
  let e : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hW).symm
  let l' : Fin 4 → Fin 4 → ℝ := fun a b ↦ l (e a) (e b)
  have hl'_symm : ∀ a b, l' a b = l' b a := fun a b ↦ hl_symm (e a) (e b)
  have hl'_pos : ∀ a b, a ≠ b → 0 < l' a b := fun a b hab ↦ hl_pos (e a) (e b) (e.injective.ne hab)
  have hequiv : IsHyperidealTetrahedron l ↔
      0 < tetraQ1 (l' 0 1) (l' 0 2) (l' 0 3) (l' 1 2) (l' 1 3) (l' 2 3) := by
    rw [← isHyperidealTetrahedron_equiv_iff e l,
      isHyperidealTetrahedron_fin4_iff_tetraQ1_pos hl'_symm hl'_pos]
  have hQ_perm : ∀ (i j k h : W), i ≠ j → i ≠ k → i ≠ h → j ≠ k → j ≠ h → k ≠ h →
      tetraQ1 (l i j) (l i k) (l i h) (l j k) (l j h) (l k h) =
        tetraQ1 (l' 0 1) (l' 0 2) (l' 0 3) (l' 1 2) (l' 1 3) (l' 2 3) := by
    intro i j k h hij hik hih hjk hjh hkh
    let f : Fin 4 → W := ![i, j, k, h]
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by assumption) |
        exact absurd hab.symm (by assumption)
    let φ : Fin 4 ≃ W := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hW]⟩)
    let σ : Fin 4 ≃ Fin 4 := φ.trans e.symm
    have hl_sub :
        tetrahedronGram (fun a b ↦ l (φ a) (φ b)) = (tetrahedronGram l').submatrix σ σ := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · rw [tetrahedronGram_apply_of_ne _ hab, Matrix.submatrix_apply,
          tetrahedronGram_apply_of_ne l' (σ.injective.ne hab)]
        simp [l', σ]
    have hdet_eq : Matrix.det (tetrahedronGram (fun a b ↦ l (φ a) (φ b))) =
        Matrix.det (tetrahedronGram l') := by
      rw [hl_sub, Matrix.det_submatrix_equiv_self]
    rw [det_tetrahedronGram_fin4_eq_neg_tetraQ1 (fun a b ↦ l (φ a) (φ b))
        (fun a b ↦ hl_symm _ _),
      det_tetrahedronGram_fin4_eq_neg_tetraQ1 l' hl'_symm] at hdet_eq
    have hφ0 : φ 0 = i := rfl
    have hφ1 : φ 1 = j := rfl
    have hφ2 : φ 2 = k := rfl
    have hφ3 : φ 3 = h := rfl
    rw [hφ0, hφ1, hφ2, hφ3] at hdet_eq
    linarith
  rw [hequiv]
  constructor
  · intro hQ i j k h hij hik hih hjk hjh hkh
    rw [strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos
      (hl_pos i j hij) (hl_pos i k hik) (hl_pos i h hih) (l j k) (l j h) (l k h),
      hQ_perm i j k h hij hik hih hjk hjh hkh]
    exact hQ
  · intro htri
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have h03 : e 0 ≠ e 3 := e.injective.ne (by decide)
    have ht := htri (e 0) (e 1) (e 2) (e 3) h01 h02 h03
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    rwa [strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos
      (hl_pos _ _ h01) (hl_pos _ _ h02) (hl_pos _ _ h03) _ _ _] at ht

/-- The sphere-packing discriminant `Q₂(r_i, r_j, r_k, r_h)` expressed in `t_ν = tanh r_ν`. -/
noncomputable def tetraQ2 (ri rj rk rh : ℝ) : ℝ :=
  (Real.tanh ri + Real.tanh rj + Real.tanh rk + Real.tanh rh) ^ 2 -
    2 * (Real.tanh ri ^ 2 + Real.tanh rj ^ 2 + Real.tanh rk ^ 2 + Real.tanh rh ^ 2) + 4

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetraQ2`. -/
lemma tetraQ2_def (ri rj rk rh : ℝ) :
    tetraQ2 ri rj rk rh =
      (Real.tanh ri + Real.tanh rj + Real.tanh rk + Real.tanh rh) ^ 2 -
        2 * (Real.tanh ri ^ 2 + Real.tanh rj ^ 2 + Real.tanh rk ^ 2 + Real.tanh rh ^ 2) + 4 :=
  rfl

/-- Symmetry of `tetraQ2` in its first two arguments. -/
theorem tetraQ2_comm_12 (ri rj rk rh : ℝ) : tetraQ2 ri rj rk rh = tetraQ2 rj ri rk rh := by
  rw [tetraQ2_def, tetraQ2_def]; ring

/-- Symmetry of `tetraQ2` in its middle two arguments. -/
theorem tetraQ2_comm_23 (ri rj rk rh : ℝ) : tetraQ2 ri rj rk rh = tetraQ2 ri rk rj rh := by
  rw [tetraQ2_def, tetraQ2_def]; ring

/-- Symmetry of `tetraQ2` in its last two arguments. -/
theorem tetraQ2_comm_34 (ri rj rk rh : ℝ) : tetraQ2 ri rj rk rh = tetraQ2 ri rj rh rk := by
  rw [tetraQ2_def, tetraQ2_def]; ring

/-- Symmetry of `tetraQ2` swapping `(ri, rj)` with `(rk, rh)`. -/
theorem tetraQ2_swap_pairs (ri rj rk rh : ℝ) : tetraQ2 ri rj rk rh = tetraQ2 rk rh ri rj := by
  rw [tetraQ2_def, tetraQ2_def]; ring

private lemma cosh_add_eq_mul_tanh (a b : ℝ) :
    Real.cosh (a + b) = Real.cosh a * Real.cosh b * (1 + Real.tanh a * Real.tanh b) := by
  have ha : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [ha, hb]

private lemma tetraQ1_sp_factor (ci cj ck ch Aij Aik Aih Ajk Ajh Akh bi bj bk bh : ℝ)
    (hci : ci ≠ 0) (hcj : cj ≠ 0) (hck : ck ≠ 0) (hch : ch ≠ 0)
    (hbi : ci ^ 2 * bi = 1) (hbj : cj ^ 2 * bj = 1)
    (hbk : ck ^ 2 * bk = 1) (hbh : ch ^ 2 * bh = 1) :
    tetraQ1Raw (ci * cj * Aij) (ci * ck * Aik) (ci * ch * Aih)
        (cj * ck * Ajk) (cj * ch * Ajh) (ck * ch * Akh) =
      ci ^ 2 * cj ^ 2 * ck ^ 2 * ch ^ 2 *
        (Aij ^ 2 * bk * bh + Aik ^ 2 * bj * bh + Aih ^ 2 * bj * bk +
          Ajk ^ 2 * bi * bh + Ajh ^ 2 * bi * bk + Akh ^ 2 * bi * bj -
          Aij ^ 2 * Akh ^ 2 - Aik ^ 2 * Ajh ^ 2 - Aih ^ 2 * Ajk ^ 2 +
          2 * Aij * Aik * Ajk * bh + 2 * Aik * Aih * Akh * bj +
          2 * Ajk * Ajh * Akh * bi + 2 * Aij * Aih * Ajh * bk +
          2 * Aik * Aih * Ajk * Ajh + 2 * Aij * Aik * Ajh * Akh +
          2 * Aij * Aih * Ajk * Akh - bi * bj * bk * bh) := by
  have h1 : bi = 1 / ci ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hci) (by linarith)
  have h2 : bj = 1 / cj ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hcj) (by linarith)
  have h3 : bk = 1 / ck ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hck) (by linarith)
  have h4 : bh = 1 / ch ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hch) (by linarith)
  rw [h1, h2, h3, h4, tetraQ1Raw]
  field_simp [hci, hcj, hck, hch]

private lemma tetraQ1_sp_poly (ti tj tk th : ℝ) :
    (1 + ti * tj) ^ 2 * (1 - tk ^ 2) * (1 - th ^ 2) +
      (1 + ti * tk) ^ 2 * (1 - tj ^ 2) * (1 - th ^ 2) +
      (1 + ti * th) ^ 2 * (1 - tj ^ 2) * (1 - tk ^ 2) +
      (1 + tj * tk) ^ 2 * (1 - ti ^ 2) * (1 - th ^ 2) +
      (1 + tj * th) ^ 2 * (1 - ti ^ 2) * (1 - tk ^ 2) +
      (1 + tk * th) ^ 2 * (1 - ti ^ 2) * (1 - tj ^ 2) -
      (1 + ti * tj) ^ 2 * (1 + tk * th) ^ 2 - (1 + ti * tk) ^ 2 * (1 + tj * th) ^ 2 -
      (1 + ti * th) ^ 2 * (1 + tj * tk) ^ 2 +
      2 * (1 + ti * tj) * (1 + ti * tk) * (1 + tj * tk) * (1 - th ^ 2) +
      2 * (1 + ti * tk) * (1 + ti * th) * (1 + tk * th) * (1 - tj ^ 2) +
      2 * (1 + tj * tk) * (1 + tj * th) * (1 + tk * th) * (1 - ti ^ 2) +
      2 * (1 + ti * tj) * (1 + ti * th) * (1 + tj * th) * (1 - tk ^ 2) +
      2 * (1 + ti * tk) * (1 + ti * th) * (1 + tj * tk) * (1 + tj * th) +
      2 * (1 + ti * tj) * (1 + ti * tk) * (1 + tj * th) * (1 + tk * th) +
      2 * (1 + ti * tj) * (1 + ti * th) * (1 + tj * tk) * (1 + tk * th) -
      (1 - ti ^ 2) * (1 - tj ^ 2) * (1 - tk ^ 2) * (1 - th ^ 2) =
      4 * ((ti + tj + tk + th) ^ 2 - 2 * (ti ^ 2 + tj ^ 2 + tk ^ 2 + th ^ 2) + 4) := by
  ring

/-- Factorization of `tetraQ1` at sphere-packing edge lengths `l_{ab} = r_a + r_b` in terms of
`tetraQ2`. -/
theorem tetraQ1_spherePacking_eq (ri rj rk rh : ℝ) :
    tetraQ1 (ri + rj) (ri + rk) (ri + rh) (rj + rk) (rj + rh) (rk + rh) =
      4 * Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk ^ 2 * Real.cosh rh ^ 2 *
        tetraQ2 ri rj rk rh := by
  have hb (a : ℝ) : Real.cosh a ^ 2 * (1 - Real.tanh a ^ 2) = 1 := by
    have hc : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; exact Real.cosh_sq_sub_sinh_sq a
  rw [tetraQ1_eq_raw, tetraQ2_def, cosh_add_eq_mul_tanh ri rj, cosh_add_eq_mul_tanh ri rk,
    cosh_add_eq_mul_tanh ri rh, cosh_add_eq_mul_tanh rj rk, cosh_add_eq_mul_tanh rj rh,
    cosh_add_eq_mul_tanh rk rh,
    tetraQ1_sp_factor (Real.cosh ri) (Real.cosh rj) (Real.cosh rk) (Real.cosh rh)
      (1 + Real.tanh ri * Real.tanh rj) (1 + Real.tanh ri * Real.tanh rk)
      (1 + Real.tanh ri * Real.tanh rh) (1 + Real.tanh rj * Real.tanh rk)
      (1 + Real.tanh rj * Real.tanh rh) (1 + Real.tanh rk * Real.tanh rh)
      (1 - Real.tanh ri ^ 2) (1 - Real.tanh rj ^ 2) (1 - Real.tanh rk ^ 2)
      (1 - Real.tanh rh ^ 2) (Real.cosh_pos ri).ne' (Real.cosh_pos rj).ne'
      (Real.cosh_pos rk).ne' (Real.cosh_pos rh).ne' (hb ri) (hb rj) (hb rk) (hb rh),
    tetraQ1_sp_poly]
  ring

/-- Expression of `tetraQ2` as the normalized quotient of `tetraQ1` at sphere-packing lengths. -/
theorem tetraQ2_eq_div_tetraQ1 (ri rj rk rh : ℝ) :
    tetraQ2 ri rj rk rh =
      tetraQ1 (ri + rj) (ri + rk) (ri + rh) (rj + rk) (rj + rh) (rk + rh) /
        (4 * Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk ^ 2 * Real.cosh rh ^ 2) := by
  have hden :
      4 * Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk ^ 2 * Real.cosh rh ^ 2 ≠ 0 := by
    have := Real.cosh_pos ri
    have := Real.cosh_pos rj
    have := Real.cosh_pos rk
    have := Real.cosh_pos rh
    positivity
  rw [tetraQ1_spherePacking_eq, mul_div_cancel_left₀ _ hden]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Strict positivity of `tetraQ2` for all positive radii `ri, rj, rk, rh`. -/
theorem tetraQ2_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < tetraQ2 ri rj rk rh := by
  have hti : 0 < Real.tanh ri := tanh_pos_of_pos hi
  have htj : 0 < Real.tanh rj := tanh_pos_of_pos hj
  have htk : 0 < Real.tanh rk := tanh_pos_of_pos hk
  have hth : 0 < Real.tanh rh := tanh_pos_of_pos hh
  have hsi : Real.tanh ri ^ 2 < 1 := Real.tanh_sq_lt_one ri
  have hsj : Real.tanh rj ^ 2 < 1 := Real.tanh_sq_lt_one rj
  have hsk : Real.tanh rk ^ 2 < 1 := Real.tanh_sq_lt_one rk
  have hsh : Real.tanh rh ^ 2 < 1 := Real.tanh_sq_lt_one rh
  rw [tetraQ2_def]
  nlinarith [mul_pos hti htj, mul_pos hti htk, mul_pos hti hth,
    mul_pos htj htk, mul_pos htj hth, mul_pos htk hth]

/-- Positivity of `tetraQ1` at sphere-packing edge lengths for positive radii. -/
theorem tetraQ1_spherePacking_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < tetraQ1 (ri + rj) (ri + rk) (ri + rh) (rj + rk) (rj + rh) (rk + rh) := by
  rw [tetraQ1_spherePacking_eq]
  have := Real.cosh_pos ri
  have := Real.cosh_pos rj
  have := Real.cosh_pos rk
  have := Real.cosh_pos rh
  have := tetraQ2_pos hi hj hk hh
  positivity

/-- Every positive sphere-packing radius assignment `r : W → ℝ` on a 4-vertex type `W`
determines a genuine non-degenerate hyper-ideal tetrahedron with edge lengths `r a + r b`. -/
theorem isHyperidealTetrahedron_spherePacking {W : Type*} [Fintype W]
    (hW : Fintype.card W = 4) {r : W → ℝ} (hr : ∀ a, 0 < r a) :
    IsHyperidealTetrahedron (fun a b ↦ r a + r b) := by
  let e : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hW).symm
  let r' : Fin 4 → ℝ := fun a ↦ r (e a)
  have hr' : ∀ a, 0 < r' a := fun a ↦ hr (e a)
  rw [← isHyperidealTetrahedron_equiv_iff e (fun a b ↦ r a + r b)]
  refine (isHyperidealTetrahedron_fin4_iff_tetraQ1_pos
    (fun a b ↦ add_comm (r' a) (r' b)) (fun a b _ ↦ add_pos (hr' a) (hr' b))).mpr ?_
  exact tetraQ1_spherePacking_pos (hr' 0) (hr' 1) (hr' 2) (hr' 3)

/-- The admissible space `Ω_{ijkh}` of single-tetrahedron generalized sphere packing metrics
`r : Fin 4 → ℝ`. -/
def tetraAdmissibleSpace : Set (Fin 4 → ℝ) :=
  {r | (∀ a, 0 < r a) ∧ IsHyperidealTetrahedron (fun a b ↦ r a + r b)}

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetraAdmissibleSpace`. -/
lemma tetraAdmissibleSpace_def :
    tetraAdmissibleSpace =
      {r : Fin 4 → ℝ | (∀ a, 0 < r a) ∧ IsHyperidealTetrahedron (fun a b ↦ r a + r b)} :=
  rfl

/-- Membership characterization for `tetraAdmissibleSpace`. -/
@[simp, grind =]
theorem mem_tetraAdmissibleSpace_iff {r : Fin 4 → ℝ} :
    r ∈ tetraAdmissibleSpace ↔
      (∀ a, 0 < r a) ∧ IsHyperidealTetrahedron (fun a b ↦ r a + r b) :=
  Iff.rfl

/-- The admissible space of generalized sphere packing metrics on a single hyper-ideal tetrahedron
equals the entire positive orthant `ℝ_{>0}⁴`. -/
theorem tetraAdmissibleSpace_eq_posOrthant :
    tetraAdmissibleSpace = {r : Fin 4 → ℝ | ∀ a, 0 < r a} := by
  ext r
  simp only [mem_tetraAdmissibleSpace_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isHyperidealTetrahedron_spherePacking (Fintype.card_fin 4) h⟩⟩

/-- Convexity of the single-tetrahedron admissible space `tetraAdmissibleSpace`. -/
theorem convex_tetraAdmissibleSpace : Convex ℝ tetraAdmissibleSpace := by
  rw [tetraAdmissibleSpace_eq_posOrthant]
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul]
    exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- Openness of the single-tetrahedron admissible space `tetraAdmissibleSpace` in `Fin 4 → ℝ`. -/
theorem isOpen_tetraAdmissibleSpace : IsOpen tetraAdmissibleSpace := by
  rw [tetraAdmissibleSpace_eq_posOrthant,
    show {r : Fin 4 → ℝ | ∀ a, 0 < r a} = ⋂ a : Fin 4, (fun r : Fin 4 → ℝ ↦ r a) ⁻¹' Set.Ioi 0 by
      ext r; simp]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage (continuous_apply a)

end DiscriminantsAndLY

/-! ### Hyperbolic triangle angles, dihedral angles, and vertex triangle area -/

section AnglesAndArea

/-- Hyperbolic triangle angle opposite side `c` between sides `a` and `b`, computed via the
hyperbolic law of cosines `arccos ((cosh a * cosh b - cosh c) / (sinh a * sinh b))`. -/
noncomputable def hyperbolicTriangleAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b))

/-- Definitional unfolding of `Papers.arxiv_2309_01205.hyperbolicTriangleAngle`. -/
lemma hyperbolicTriangleAngle_def (a b c : ℝ) :
    hyperbolicTriangleAngle a b c =
      Real.arccos ((Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b)) :=
  rfl

/-- Symmetry of `hyperbolicTriangleAngle` in its two adjacent side lengths `a` and `b`. -/
theorem hyperbolicTriangleAngle_comm (a b c : ℝ) :
    hyperbolicTriangleAngle a b c = hyperbolicTriangleAngle b a c := by
  rw [hyperbolicTriangleAngle_def, hyperbolicTriangleAngle_def,
    mul_comm (Real.cosh a), mul_comm (Real.sinh a)]

private lemma one_sub_angle_ratio_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - ((Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b)) ^ 2 =
      (1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2) /
        (Real.sinh a * Real.sinh b) ^ 2 := by
  have hsa : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
  have hsb : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
  field_simp [hsa, hsb]
  rw [Real.sinh_sq, Real.sinh_sq]
  ring

private lemma cosh_triangle_poly_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htri : StrictTriangleInequalities a b c) :
    0 < 1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by
  rw [← four_mul_prod_sinh_eq]
  exact (strictTriangleInequalities_iff_prod_sinh_pos ha hb hc).mp htri

/-- Strict bound `|(cosh a * cosh b - cosh c) / (sinh a * sinh b)| < 1` for any positive sides
`a, b, c` satisfying `StrictTriangleInequalities a b c`. -/
theorem abs_cosh_mul_cosh_sub_cosh_div_lt_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    |(Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b)| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hnum := cosh_triangle_poly_pos ha hb hc htri
  have hsub : 0 < 1 - ((Real.cosh a * Real.cosh b - Real.cosh c) /
      (Real.sinh a * Real.sinh b)) ^ 2 := by
    rw [one_sub_angle_ratio_sq ha hb]
    exact div_pos hnum (sq_pos_of_pos (mul_pos hsa hsb))
  linarith

/-- Hyperbolic law of cosines recovery for `Real.cos (hyperbolicTriangleAngle a b c)`. -/
theorem cos_hyperbolicTriangleAngle {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    Real.cos (hyperbolicTriangleAngle a b c) =
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by
  have habs := abs_lt.mp (abs_cosh_mul_cosh_sub_cosh_div_lt_one ha hb hc htri)
  rw [hyperbolicTriangleAngle_def]
  exact Real.cos_arccos habs.1.le habs.2.le

/-- Every hyperbolic triangle angle with positive sides satisfying the strict triangle inequalities
lies strictly in `(0, π)`. -/
theorem hyperbolicTriangleAngle_mem_Ioo {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    hyperbolicTriangleAngle a b c ∈ Set.Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_cosh_mul_cosh_sub_cosh_div_lt_one ha hb hc htri)
  rw [hyperbolicTriangleAngle_def]
  exact ⟨Real.arccos_pos.mpr habs.2, Real.arccos_lt_pi.mpr habs.1⟩

/-- Positivity of `Real.sin (hyperbolicTriangleAngle a b c)` for positive sides satisfying
`StrictTriangleInequalities`. -/
theorem sin_hyperbolicTriangleAngle_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    0 < Real.sin (hyperbolicTriangleAngle a b c) := by
  have hmem := hyperbolicTriangleAngle_mem_Ioo ha hb hc htri
  exact Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2

/-- Exact formula for `Real.sin (hyperbolicTriangleAngle a b c)`. -/
theorem sin_hyperbolicTriangleAngle_eq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    Real.sin (hyperbolicTriangleAngle a b c) =
      Real.sqrt (1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2) /
        (Real.sinh a * Real.sinh b) := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hnum := (cosh_triangle_poly_pos ha hb hc htri).le
  rw [hyperbolicTriangleAngle_def, Real.sin_arccos, one_sub_angle_ratio_sq ha hb,
    Real.sqrt_div hnum, Real.sqrt_sq (mul_pos hsa hsb).le]

private lemma hyperbolicTriangleAngle_sum_lt_pi_aux {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c)
    (h1 : 0 < Real.cosh b * Real.cosh c - Real.cosh a)
    (h2 : 0 < Real.cosh a * Real.cosh c - Real.cosh b) :
    hyperbolicTriangleAngle b c a + hyperbolicTriangleAngle a c b +
      hyperbolicTriangleAngle a b c < Real.pi := by
  let A := hyperbolicTriangleAngle b c a
  let B := hyperbolicTriangleAngle a c b
  let C := hyperbolicTriangleAngle a b c
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have htriA : StrictTriangleInequalities b c a := strictTriangleInequalities_rotate.mp htri
  have htriB : StrictTriangleInequalities a c b := strictTriangleInequalities_comm_right.mp htri
  have hA_mem := hyperbolicTriangleAngle_mem_Ioo hb hc ha htriA
  have hB_mem := hyperbolicTriangleAngle_mem_Ioo ha hc hb htriB
  have hC_mem := hyperbolicTriangleAngle_mem_Ioo ha hb hc htri
  have hA_half : A < Real.pi / 2 := by
    dsimp only [A]; rw [hyperbolicTriangleAngle_def]
    exact Real.arccos_lt_pi_div_two.mpr (div_pos h1 (mul_pos hsb hsc))
  have hB_half : B < Real.pi / 2 := by
    dsimp only [B]; rw [hyperbolicTriangleAngle_def]
    exact Real.arccos_lt_pi_div_two.mpr (div_pos h2 (mul_pos hsa hsc))
  have hAB_mem : A + B ∈ Set.Icc 0 Real.pi := ⟨by linarith [hA_mem.1, hB_mem.1], by linarith⟩
  have hpiC_mem : Real.pi - C ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hC_mem.2], by linarith [hC_mem.1]⟩
  have hsinA_pos : 0 < Real.sin A := sin_hyperbolicTriangleAngle_pos hb hc ha htriA
  have hsinB_pos : 0 < Real.sin B := sin_hyperbolicTriangleAngle_pos ha hc hb htriB
  have hΔ : 0 ≤ 1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 :=
    (cosh_triangle_poly_pos ha hb hc htri).le
  have hsin_prod : Real.sin A * Real.sin B =
      (1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2) /
        (Real.sinh a * Real.sinh b * Real.sinh c ^ 2) := by
    rw [sin_hyperbolicTriangleAngle_eq hb hc ha htriA,
      sin_hyperbolicTriangleAngle_eq ha hc hb htriB]
    have hpolyA : 1 + 2 * Real.cosh b * Real.cosh c * Real.cosh a -
        Real.cosh b ^ 2 - Real.cosh c ^ 2 - Real.cosh a ^ 2 =
        1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
          Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by ring
    have hpolyB : 1 + 2 * Real.cosh a * Real.cosh c * Real.cosh b -
        Real.cosh a ^ 2 - Real.cosh c ^ 2 - Real.cosh b ^ 2 =
        1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
          Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by ring
    rw [hpolyA, hpolyB, div_mul_div_comm, Real.mul_self_sqrt hΔ]
    ring
  have hcos_sum : Real.cos A * Real.cos B + Real.cos C =
      Real.cosh c * (Real.sin A * Real.sin B) := by
    rw [cos_hyperbolicTriangleAngle hb hc ha htriA,
      cos_hyperbolicTriangleAngle ha hc hb htriB,
      cos_hyperbolicTriangleAngle ha hb hc htri, hsin_prod]
    field_simp [hsa.ne', hsb.ne', hsc.ne']
    rw [Real.sinh_sq]
    ring
  have hcos_diff : Real.cos (Real.pi - C) < Real.cos (A + B) := by
    have hcc : 1 < Real.cosh c := Real.one_lt_cosh.mpr hc.ne'
    have hpos : 0 < (Real.cosh c - 1) * (Real.sin A * Real.sin B) :=
      mul_pos (by linarith) (mul_pos hsinA_pos hsinB_pos)
    rw [Real.cos_add, Real.cos_pi_sub]
    linarith
  have hlt := (Real.strictAntiOn_cos.lt_iff_gt hpiC_mem hAB_mem).mp hcos_diff
  linarith

private lemma two_of_three_cosh_diff_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (0 < Real.cosh b * Real.cosh c - Real.cosh a ∧
      0 < Real.cosh a * Real.cosh c - Real.cosh b) ∨
    (0 < Real.cosh b * Real.cosh c - Real.cosh a ∧
      0 < Real.cosh a * Real.cosh b - Real.cosh c) ∨
    (0 < Real.cosh a * Real.cosh c - Real.cosh b ∧
      0 < Real.cosh a * Real.cosh b - Real.cosh c) := by
  have hca : 1 < Real.cosh a := Real.one_lt_cosh.mpr ha.ne'
  have hcb : 1 < Real.cosh b := Real.one_lt_cosh.mpr hb.ne'
  have hcc : 1 < Real.cosh c := Real.one_lt_cosh.mpr hc.ne'
  have hnot_pair : ∀ x y z : ℝ, 1 < x → 1 < y → 1 < z →
      ¬ (y * z ≤ x ∧ x * z ≤ y) := fun x y z hx hy hz ⟨h1, h2⟩ ↦ by nlinarith
  by_cases h1 : 0 < Real.cosh b * Real.cosh c - Real.cosh a <;>
    by_cases h2 : 0 < Real.cosh a * Real.cosh c - Real.cosh b <;>
    by_cases h3 : 0 < Real.cosh a * Real.cosh b - Real.cosh c
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact absurd ⟨by linarith, by linarith⟩ (hnot_pair _ _ _ hcb hcc hca)
  · exact Or.inr (Or.inr ⟨h2, h3⟩)
  · exact absurd ⟨by linarith, by linarith⟩ (hnot_pair _ _ _ hca hcc hcb)
  · exact absurd ⟨by linarith, by linarith⟩ (hnot_pair _ _ _ hca hcb hcc)
  · exact absurd ⟨by linarith, by linarith⟩ (hnot_pair _ _ _ hca hcb hcc)

/-- The sum of the three interior angles of a non-degenerate hyperbolic triangle is strictly less
than `π`. -/
theorem hyperbolicTriangleAngle_sum_lt_pi {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : StrictTriangleInequalities a b c) :
    hyperbolicTriangleAngle b c a + hyperbolicTriangleAngle a c b +
      hyperbolicTriangleAngle a b c < Real.pi := by
  rcases two_of_three_cosh_diff_pos ha hb hc with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact hyperbolicTriangleAngle_sum_lt_pi_aux ha hb hc htri h1 h2
  · have hsum := hyperbolicTriangleAngle_sum_lt_pi_aux ha hc hb
      (strictTriangleInequalities_comm_right.mp htri)
      (by rwa [mul_comm (Real.cosh c)]) h3
    rw [hyperbolicTriangleAngle_comm c b a] at hsum
    linarith
  · have hsum := hyperbolicTriangleAngle_sum_lt_pi_aux hb hc ha
      (strictTriangleInequalities_rotate.mp htri)
      (by rwa [mul_comm (Real.cosh c)]) (by rwa [mul_comm (Real.cosh b)])
    rw [hyperbolicTriangleAngle_comm c a b, hyperbolicTriangleAngle_comm b a c] at hsum
    linarith

/-- Dihedral angle `β_{ij, kh}` at edge `{ij}` of a hyper-ideal tetrahedron, defined as the
interior angle opposite `x^i_{kh}` in vertex triangle `△_i`. -/
noncomputable def dihedralAngle (lij lik lih ljk ljh lkh : ℝ) : ℝ :=
  hyperbolicTriangleAngle (vertexEdgeLength lij lik ljk)
    (vertexEdgeLength lij lih ljh) (vertexEdgeLength lik lih lkh)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.dihedralAngle`. -/
lemma dihedralAngle_def (lij lik lih ljk ljh lkh : ℝ) :
    dihedralAngle lij lik lih ljk ljh lkh =
      hyperbolicTriangleAngle (vertexEdgeLength lij lik ljk)
        (vertexEdgeLength lij lih ljh) (vertexEdgeLength lik lih lkh) :=
  rfl

/-- Symmetry of `dihedralAngle` under swapping the opposite pair `(lik, ljk) ↔ (lih, ljh)`. -/
theorem dihedralAngle_comm_back (lij lik lih ljk ljh lkh : ℝ) :
    dihedralAngle lij lik lih ljk ljh lkh = dihedralAngle lij lih lik ljh ljk lkh := by
  rw [dihedralAngle_def, dihedralAngle_def, hyperbolicTriangleAngle_comm,
    vertexEdgeLength_comm lik lih lkh]

/-- Every dihedral angle of a non-degenerate hyper-ideal tetrahedron lies strictly in `(0, π)`. -/
theorem dihedralAngle_mem_Ioo {lij lik lih ljk ljh lkh : ℝ}
    (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih)
    (hq : 0 < tetraQ1 lij lik lih ljk ljh lkh) :
    dihedralAngle lij lik lih ljk ljh lkh ∈ Set.Ioo 0 Real.pi := by
  rw [dihedralAngle_def]
  exact hyperbolicTriangleAngle_mem_Ioo (vertexEdgeLength_pos hij hik ljk)
    (vertexEdgeLength_pos hij hih ljh) (vertexEdgeLength_pos hik hih lkh)
    ((strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos hij hik hih ljk ljh lkh).mpr hq)

/-- **Cosine formula for the dihedral angle** `β_{ij, kh}` in terms of the six tetrahedron edge
lengths whenever `0 < lij, lik, lih` and `0 < tetraQ1 lij lik lih ljk ljh lkh`. -/
theorem cos_dihedralAngle {lij lik lih ljk ljh lkh : ℝ}
    (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih)
    (hq : 0 < tetraQ1 lij lik lih ljk ljh lkh) :
    Real.cos (dihedralAngle lij lik lih ljk ljh lkh) =
      (Real.cosh lik * Real.cosh lih + Real.cosh ljk * Real.cosh ljh +
        Real.cosh lij * Real.cosh lik * Real.cosh ljh +
        Real.cosh lij * Real.cosh lih * Real.cosh ljk -
        Real.sinh lij ^ 2 * Real.cosh lkh) /
        (Real.sqrt (2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
            Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1) *
          Real.sqrt (2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
            Real.cosh lij ^ 2 + Real.cosh lih ^ 2 + Real.cosh ljh ^ 2 - 1)) := by
  have hx1 := vertexEdgeLength_pos hij hik ljk
  have hx2 := vertexEdgeLength_pos hij hih ljh
  have hx3 := vertexEdgeLength_pos hik hih lkh
  have htri :=
    (strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos hij hik hih ljk ljh lkh).mpr hq
  rw [dihedralAngle_def, cos_hyperbolicTriangleAngle hx1 hx2 hx3 htri,
    cosh_vertexEdgeLength hij hik ljk, cosh_vertexEdgeLength hij hih ljh,
    cosh_vertexEdgeLength hik hih lkh, sinh_vertexEdgeLength hij hik ljk,
    sinh_vertexEdgeLength hij hih ljh]
  have hsij : Real.sinh lij ≠ 0 := (Real.sinh_pos_iff.mpr hij).ne'
  have hsik : Real.sinh lik ≠ 0 := (Real.sinh_pos_iff.mpr hik).ne'
  have hsih : Real.sinh lih ≠ 0 := (Real.sinh_pos_iff.mpr hih).ne'
  have hr1 : Real.sqrt (2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
      Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (four_add_cosh_poly_pos lij lik ljk)).ne'
  have hr2 : Real.sqrt (2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
      Real.cosh lij ^ 2 + Real.cosh lih ^ 2 + Real.cosh ljh ^ 2 - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (four_add_cosh_poly_pos lij lih ljh)).ne'
  generalize Real.sqrt (2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
    Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1) = R1 at hr1 ⊢
  generalize Real.sqrt (2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
    Real.cosh lij ^ 2 + Real.cosh lih ^ 2 + Real.cosh ljh ^ 2 - 1) = R2 at hr2 ⊢
  field_simp [hsij, hsik, hsih, hr1, hr2]
  rw [Real.sinh_sq]
  ring

/-- Vertex-exchange symmetry of `dihedralAngle` at edge `{ij}` under `(lik, lih) ↔ (ljk, ljh)`. -/
theorem dihedralAngle_comm_front {lij lik lih ljk ljh lkh : ℝ}
    (hij : 0 < lij) (hik : 0 < lik) (hih : 0 < lih) (hjk : 0 < ljk) (hjh : 0 < ljh)
    (hq : 0 < tetraQ1 lij lik lih ljk ljh lkh) :
    dihedralAngle lij lik lih ljk ljh lkh = dihedralAngle lij ljk ljh lik lih lkh := by
  have hq' : 0 < tetraQ1 lij ljk ljh lik lih lkh := by
    have heq : tetraQ1 lij ljk ljh lik lih lkh = tetraQ1 lij lik lih ljk ljh lkh := by
      rw [tetraQ1_eq_raw, tetraQ1_eq_raw, tetraQ1Raw, tetraQ1Raw]; ring
    linarith
  have hmem1 := dihedralAngle_mem_Ioo hij hik hih hq
  have hmem2 := dihedralAngle_mem_Ioo hij hjk hjh hq'
  refine Real.injOn_cos ⟨hmem1.1.le, hmem1.2.le⟩ ⟨hmem2.1.le, hmem2.2.le⟩ ?_
  rw [cos_dihedralAngle hij hik hih hq, cos_dihedralAngle hij hjk hjh hq']
  have hr1 : 2 * Real.cosh lij * Real.cosh lik * Real.cosh ljk +
      Real.cosh lij ^ 2 + Real.cosh lik ^ 2 + Real.cosh ljk ^ 2 - 1 =
      2 * Real.cosh lij * Real.cosh ljk * Real.cosh lik +
        Real.cosh lij ^ 2 + Real.cosh ljk ^ 2 + Real.cosh lik ^ 2 - 1 := by ring
  have hr2 : 2 * Real.cosh lij * Real.cosh lih * Real.cosh ljh +
      Real.cosh lij ^ 2 + Real.cosh lih ^ 2 + Real.cosh ljh ^ 2 - 1 =
      2 * Real.cosh lij * Real.cosh ljh * Real.cosh lih +
        Real.cosh lij ^ 2 + Real.cosh ljh ^ 2 + Real.cosh lih ^ 2 - 1 := by ring
  rw [hr1, hr2]
  ring

/-- Dihedral angle `β_{ij, kh}` of a single hyper-ideal tetrahedron with generalized sphere-packing
radii `(ri, rj, rk, rh)`. -/
noncomputable def spDihedralAngle (ri rj rk rh : ℝ) : ℝ :=
  dihedralAngle (ri + rj) (ri + rk) (ri + rh) (rj + rk) (rj + rh) (rk + rh)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.spDihedralAngle`. -/
lemma spDihedralAngle_def (ri rj rk rh : ℝ) :
    spDihedralAngle ri rj rk rh =
      dihedralAngle (ri + rj) (ri + rk) (ri + rh) (rj + rk) (rj + rh) (rk + rh) :=
  rfl

/-- Symmetry of `spDihedralAngle` in the two opposite radii `rk` and `rh`. -/
theorem spDihedralAngle_comm_back (ri rj rk rh : ℝ) :
    spDihedralAngle ri rj rk rh = spDihedralAngle ri rj rh rk := by
  rw [spDihedralAngle_def, spDihedralAngle_def, dihedralAngle_comm_back, add_comm rk rh]

/-- Symmetry of `spDihedralAngle` in the two incident radii `ri` and `rj` for positive radii. -/
theorem spDihedralAngle_comm_front {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    spDihedralAngle ri rj rk rh = spDihedralAngle rj ri rk rh := by
  rw [spDihedralAngle_def, spDihedralAngle_def,
    dihedralAngle_comm_front (add_pos hi hj) (add_pos hi hk) (add_pos hi hh)
      (add_pos hj hk) (add_pos hj hh) (tetraQ1_spherePacking_pos hi hj hk hh),
    add_comm ri rj]

/-- Every sphere-packing dihedral angle lies strictly in `(0, π)` for positive radii. -/
theorem spDihedralAngle_mem_Ioo {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    spDihedralAngle ri rj rk rh ∈ Set.Ioo 0 Real.pi :=
  dihedralAngle_mem_Ioo (add_pos hi hj) (add_pos hi hk) (add_pos hi hh)
    (tetraQ1_spherePacking_pos hi hj hk hh)

/-- Hyperbolic area `Area(△_i) = π - (β_{ij,kh} + β_{ik,jh} + β_{ih,jk})` of the vertex
triangle at vertex `i` for generalized sphere-packing radii `(ri, rj, rk, rh)`. -/
noncomputable def spVertexTriangleArea (ri rj rk rh : ℝ) : ℝ :=
  Real.pi -
    (spDihedralAngle ri rj rk rh + spDihedralAngle ri rk rj rh + spDihedralAngle ri rh rj rk)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.spVertexTriangleArea`. -/
lemma spVertexTriangleArea_def (ri rj rk rh : ℝ) :
    spVertexTriangleArea ri rj rk rh =
      Real.pi -
        (spDihedralAngle ri rj rk rh + spDihedralAngle ri rk rj rh +
          spDihedralAngle ri rh rj rk) :=
  rfl

/-- Strict positivity of the vertex-triangle hyperbolic area for positive radii. -/
theorem spVertexTriangleArea_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < spVertexTriangleArea ri rj rk rh := by
  let xjk := vertexEdgeLength (ri + rj) (ri + rk) (rj + rk)
  let xjh := vertexEdgeLength (ri + rj) (ri + rh) (rj + rh)
  let xkh := vertexEdgeLength (ri + rk) (ri + rh) (rk + rh)
  have hxjk : 0 < xjk := vertexEdgeLength_pos (add_pos hi hj) (add_pos hi hk) (rj + rk)
  have hxjh : 0 < xjh := vertexEdgeLength_pos (add_pos hi hj) (add_pos hi hh) (rj + rh)
  have hxkh : 0 < xkh := vertexEdgeLength_pos (add_pos hi hk) (add_pos hi hh) (rk + rh)
  have htri : StrictTriangleInequalities xjk xjh xkh :=
    (strictTriangleInequalities_vertexEdgeLength_iff_tetraQ1_pos
      (add_pos hi hj) (add_pos hi hk) (add_pos hi hh) (rj + rk) (rj + rh) (rk + rh)).mpr
      (tetraQ1_spherePacking_pos hi hj hk hh)
  have hsum := hyperbolicTriangleAngle_sum_lt_pi hxkh hxjh hxjk
    (strictTriangleInequalities_comm_left.mp (strictTriangleInequalities_rotate.mp htri))
  have h1 : spDihedralAngle ri rj rk rh = hyperbolicTriangleAngle xjh xjk xkh := by
    rw [spDihedralAngle_def, dihedralAngle_def, hyperbolicTriangleAngle_comm]
  have h2 : spDihedralAngle ri rk rj rh = hyperbolicTriangleAngle xkh xjk xjh := by
    rw [spDihedralAngle_def, dihedralAngle_def, hyperbolicTriangleAngle_comm]
    simp only [xjk, xkh, xjh, vertexEdgeLength_comm (ri + rk) (ri + rj), add_comm rk rj]
  have h3 : spDihedralAngle ri rh rj rk = hyperbolicTriangleAngle xkh xjh xjk := by
    rw [spDihedralAngle_def, dihedralAngle_def, hyperbolicTriangleAngle_comm]
    simp only [xkh, xjh, xjk, vertexEdgeLength_comm (ri + rh) (ri + rk),
      vertexEdgeLength_comm (ri + rh) (ri + rj), add_comm rh rk, add_comm rh rj]
  rw [spVertexTriangleArea_def, h1, h2, h3]
  linarith

/-- Symmetry of `spVertexTriangleArea` swapping `rj` and `rk`. -/
theorem spVertexTriangleArea_comm_23 (ri rj rk rh : ℝ) :
    spVertexTriangleArea ri rj rk rh = spVertexTriangleArea ri rk rj rh := by
  rw [spVertexTriangleArea_def, spVertexTriangleArea_def, spDihedralAngle_comm_back ri rh rj rk]
  ring

/-- Symmetry of `spVertexTriangleArea` swapping `rk` and `rh`. -/
theorem spVertexTriangleArea_comm_34 (ri rj rk rh : ℝ) :
    spVertexTriangleArea ri rj rk rh = spVertexTriangleArea ri rj rh rk := by
  rw [spVertexTriangleArea_def, spVertexTriangleArea_def, spDihedralAngle_comm_back ri rj rk rh]
  ring

/-- Symmetry of `spVertexTriangleArea` swapping `rj` and `rh`. -/
theorem spVertexTriangleArea_comm_24 (ri rj rk rh : ℝ) :
    spVertexTriangleArea ri rj rk rh = spVertexTriangleArea ri rh rk rj := by
  rw [spVertexTriangleArea_comm_23, spVertexTriangleArea_comm_34, spVertexTriangleArea_comm_23]

end AnglesAndArea

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness: constant edge length `2` on `Fin 4` satisfies `IsHyperidealTetrahedron`. -/
theorem isHyperidealTetrahedron_const_two :
    IsHyperidealTetrahedron (fun _ _ : Fin 4 ↦ (2 : ℝ)) := by
  simpa [show (1 : ℝ) + (1 : ℝ) = 2 by norm_num] using
    isHyperidealTetrahedron_spherePacking (Fintype.card_fin 4) (r := fun _ : Fin 4 ↦ (1 : ℝ))
      fun _ ↦ one_pos

/-- Positive non-vacuity witness for `IsHyperidealTetrahedron` on `Fin 4`. -/
theorem exists_isHyperidealTetrahedron :
    ∃ l : Fin 4 → Fin 4 → ℝ, IsHyperidealTetrahedron l :=
  ⟨fun _ _ ↦ 2, isHyperidealTetrahedron_const_two⟩

private lemma tetraQ1_witness_neg : tetraQ1 1 1 1 1 1 10 < 0 := by
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
    linarith
  have hexp_half_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_one_le : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_one_ge : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hc1_lo : (5 / 4 : ℝ) ≤ Real.cosh 1 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
    linarith
  have hc1_hi : Real.cosh 1 ≤ 5 / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hc10_lo : (512 : ℝ) ≤ Real.cosh 10 := by
    rw [Real.cosh_eq]
    have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
      have hpow : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := by gcongr; linarith
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
    linarith [Real.exp_pos (-10)]
  have hpoly : tetraQ1 1 1 1 1 1 10 = (5 * Real.cosh 1 ^ 2 + 4 * Real.cosh 1 ^ 3 - 1) +
      (4 * Real.cosh 1 ^ 2 + 4 * Real.cosh 1 ^ 3) * Real.cosh 10 -
      (Real.cosh 1 ^ 2 - 1) * Real.cosh 10 ^ 2 := by
    rw [tetraQ1_eq_raw, tetraQ1Raw]; ring
  rw [hpoly]
  have h_const : 5 * Real.cosh 1 ^ 2 + 4 * Real.cosh 1 ^ 3 - 1 ≤ 100 := by nlinarith
  have h_lin : 4 * Real.cosh 1 ^ 2 + 4 * Real.cosh 1 ^ 3 ≤ 90 := by nlinarith
  have h_quad : (9 / 16 : ℝ) ≤ Real.cosh 1 ^ 2 - 1 := by nlinarith
  nlinarith

/-- Negative non-tautology witness: there exist positive symmetric edge lengths on `Fin 4`
failing `IsHyperidealTetrahedron`. -/
theorem exists_pos_symm_not_isHyperidealTetrahedron :
    ∃ l : Fin 4 → Fin 4 → ℝ,
      (∀ a b, l a b = l b a) ∧ (∀ a b, a ≠ b → 0 < l a b) ∧ ¬ IsHyperidealTetrahedron l := by
  let l : Fin 4 → Fin 4 → ℝ := fun a b ↦ if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 10 else 1
  have hsymm : ∀ a b, l a b = l b a := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [l]
  have hpos : ∀ a b, a ≠ b → 0 < l a b := fun a b _ ↦ by
    fin_cases a <;> fin_cases b <;> norm_num [l]
  refine ⟨l, hsymm, hpos, fun htet ↦ ?_⟩
  have hq := (isHyperidealTetrahedron_fin4_iff_tetraQ1_pos hsymm hpos).mp htet
  have heq : l 0 1 = 1 ∧ l 0 2 = 1 ∧ l 0 3 = 1 ∧ l 1 2 = 1 ∧ l 1 3 = 1 ∧ l 2 3 = 10 := by
    norm_num [l]
  rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2] at hq
  linarith [tetraQ1_witness_neg]

end Witnesses

end Papers.arxiv_2309_01205
