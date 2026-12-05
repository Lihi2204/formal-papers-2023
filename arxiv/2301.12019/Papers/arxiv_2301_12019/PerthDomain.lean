module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_12019.ProblemSetting

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Perth Basin Domain, Geological Layers, Basal Flux Basis, and Boundary Measure

This module formalizes the physical geometry, geological stratification, basal heat-flux basis,
and prior covariance of Section 5.1 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Three-dimensional Perth Basin polyhedral box and geological layers**:
   `perthDomain` (`(0, 0.2714) × (0, 0.9) × (0, 1)`), bundled as `TauCeti.polyhedronBox`
   (`perthOpens` and `perthPolyOpens`), its openness, nonemptiness, boundedness, convexity, and
   preconnectedness; the three depth-stratified layers `perthLayer1`, `perthLayer2`,
   `perthLayer3`; piecewise-constant thermal conductivity `perthConductivity`; and the compact
   hyperparameter box `perthParamDomain` with reference midpoint `perthParamRef` and uniform
   bounds `0.360 ≤ κ_θ(x) ≤ 1.360`.
2. **Surface Dirichlet and basal inflow boundary facets**:
   `perthSurfaceBoundary` (`Γ_Dir := {0.2714} × [0, 0.9] × [0, 1]`), `perthBasalBoundary`
   (`Γ_In := {0} × [0, 0.9] × [0, 1]`), identification with the polyhedral facets
   `polyhedronFacet perthNu perthC (Sum.inl 0)` and `(Sum.inr 0)`, exact 2D Hausdorff measure `0.9`
   on both facets, and reduction of basal Hausdorff integrals to double interval integrals over
   `[0, 0.9] × [0, 1]`.
3. **$L^2(Γ_In)$-orthonormal quadratic basal flux basis and prior covariance**:
   the five normalized quadratic Legendre modes `perthFluxBasis`, their orthonormality
   (`perthFluxBasis_orthonormal` via both `perthBasalInner` and `μHE[2]` boundary integration),
   collocation unisolvence nodes `perthBasalNode`, and the positive-definite diagonal prior
   covariance `perthPriorCov`.

## Main declarations

* `Papers.arxiv_2301_12019.perthDomain`, `Papers.arxiv_2301_12019.perthOpens`,
  `Papers.arxiv_2301_12019.perthPolyOpens`,
  `Papers.arxiv_2301_12019.perthLayer1`, `Papers.arxiv_2301_12019.perthLayer2`,
  `Papers.arxiv_2301_12019.perthLayer3`,
  `Papers.arxiv_2301_12019.perthConductivity`,
  `Papers.arxiv_2301_12019.perthParamDomain`, `Papers.arxiv_2301_12019.perthParamRef`
* `Papers.arxiv_2301_12019.perthSurfaceBoundary`,
  `Papers.arxiv_2301_12019.perthBasalBoundary`,
  `Papers.arxiv_2301_12019.euclideanHausdorffMeasure_perthSurfaceFacet`,
  `Papers.arxiv_2301_12019.euclideanHausdorffMeasure_perthBasalFacet`,
  `Papers.arxiv_2301_12019.setIntegral_perthBasalFacet_eq`
* `Papers.arxiv_2301_12019.perthFluxBasis`,
  `Papers.arxiv_2301_12019.perthFluxBasis_orthonormal`,
  `Papers.arxiv_2301_12019.perthPriorCov`, `Papers.arxiv_2301_12019.perthPriorCov_posDef`

## Source correspondence

* Section 5.1, domain `\eqref{eq:Bayes:PerthBasinPDE}`,
  hyperparameter box `P`, and basal inflow boundary `Γ_In`.

## Formalization Notes

None in the domain geometry and prior definitions formalized in this file.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2301_12019

/-! ### 1. Perth Basin 3D Polyhedral Box, Geological Layers, and Parameter Box -/

section DomainAndConductivity

/-- Lower coordinate bounds `(0, 0, 0)` of the Perth Basin box domain. -/
def perthBoundsLo : Fin 3 → ℝ := ![0, 0, 0]

/-- Upper coordinate bounds `(0.2714, 0.9, 1)` of the Perth Basin box domain. -/
noncomputable def perthBoundsHi : Fin 3 → ℝ := ![0.2714, 0.9, 1]

/-- Open Perth Basin domain `Ω = (0, 0.2714) × (0, 0.9) × (0, 1)` as a `TauCeti.polyhedronBox`. -/
noncomputable def perthOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.polyhedronBox perthBoundsLo perthBoundsHi

/-- Half-space unit outer normals for the Perth Basin box. -/
noncomputable def perthNu : Fin 3 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  TauCeti.polyhedronBoxNormal (ι := Fin 3)

/-- Half-space thresholds for the Perth Basin box. -/
noncomputable def perthC : Fin 3 ⊕ Fin 3 → ℝ :=
  TauCeti.polyhedronBoxThreshold perthBoundsLo perthBoundsHi

/-- `TauCeti.openPolyhedronOpens` presentation of `perthOpens`. -/
noncomputable def perthPolyOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.openPolyhedronOpens perthNu perthC

theorem perthPolyOpens_eq_perthOpens : perthPolyOpens = perthOpens :=
  TauCeti.openPolyhedronOpens_polyhedronBox perthBoundsLo perthBoundsHi

/-- Non-dimensionalized 3D Perth Basin domain `(0, 0.2714) × (0, 0.9) × (0, 1)`. -/
def perthDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioo 0 0.2714 ∧ x 1 ∈ Set.Ioo 0 0.9 ∧ x 2 ∈ Set.Ioo 0 1}

theorem mem_perthDomain_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ perthDomain ↔
      (0 < x 0 ∧ x 0 < 0.2714) ∧ (0 < x 1 ∧ x 1 < 0.9) ∧ (0 < x 2 ∧ x 2 < 1) :=
  Iff.rfl

theorem coe_perthOpens_eq_perthDomain :
    (perthOpens : Set (EuclideanSpace ℝ (Fin 3))) = perthDomain := by
  ext x
  simp only [perthOpens, TauCeti.coe_polyhedronBox, perthBoundsLo, perthBoundsHi,
    mem_perthDomain_iff, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

theorem openPolyhedron_perth_eq_perthDomain :
    TauCeti.openPolyhedron perthNu perthC = perthDomain := by
  have h : (perthPolyOpens : Set (EuclideanSpace ℝ (Fin 3))) = perthOpens :=
    congrArg SetLike.coe perthPolyOpens_eq_perthOpens
  rw [perthPolyOpens, TauCeti.coe_openPolyhedronOpens] at h
  exact h.trans coe_perthOpens_eq_perthDomain

theorem isOpen_perthDomain : IsOpen perthDomain := by
  rw [← coe_perthOpens_eq_perthDomain]; exact perthOpens.isOpen

theorem nonempty_perthDomain : perthDomain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0.05, 0.45, 0.5], ?_⟩
  simp [mem_perthDomain_iff]; norm_num

theorem nonempty_openPolyhedron_perth : (TauCeti.openPolyhedron perthNu perthC).Nonempty := by
  rw [openPolyhedron_perth_eq_perthDomain]; exact nonempty_perthDomain

theorem isBounded_perthDomain : Bornology.IsBounded perthDomain := by
  rw [← coe_perthOpens_eq_perthDomain]
  exact TauCeti.isBounded_polyhedronBox perthBoundsLo perthBoundsHi

theorem isBounded_openPolyhedron_perth :
    Bornology.IsBounded (TauCeti.openPolyhedron perthNu perthC) := by
  rw [openPolyhedron_perth_eq_perthDomain]; exact isBounded_perthDomain

theorem isPreconnected_openPolyhedron_perth :
    IsPreconnected (TauCeti.openPolyhedron perthNu perthC) :=
  (TauCeti.convex_openPolyhedron perthNu perthC).isPreconnected

/-- Upper geological layer `Ω₁ ⊂ Ω` (`0 < x₀ < 0.09`). -/
def perthLayer1 : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ perthDomain | x 0 < 0.09}

/-- Middle geological layer `Ω₂ ⊂ Ω` (`0.09 ≤ x₀ < 0.18`). -/
def perthLayer2 : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ perthDomain | 0.09 ≤ x 0 ∧ x 0 < 0.18}

/-- Lower geological layer `Ω₃ ⊂ Ω` (`0.18 ≤ x₀ < 0.2714`). -/
def perthLayer3 : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ perthDomain | 0.18 ≤ x 0}

theorem perthLayer1_nonempty : perthLayer1.Nonempty :=
  ⟨WithLp.toLp 2 ![0.045, 0.45, 0.5], by simp [perthLayer1, mem_perthDomain_iff]; norm_num⟩

theorem perthLayer2_nonempty : perthLayer2.Nonempty :=
  ⟨WithLp.toLp 2 ![0.135, 0.45, 0.5], by simp [perthLayer2, mem_perthDomain_iff]; norm_num⟩

theorem perthLayer3_nonempty : perthLayer3.Nonempty :=
  ⟨WithLp.toLp 2 ![0.225, 0.45, 0.5], by simp [perthLayer3, mem_perthDomain_iff]; norm_num⟩

theorem perthDomain_eq_union_layers :
    perthDomain = perthLayer1 ∪ perthLayer2 ∪ perthLayer3 := by
  ext x
  simp only [Set.mem_union, perthLayer1, perthLayer2, perthLayer3, Set.mem_sep_iff]
  constructor
  · intro hx
    rcases lt_or_ge (x 0) 0.09 with h1 | h1
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · rcases lt_or_ge (x 0) 0.18 with h2 | h2
      · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
      · exact Or.inr ⟨hx, h2⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

theorem perthLayers_pairwiseDisjoint :
    Disjoint perthLayer1 perthLayer2 ∧
      Disjoint perthLayer1 perthLayer3 ∧ Disjoint perthLayer2 perthLayer3 :=
  ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2.1],
   Set.disjoint_left.mpr fun _ h1 h3 ↦ by linarith [h1.2, h3.2],
   Set.disjoint_left.mpr fun _ h2 h3 ↦ by linarith [h2.2.2, h3.2]⟩

/-- Piecewise-constant thermal conductivity field `κ_θ` across the three Perth Basin layers. -/
noncomputable def perthConductivity (θ : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x 0 < 0.09 then θ 0 else if x 0 < 0.18 then θ 1 else θ 2

theorem perthConductivity_eq_on_layer1 {θ : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ perthLayer1) : perthConductivity θ x = θ 0 := by
  simp [perthConductivity, hx.2]

theorem perthConductivity_eq_on_layer2 {θ : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ perthLayer2) : perthConductivity θ x = θ 1 := by
  have h1 : ¬ x 0 < 0.09 := not_lt.mpr hx.2.1
  simp [perthConductivity, h1, hx.2.2]

theorem perthConductivity_eq_on_layer3 {θ : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ perthLayer3) : perthConductivity θ x = θ 2 := by
  have h1 : ¬ x 0 < 0.09 := not_lt.mpr (by linarith [hx.2])
  have h2 : ¬ x 0 < 0.18 := not_lt.mpr hx.2
  simp [perthConductivity, h1, h2]

theorem measurable_perthConductivity (θ : Fin 3 → ℝ) : Measurable (perthConductivity θ) := by
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const measurable_const)

/-- Compact hyperparameter domain `P := [0.453, 1.360] × [0.448, 1.343] × [0.360, 1.081]`. -/
def perthParamDomain : Set (Fin 3 → ℝ) :=
  {θ | θ 0 ∈ Set.Icc 0.453 1.360 ∧ θ 1 ∈ Set.Icc 0.448 1.343 ∧ θ 2 ∈ Set.Icc 0.360 1.081}

theorem mem_perthParamDomain_iff (θ : Fin 3 → ℝ) :
    θ ∈ perthParamDomain ↔
      (0.453 ≤ θ 0 ∧ θ 0 ≤ 1.360) ∧
      (0.448 ≤ θ 1 ∧ θ 1 ≤ 1.343) ∧
      (0.360 ≤ θ 2 ∧ θ 2 ≤ 1.081) :=
  Iff.rfl

theorem isCompact_perthParamDomain : IsCompact perthParamDomain := by
  let f : Fin 3 → Set ℝ
    | 0 => Set.Icc 0.453 1.360
    | 1 => Set.Icc 0.448 1.343
    | 2 => Set.Icc 0.360 1.081
  have heq : perthParamDomain = Set.univ.pi f := by
    ext θ; simp [perthParamDomain, Fin.forall_fin_succ, f]
  rw [heq]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- Reference midpoint hyperparameter configuration `θ_ref ∈ P`. -/
def perthParamRef : Fin 3 → ℝ
  | 0 => 0.9065
  | 1 => 0.8955
  | 2 => 0.7205

theorem perthParamRef_zero : perthParamRef 0 = 0.9065 := rfl
theorem perthParamRef_one : perthParamRef 1 = 0.8955 := rfl
theorem perthParamRef_two : perthParamRef 2 = 0.7205 := rfl

theorem perthParamRef_mem : perthParamRef ∈ perthParamDomain := by
  simp [perthParamDomain, perthParamRef]; norm_num

theorem nonempty_perthParamDomain : perthParamDomain.Nonempty :=
  ⟨perthParamRef, perthParamRef_mem⟩

/-- Uniform ellipticity bounds `0.360 ≤ κ_θ(x) ≤ 1.360` for all `θ ∈ P` and `x ∈ Ω`. -/
theorem perthConductivity_bounds {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0.360 ≤ perthConductivity θ x ∧ perthConductivity θ x ≤ 1.360 := by
  rcases hθ with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  dsimp [perthConductivity]
  split_ifs <;> constructor <;> linarith

theorem perthConductivity_pos {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < perthConductivity θ x :=
  lt_of_lt_of_le (by norm_num) (perthConductivity_bounds hθ x).1

theorem abs_perthConductivity_le (θ : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |perthConductivity θ x| ≤ |θ 0| + |θ 1| + |θ 2| := by
  have h0 := abs_nonneg (θ 0); have h1 := abs_nonneg (θ 1); have h2 := abs_nonneg (θ 2)
  dsimp [perthConductivity]; split_ifs <;> linarith

end DomainAndConductivity

/-! ### 2. Surface Dirichlet Facet, Basal Inflow Facet, and Hausdorff Integration -/

section BoundaryFacets

/-- Surface Dirichlet boundary `Γ_Dir := {0.2714} × [0, 0.9] × [0, 1]`. -/
def perthSurfaceBoundary : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = 0.2714 ∧ x 1 ∈ Set.Icc 0 0.9 ∧ x 2 ∈ Set.Icc 0 1}

/-- Basal inflow boundary `Γ_In := {0} × [0, 0.9] × [0, 1]`. -/
def perthBasalBoundary : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = 0 ∧ x 1 ∈ Set.Icc 0 0.9 ∧ x 2 ∈ Set.Icc 0 1}

/-- Closed Perth Basin domain `[0, 0.2714] × [0, 0.9] × [0, 1]`. -/
theorem closedPolyhedron_perth_eq :
    TauCeti.closedPolyhedron perthNu perthC =
      {x : EuclideanSpace ℝ (Fin 3) |
        (0 ≤ x 0 ∧ x 0 ≤ 0.2714) ∧ (0 ≤ x 1 ∧ x 1 ≤ 0.9) ∧ (0 ≤ x 2 ∧ x 2 ≤ 1)} := by
  ext x
  simp only [TauCeti.mem_closedPolyhedron_iff, Sum.forall, perthNu, perthC,
    TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
    TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_le_neg_iff,
    conj_trivial, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hu, hl⟩
    refine ⟨⟨hl 0, hu 0⟩, ⟨hl 1, hu 1⟩, ⟨hl 2, hu 2⟩⟩
  · rintro ⟨⟨hl0, hu0⟩, ⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩
    exact ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩

theorem closure_perthPolyOpens_eq :
    closure (TauCeti.openPolyhedron perthNu perthC) = TauCeti.closedPolyhedron perthNu perthC :=
  TauCeti.closure_openPolyhedron_eq_closedPolyhedron nonempty_openPolyhedron_perth

theorem perthSurfaceFacet_eq :
    TauCeti.polyhedronFacet perthNu perthC (Sum.inl 0) = perthSurfaceBoundary := by
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter nonempty_openPolyhedron_perth,
    closedPolyhedron_perth_eq]
  ext x
  simp only [Set.mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, perthNu, perthC,
    TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxThreshold_inl,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, perthBoundsHi,
    Matrix.cons_val_zero, perthSurfaceBoundary, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hx1, hx2⟩, hx0⟩; exact ⟨hx0, hx1, hx2⟩
  · rintro ⟨hx0, hx1, hx2⟩; exact ⟨⟨⟨by linarith, hx0.le⟩, hx1, hx2⟩, hx0⟩

theorem perthBasalFacet_eq :
    TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0) = perthBasalBoundary := by
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter nonempty_openPolyhedron_perth,
    closedPolyhedron_perth_eq]
  ext x
  simp only [Set.mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, perthNu, perthC,
    TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxThreshold_inr,
    inner_neg_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
    neg_inj, perthBoundsLo, Matrix.cons_val_zero, perthBasalBoundary, Set.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hx1, hx2⟩, hx0⟩; exact ⟨hx0, hx1, hx2⟩
  · rintro ⟨hx0, hx1, hx2⟩; exact ⟨⟨⟨hx0.ge, by norm_num [hx0]⟩, hx1, hx2⟩, hx0⟩

private def perthSliceEmbed (x0 : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x0, q 0, q 1]

private lemma perthSliceEmbed_isometry (x0 : ℝ) : Isometry (perthSliceEmbed x0) := by
  refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [perthSliceEmbed, Real.norm_eq_abs, sq_abs]

private def perthRect2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Set.Icc 0 0.9 ∧ q 1 ∈ Set.Icc 0 1}

private lemma perthSliceEmbed_image_rect (x0 : ℝ) :
    perthSliceEmbed x0 '' perthRect2D =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 = x0 ∧ x 1 ∈ Set.Icc 0 0.9 ∧ x 2 ∈ Set.Icc 0 1} := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact ⟨rfl, hq0, hq1⟩
  · rintro ⟨hx0, hx1, hx2⟩
    refine ⟨WithLp.toLp 2 ![x 1, x 2], ⟨hx1, hx2⟩, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [perthSliceEmbed, hx0]

private lemma volume_perthRect2D : volume perthRect2D = ENNReal.ofReal 0.9 := by
  have hpi : perthRect2D =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        (Set.univ.pi ![Set.Icc (0 : ℝ) 0.9, Set.Icc (0 : ℝ) 1]) := by
    ext q
    simp only [perthRect2D, Set.mem_Icc, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1⟩
  rw [hpi, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc, sub_zero]

theorem euclideanHausdorffMeasure_perthSurfaceFacet :
    μHE[2] (TauCeti.polyhedronFacet perthNu perthC (Sum.inl 0)) = ENNReal.ofReal 0.9 := by
  rw [perthSurfaceFacet_eq, perthSurfaceBoundary, ← perthSliceEmbed_image_rect 0.2714,
    (perthSliceEmbed_isometry 0.2714).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volume_perthRect2D]

theorem euclideanHausdorffMeasure_perthSurfaceFacet_pos :
    0 < μHE[2] (TauCeti.polyhedronFacet perthNu perthC (Sum.inl 0)) := by
  rw [euclideanHausdorffMeasure_perthSurfaceFacet, ENNReal.ofReal_pos]; norm_num

theorem euclideanHausdorffMeasure_perthBasalFacet :
    μHE[2] (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0)) = ENNReal.ofReal 0.9 := by
  rw [perthBasalFacet_eq, perthBasalBoundary, ← perthSliceEmbed_image_rect 0,
    (perthSliceEmbed_isometry 0).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volume_perthRect2D]

theorem euclideanHausdorffMeasure_perthBasalFacet_pos :
    0 < μHE[2] (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0)) := by
  rw [euclideanHausdorffMeasure_perthBasalFacet, ENNReal.ofReal_pos]; norm_num

private lemma measure_map_perthSliceEmbed_zero :
    Measure.map (perthSliceEmbed 0) (volume.restrict perthRect2D) =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0)) := by
  rw [perthBasalFacet_eq, perthBasalBoundary, ← perthSliceEmbed_image_rect 0]
  have hiso := perthSliceEmbed_isometry 0
  ext A hA
  rw [Measure.map_apply hiso.continuous.measurable hA, Measure.restrict_apply hA,
    Measure.restrict_apply (hA.preimage hiso.continuous.measurable)]
  have him : perthSliceEmbed 0 '' ((perthSliceEmbed 0 ⁻¹' A) ∩ perthRect2D) =
      A ∩ (perthSliceEmbed 0 '' perthRect2D) := by
    ext x; constructor
    · rintro ⟨q, ⟨hqA, hqB⟩, rfl⟩; exact ⟨hqA, q, hqB, rfl⟩
    · rintro ⟨hxA, q, hqB, rfl⟩; exact ⟨q, ⟨hxA, hqB⟩, rfl⟩
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    ← hiso.euclideanHausdorffMeasure_image, him]

/-- Surface integral over the basal facet `Γ_In` equals the double interval integral over
`[0, 0.9] × [0, 1]`. -/
theorem setIntegral_perthBasalFacet_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContinuousOn f (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0))) :
    ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0), f x ∂μHE[2] =
      ∫ y in (0 : ℝ)..0.9, ∫ z in (0 : ℝ)..1, f (WithLp.toLp 2 ![0, y, z]) := by
  have hmeas_facet : MeasurableSet (TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0)) :=
    TauCeti.measurableSet_polyhedronFacet perthNu perthC (Sum.inr 0)
  have hcomp_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (perthSliceEmbed 0 q))
      perthRect2D := by
    refine hf.comp (perthSliceEmbed_isometry 0).continuous.continuousOn fun q hq ↦ ?_
    rw [perthBasalFacet_eq, perthBasalBoundary, ← perthSliceEmbed_image_rect 0]
    exact ⟨q, hq, rfl⟩
  rw [← measure_map_perthSliceEmbed_zero,
    MeasureTheory.integral_map (perthSliceEmbed_isometry 0).continuous.aemeasurable
      (by
        rw [measure_map_perthSliceEmbed_zero]
        exact hf.aestronglyMeasurable hmeas_facet)]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun q ↦ (q 0, q 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun q ↦ by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
      measurable_toFun := by
        refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
      measurable_invFun :=
        ((PiLp.continuous_apply 2 _ 0).measurable.prodMk
          (PiLp.continuous_apply 2 _ 1).measurable) }
  have hmp_e2 : MeasurePreserving e2 volume volume := by
    have hcomp : (fun p : ℝ × ℝ ↦ e2 p) =
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
      ext ⟨y, z⟩ i; fin_cases i <;> rfl
    rw [show (e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = _ from hcomp]
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hpre : e2 ⁻¹' perthRect2D = Set.Icc (0 : ℝ) 0.9 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨y, z⟩; simp only [Set.mem_preimage, perthRect2D, Set.mem_Icc, Set.mem_prod,
      Set.mem_ofPred_eq, e2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hmap_rect : Measure.map e2 (volume.restrict (Set.Icc (0 : ℝ) 0.9 ×ˢ Set.Icc (0 : ℝ) 1)) =
      volume.restrict perthRect2D := by
    rw [← hpre]; exact (hmp_e2.restrict_preimage_emb e2.measurableEmbedding perthRect2D).map_eq
  have hint_prod :
      ∫ q in perthRect2D, f (perthSliceEmbed 0 q) =
        ∫ p : ℝ × ℝ in Set.Icc (0 : ℝ) 0.9 ×ˢ Set.Icc (0 : ℝ) 1, f (perthSliceEmbed 0 (e2 p)) := by
    rw [← hmap_rect, MeasureTheory.integral_map e2.measurable.aemeasurable ?_]
    rw [hmap_rect]
    exact hcomp_cont.aestronglyMeasurable
      ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
        (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable))
  have he2_cont : Continuous (e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
    have heq : (e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
        fun p ↦ p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 := by
      ext ⟨y, z⟩ i; fin_cases i <;> simp [e2]
    rw [heq]; fun_prop
  have hcomp_rect_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ f (perthSliceEmbed 0 (e2 p)))
        (Set.Icc (0 : ℝ) 0.9 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hcomp_cont.comp he2_cont.continuousOn fun p hp ↦ ?_
    rw [← hpre] at hp; exact hp
  have hint_on :
      IntegrableOn (fun p : ℝ × ℝ ↦ f (perthSliceEmbed 0 (e2 p)))
        (Set.Icc (0 : ℝ) 0.9 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    hcomp_rect_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hint_prod, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_on]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num)]
  rfl

end BoundaryFacets

/-! ### 3. Orthonormal Quadratic Basal Flux Basis and Prior Covariance -/

section BasalFluxAndPrior

/-- Five $L^2([0, 0.9] \times [0, 1])$-orthonormal quadratic polynomials on `Γ_In` varying in
the east--west (`z`) or north--south (`y`) direction. -/
noncomputable def perthFluxBasis : Fin 5 → (ℝ × ℝ) → ℝ
  | 0, _ => Real.sqrt 10 / 3
  | 1, (_, z) => (2 * Real.sqrt 30 / 3) * (z - 1 / 2)
  | 2, (y, _) => (2 * Real.sqrt 30 / 3) * ((10 / 9) * y - 1 / 2)
  | 3, (_, z) => (10 * Real.sqrt 2) * (z ^ 2 - z + 1 / 6)
  | 4, (y, _) => (10 * Real.sqrt 2) * (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6)

theorem perthFluxBasis_zero (p : ℝ × ℝ) : perthFluxBasis 0 p = Real.sqrt 10 / 3 := rfl
theorem perthFluxBasis_one (p : ℝ × ℝ) :
    perthFluxBasis 1 p = (2 * Real.sqrt 30 / 3) * (p.2 - 1 / 2) := rfl
theorem perthFluxBasis_two (p : ℝ × ℝ) :
    perthFluxBasis 2 p = (2 * Real.sqrt 30 / 3) * ((10 / 9) * p.1 - 1 / 2) := rfl
theorem perthFluxBasis_three (p : ℝ × ℝ) :
    perthFluxBasis 3 p = (10 * Real.sqrt 2) * (p.2 ^ 2 - p.2 + 1 / 6) := rfl
theorem perthFluxBasis_four (p : ℝ × ℝ) :
    perthFluxBasis 4 p = (10 * Real.sqrt 2) * (((10 / 9) * p.1) ^ 2 - (10 / 9) * p.1 + 1 / 6) := rfl

theorem continuous_perthFluxBasis (j : Fin 5) : Continuous (perthFluxBasis j) := by
  fin_cases j
  · exact continuous_const
  · change Continuous (fun p : ℝ × ℝ ↦ (2 * Real.sqrt 30 / 3) * (p.2 - 1 / 2)); fun_prop
  · change Continuous (fun p : ℝ × ℝ ↦ (2 * Real.sqrt 30 / 3) * ((10 / 9) * p.1 - 1 / 2))
    fun_prop
  · change Continuous (fun p : ℝ × ℝ ↦ (10 * Real.sqrt 2) * (p.2 ^ 2 - p.2 + 1 / 6)); fun_prop
  · change Continuous
      (fun p : ℝ × ℝ ↦ (10 * Real.sqrt 2) * (((10 / 9) * p.1) ^ 2 - (10 / 9) * p.1 + 1 / 6))
    fun_prop

/-- Surface inner product on `[0, 0.9] × [0, 1]`. -/
noncomputable def perthBasalInner (f g : (ℝ × ℝ) → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..0.9, ∫ z in (0 : ℝ)..1, f (y, z) * g (y, z)

theorem perthBasalInner_def (f g : (ℝ × ℝ) → ℝ) :
    perthBasalInner f g = ∫ y in (0 : ℝ)..0.9, ∫ z in (0 : ℝ)..1, f (y, z) * g (y, z) :=
  rfl

lemma intervalIntegral_poly4 (a₀ a₁ a₂ a₃ a₄ b : ℝ) :
    (∫ t in (0 : ℝ)..b, a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) =
      a₀ * b + a₁ * (b ^ 2 / 2) + a₂ * (b ^ 3 / 3) + a₃ * (b ^ 4 / 4) + a₄ * (b ^ 5 / 5) := by
  let F : ℝ → ℝ := fun t ↦
    a₀ * t + a₁ * (t ^ 2 / 2) + a₂ * (t ^ 3 / 3) + a₃ * (t ^ 4 / 4) + a₄ * (t ^ 5 / 5)
  have hderiv : ∀ t : ℝ,
      HasDerivAt F (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) t := fun t ↦ by
    have d0 : HasDerivAt (fun x : ℝ ↦ a₀ * x) a₀ t := by simpa using (hasDerivAt_id t).const_mul a₀
    have d1 : HasDerivAt (fun x : ℝ ↦ a₁ * (x ^ 2 / 2)) (a₁ * t) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).const_mul a₁ using 1; ring
    have d2 : HasDerivAt (fun x : ℝ ↦ a₂ * (x ^ 3 / 3)) (a₂ * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const 3).const_mul a₂ using 1; ring
    have d3 : HasDerivAt (fun x : ℝ ↦ a₃ * (x ^ 4 / 4)) (a₃ * t ^ 3) t := by
      convert ((hasDerivAt_pow 4 t).div_const 4).const_mul a₃ using 1; ring
    have d4 : HasDerivAt (fun x : ℝ ↦ a₄ * (x ^ 5 / 5)) (a₄ * t ^ 4) t := by
      convert ((hasDerivAt_pow 5 t).div_const 5).const_mul a₄ using 1; ring
    exact (((d0.add d1).add d2).add d3).add d4
  have hcont : Continuous (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 b)]
  simp [F]

private noncomputable def perthFluxScale : Fin 5 → ℝ
  | 0 => Real.sqrt 10 / 3
  | 1 => 2 * Real.sqrt 30 / 3
  | 2 => 2 * Real.sqrt 30 / 3
  | 3 => 10 * Real.sqrt 2
  | 4 => 10 * Real.sqrt 2

private noncomputable def perthFluxY : Fin 5 → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | 2 => fun y ↦ (10 / 9) * y - 1 / 2
  | 3 => fun _ ↦ 1
  | 4 => fun y ↦ ((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6

private noncomputable def perthFluxZ : Fin 5 → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun z ↦ z - 1 / 2
  | 2 => fun _ ↦ 1
  | 3 => fun z ↦ z ^ 2 - z + 1 / 6
  | 4 => fun _ ↦ 1

private lemma perthFluxBasis_eq_sep (i : Fin 5) (y z : ℝ) :
    perthFluxBasis i (y, z) = perthFluxScale i * (perthFluxY i y * perthFluxZ i z) := by
  fin_cases i <;> simp [perthFluxBasis, perthFluxScale, perthFluxY, perthFluxZ]

private lemma perthBasalInner_sep (i j : Fin 5) :
    perthBasalInner (perthFluxBasis i) (perthFluxBasis j) =
      (perthFluxScale i * perthFluxScale j) *
        ((∫ y in (0 : ℝ)..0.9, perthFluxY i y * perthFluxY j y) *
          (∫ z in (0 : ℝ)..1, perthFluxZ i z * perthFluxZ j z)) := by
  have h1 : ∀ y z : ℝ, perthFluxBasis i (y, z) * perthFluxBasis j (y, z) =
      (perthFluxScale i * perthFluxScale j) *
        ((perthFluxY i y * perthFluxY j y) * (perthFluxZ i z * perthFluxZ j z)) := fun y z ↦ by
    rw [perthFluxBasis_eq_sep i y z, perthFluxBasis_eq_sep j y z]; ring
  rw [perthBasalInner_def]
  simp_rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

private lemma int_z_one : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    (1 : ℝ) = 1 + 0 * z + 0 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4)), intervalIntegral_poly4]
  norm_num

private lemma int_z_lin : (∫ z in (0 : ℝ)..1, z - 1 / 2) = 0 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    z - 1 / 2 = (-1 / 2) + 1 * z + 0 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4)), intervalIntegral_poly4]
  norm_num

private lemma int_z_quad : (∫ z in (0 : ℝ)..1, z ^ 2 - z + 1 / 6) = 0 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    z ^ 2 - z + 1 / 6 = (1 / 6) + (-1) * z + 1 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_z_lin_sq : (∫ z in (0 : ℝ)..1, (z - 1 / 2) * (z - 1 / 2)) = 1 / 12 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    (z - 1 / 2) * (z - 1 / 2) = (1 / 4) + (-1) * z + 1 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_z_lin_quad :
    (∫ z in (0 : ℝ)..1, (z - 1 / 2) * (z ^ 2 - z + 1 / 6)) = 0 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    (z - 1 / 2) * (z ^ 2 - z + 1 / 6) =
      (-1 / 12) + (2 / 3) * z + (-3 / 2) * z ^ 2 + 1 * z ^ 3 + 0 * z ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_z_quad_lin :
    (∫ z in (0 : ℝ)..1, (z ^ 2 - z + 1 / 6) * (z - 1 / 2)) = 0 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    (z ^ 2 - z + 1 / 6) * (z - 1 / 2) =
      (-1 / 12) + (2 / 3) * z + (-3 / 2) * z ^ 2 + 1 * z ^ 3 + 0 * z ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_z_quad_sq :
    (∫ z in (0 : ℝ)..1, (z ^ 2 - z + 1 / 6) * (z ^ 2 - z + 1 / 6)) = 1 / 180 := by
  rw [intervalIntegral.integral_congr (fun z _ ↦ (by ring :
    (z ^ 2 - z + 1 / 6) * (z ^ 2 - z + 1 / 6) =
      (1 / 36) + (-1 / 3) * z + (4 / 3) * z ^ 2 + (-2) * z ^ 3 + 1 * z ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_one : (∫ _ in (0 : ℝ)..0.9, (1 : ℝ)) = 9 / 10 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    (1 : ℝ) = 1 + 0 * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)), intervalIntegral_poly4]
  norm_num

private lemma int_y_lin : (∫ y in (0 : ℝ)..0.9, (10 / 9) * y - 1 / 2) = 0 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    (10 / 9) * y - 1 / 2 = (-1 / 2) + (10 / 9) * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_quad :
    (∫ y in (0 : ℝ)..0.9, ((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) = 0 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    ((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6 =
      (1 / 6) + (-10 / 9) * y + (100 / 81) * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_lin_sq :
    (∫ y in (0 : ℝ)..0.9, ((10 / 9) * y - 1 / 2) * ((10 / 9) * y - 1 / 2)) = 3 / 40 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    ((10 / 9) * y - 1 / 2) * ((10 / 9) * y - 1 / 2) =
      (1 / 4) + (-10 / 9) * y + (100 / 81) * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_lin_quad :
    (∫ y in (0 : ℝ)..0.9,
      ((10 / 9) * y - 1 / 2) * (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6)) = 0 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    ((10 / 9) * y - 1 / 2) * (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) =
      (-1 / 12) + (20 / 27) * y + (-150 / 81) * y ^ 2 + (1000 / 729) * y ^ 3 + 0 * y ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_quad_lin :
    (∫ y in (0 : ℝ)..0.9,
      (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) * ((10 / 9) * y - 1 / 2)) = 0 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) * ((10 / 9) * y - 1 / 2) =
      (-1 / 12) + (20 / 27) * y + (-150 / 81) * y ^ 2 + (1000 / 729) * y ^ 3 + 0 * y ^ 4)),
    intervalIntegral_poly4]
  norm_num

private lemma int_y_quad_sq :
    (∫ y in (0 : ℝ)..0.9,
      (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) *
        (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6)) = 1 / 200 := by
  rw [intervalIntegral.integral_congr (fun y _ ↦ (by ring :
    (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) *
      (((10 / 9) * y) ^ 2 - (10 / 9) * y + 1 / 6) =
      (1 / 36) + (-10 / 27) * y + (400 / 243) * y ^ 2 + (-2000 / 729) * y ^ 3 +
        (10000 / 6561) * y ^ 4)), intervalIntegral_poly4]
  norm_num

private lemma int_perthFluxY (i j : Fin 5) :
    (∫ y in (0 : ℝ)..0.9, perthFluxY i y * perthFluxY j y) =
      if (i = 2 ∧ j = 2) then 3 / 40
      else if (i = 4 ∧ j = 4) then 1 / 200
      else if (i ∈ ({0, 1, 3} : Finset (Fin 5)) ∧ j ∈ ({0, 1, 3} : Finset (Fin 5))) then 9 / 10
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [perthFluxY, mul_one, one_mul] <;>
    simp only [int_y_one, int_y_lin, int_y_quad, int_y_lin_sq, int_y_lin_quad,
      int_y_quad_lin, int_y_quad_sq] <;>
    norm_num

private lemma int_perthFluxZ (i j : Fin 5) :
    (∫ z in (0 : ℝ)..1, perthFluxZ i z * perthFluxZ j z) =
      if (i = 1 ∧ j = 1) then 1 / 12
      else if (i = 3 ∧ j = 3) then 1 / 180
      else if (i ∈ ({0, 2, 4} : Finset (Fin 5)) ∧ j ∈ ({0, 2, 4} : Finset (Fin 5))) then 1
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [perthFluxZ, mul_one, one_mul] <;>
    simp only [int_z_one, int_z_lin, int_z_quad, int_z_lin_sq, int_z_lin_quad,
      int_z_quad_lin, int_z_quad_sq] <;>
    norm_num

/-- Orthonormality of the 5 quadratic basal flux modes in $L^2([0, 0.9] \times [0, 1])$. -/
theorem perthFluxBasis_orthonormal (i j : Fin 5) :
    perthBasalInner (perthFluxBasis i) (perthFluxBasis j) = if i = j then 1 else 0 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [perthBasalInner_sep, int_perthFluxY, int_perthFluxZ]
  fin_cases i <;> fin_cases j <;> simp only [perthFluxScale] <;> norm_num <;>
    ring_nf <;> simp only [h10, h30, h2] <;> norm_num

/-- Surface-Hausdorff orthonormality of the 5 basal flux modes on the basal boundary facet `Γ_In`.
-/
theorem setIntegral_perthBasalFacet_perthFluxBasis (i j : Fin 5) :
    ∫ x in TauCeti.polyhedronFacet perthNu perthC (Sum.inr 0),
        perthFluxBasis i (x 1, x 2) * perthFluxBasis j (x 1, x 2) ∂μHE[2] =
      if i = j then 1 else 0 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      perthFluxBasis i (x 1, x 2) * perthFluxBasis j (x 1, x 2)) := by
    refine Continuous.mul ((continuous_perthFluxBasis i).comp ?_)
      ((continuous_perthFluxBasis j).comp ?_) <;>
      exact (PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 2)
  rw [setIntegral_perthBasalFacet_eq hcont.continuousOn]
  simpa [perthBasalInner] using perthFluxBasis_orthonormal i j

/-- Five unisolvent collocation nodes on the basal boundary `[0, 0.9] × [0, 1]`. -/
noncomputable def perthBasalNode : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (0, 1 / 2)
  | 2 => (0, 1)
  | 3 => (9 / 20, 0)
  | 4 => (9 / 10, 0)

theorem perthFluxBasis_unisolvent {c : Fin 5 → ℝ}
    (hc : ∀ k : Fin 5, ∑ j : Fin 5, c j * perthFluxBasis j (perthBasalNode k) = 0) :
    c = 0 := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4
  simp only [Fin.sum_univ_five, perthBasalNode, perthFluxBasis] at h0 h1 h2 h3 h4
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs10 : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs30 : Real.sqrt 30 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linarith : 5 * Real.sqrt 2 * c 3 = 0)).resolve_left
    (mul_ne_zero (by norm_num) hs2)
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 * Real.sqrt 30 / 3) * c 1 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs30) (by norm_num))
  have hc4 : c 4 = 0 := (mul_eq_zero.mp (by linarith : 5 * Real.sqrt 2 * c 4 = 0)).resolve_left
    (mul_ne_zero (by norm_num) hs2)
  have hc2 : c 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 * Real.sqrt 30 / 3) * c 2 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs30) (by norm_num))
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith : (Real.sqrt 10 / 3) * c 0 = 0)).resolve_left
    (div_ne_zero hs10 (by norm_num))
  ext j; fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]

/-- Diagonal prior variance entries for the Perth Basin basal heat-flux modes: largest on the
constant mode, intermediate on linear modes, and smallest on quadratic modes. -/
noncomputable def perthPriorDiag : Fin 5 → ℝ
  | 0 => 1
  | 1 => 1 / 10
  | 2 => 1 / 10
  | 3 => 1 / 100
  | 4 => 1 / 100

/-- Diagonal Gaussian prior covariance matrix `Σ_pr ∈ ℝ^{5 × 5}` for the Perth Basin basal flux. -/
noncomputable def perthPriorCov : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal perthPriorDiag

theorem perthPriorCov_def : perthPriorCov = Matrix.diagonal perthPriorDiag := rfl

theorem perthPriorCov_posDef : perthPriorCov.PosDef := by
  rw [perthPriorCov_def]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [perthPriorDiag]

theorem perthPriorCov_hierarchy :
    perthPriorCov 3 3 = perthPriorCov 4 4 ∧
      perthPriorCov 4 4 < perthPriorCov 1 1 ∧
      perthPriorCov 1 1 = perthPriorCov 2 2 ∧
      perthPriorCov 2 2 < perthPriorCov 0 0 := by
  simp [perthPriorCov, perthPriorDiag]; norm_num

end BasalFluxAndPrior

end Papers.arxiv_2301_12019
