module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azer Akhmedov, "Big Tiles in Hyperbolic
   Groups", arXiv:2309.02607, https://arxiv.org/abs/2309.02607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02607/README.md.
-/

public import PaperLib.Geometry.Group.AcylindricalBoundary
public import PaperLib.Geometry.Group.CayleyAction
public import PaperLib.Geometry.Group.HyperbolicCentralizers
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Papers.arxiv_2309_02607.Permanence

import PaperLib.Geometry.Group.AcylindricalTrichotomy
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Big Tiles in Word-Hyperbolic Groups

Formalizes Gromov boundary dynamics, loxodromic separation estimates, the two-stage tiling
construction, and Property `(P)` for non-elementary and general word-hyperbolic groups from Azer
Akhmedov, *"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`), under standard Lean axioms:

- **Cayley graph loxodromics and boundary density**: on the unit-edge Cayley graph of a finite
  symmetric generating set `S` (with or without `1 ∈ S`), `γ` is loxodromic iff `¬ IsOfFinOrder γ`,
  with attracting/repelling fixed points `attractingPt` and `repellingPt`, North–South dynamics on
  `∂Γ`, infinitude of `∂Γ`, density of attracting points, repelling points, and endpoint pairs, and
  maximality of the pointwise boundary stabilizer among finite normal subgroups.
- **Loxodromic power word-length growth**: without nontrivial finite normal subgroups, for finite
  `B ⊆ Γ \ {1}` and `N : ℕ`, some non-torsion `ξ` satisfies `|ξ^{m i} b ξ^{m j}|_S > N` for all
  `m ≥ 1`, `i, j ∈ {-1, 1}`, and `b ∈ B`.
- **Single-element tile extension and Property `(P)`**: without nontrivial finite normal subgroups,
  every nonempty finite `K ⊆ Γ` extends to a tile `K ∪ {ξ}` (with `Group.IsLeftTile` counterpart for
  all finite `K` and `K = ∅` sharpness witness on `FreeGroup (Fin 2)`). Quotienting by the maximal
  finite normal subgroup yields Property `(P)` for all non-elementary word-hyperbolic groups and
  hence for all nontrivial word-hyperbolic groups (`Group.HasTilingProperty` unconditionally).

## Main declarations

- `Papers.arxiv_2309_02607.isLoxodromic_mulCayley_iff_not_isOfFinOrder`,
  `Papers.arxiv_2309_02607.isLoxodromic_mulCayley_iff_not_isOfFinOrder_of_symm`
- `Papers.arxiv_2309_02607.attractingPt`, `Papers.arxiv_2309_02607.repellingPt`,
  `Papers.arxiv_2309_02607.exists_forall_smul_mem_open_attractingPt_repellingPt`
- `Papers.arxiv_2309_02607.infinite_gromovBoundary_of_isNonElementaryWordHyperbolic`,
  `Papers.arxiv_2309_02607.dense_attractingPt_of_isNonElementaryWordHyperbolic`,
  `Papers.arxiv_2309_02607.dense_repellingPt_of_isNonElementaryWordHyperbolic`,
  `Papers.arxiv_2309_02607.dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic`,
  `Papers.arxiv_2309_02607.finite_and_normal_boundaryPointwiseStabilizer`,
  `Papers.arxiv_2309_02607.finite_normal_iff_le_boundaryPointwiseStabilizer`
- `Papers.arxiv_2309_02607.exists_not_isOfFinOrder_wordLength_gt`,
  `Papers.arxiv_2309_02607.counterexample_lemma1_eta_selection_freeGroup_two`
- `Papers.arxiv_2309_02607.exists_isTile_union_singleton`,
  `Papers.arxiv_2309_02607.exists_isLeftTile_union_singleton`,
  `Papers.arxiv_2309_02607.not_exists_isTile_empty_union_singleton_freeGroup_two`
- `Papers.arxiv_2309_02607.hasPropertyP_of_isNonElementaryWordHyperbolic_of_no_finite_normal`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_isNonElementaryWordHyperbolic`,
  `Papers.arxiv_2309_02607.hasTilingProperty_of_isWordHyperbolicGroup`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_isWordHyperbolicGroup`,
  `Papers.arxiv_2309_02607.exists_isTile_superset_of_isWordHyperbolicGroup`,
  `Papers.arxiv_2309_02607.hasPropertyP_freeGroup_fin_two_wordHyperbolic`

## Source correspondence

In `Tnew.tex`:
- Lines 58–59: `hasTilingProperty_of_isWordHyperbolicGroup`,
  `hasPropertyP_of_isWordHyperbolicGroup`, `exists_isTile_superset_of_isWordHyperbolicGroup`.
- Lines 193–198: recalls Gromov `δ`-hyperbolicity (used via `Metric.IsGromovHyperbolicWith` in
  Proposition 1).
- Lines 206–207 & 259–412 (Proposition 1): `exists_isTile_union_singleton`,
  `exists_isLeftTile_union_singleton`,
  `hasPropertyP_of_isNonElementaryWordHyperbolic_of_no_finite_normal`.
- Lines 210–219: `isLoxodromic_mulCayley_iff_not_isOfFinOrder`, `attractingPt`, `repellingPt`,
  `exists_forall_smul_mem_open_attractingPt_repellingPt`.
- Lines 222–230 (Proposition 2 `(a)`–`(d)`):
  `infinite_gromovBoundary_of_isNonElementaryWordHyperbolic`,
  `dense_attractingPt_of_isNonElementaryWordHyperbolic`,
  `dense_repellingPt_of_isNonElementaryWordHyperbolic`,
  `dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic`,
  `finite_and_normal_boundaryPointwiseStabilizer`,
  `finite_normal_iff_le_boundaryPointwiseStabilizer`.
- Lines 238–251 (Lemma 1): `exists_not_isOfFinOrder_wordLength_gt`,
  `counterexample_lemma1_eta_selection_freeGroup_two`.
- Lines 415–418 (Proposition 3): `hasPropertyP_of_isNonElementaryWordHyperbolic`.

## Formalization Notes

- In `Tnew.tex` (`arXiv:2309.02607`), line 206 (Proposition 1), tiles have cardinality `≥ 2`
  (line 69), so `K = ∅` cannot yield a tile `∅ ∪ {ξ} = {ξ}`
  (`not_exists_isTile_empty_union_singleton_freeGroup_two`); Proposition 1 holds for nonempty finite
  `K` (`exists_isTile_union_singleton`) and unconditionally for `Group.IsLeftTile`
  (`exists_isLeftTile_union_singleton`).
- In `Tnew.tex` (`arXiv:2309.02607`), lines 242–250 (Lemma 1), the `η`-selection condition
  `{a'(P) : a' ∈ A ∪ {1}} ∩ Fix(η) = ∅` allows `η = b` (`b ∈ B`), giving `(η^l)^m b (η^l)^{-m} = b`
  for all `l, m ≥ 1` (`counterexample_lemma1_eta_selection_freeGroup_two`), and line 250 omits the
  boundary argument in `η^{i p} b^k η^{j q}(p_r) ∈ U`; Lemma 1 holds via open-neighborhood shrinking
  on `∂Γ` and Gromov-product linear growth (`exists_not_isOfFinOrder_wordLength_gt`).
-/

@[expose] public section

open Filter Finset Function PaperLib Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2309_02607

/-! ### 1. Cayley Graph Loxodromics, Boundary Endpoints, and Fixed-Point Density -/

section CayleyBoundary

private lemma isAcylindrical_mulCayley_of_finite_gen {Γ : Type*} [Group Γ] {S : Set Γ}
    (hfin : S.Finite) (hgen : Subgroup.closure S = ⊤) [Fact (SimpleGraph.mulCayley S).Connected] :
    MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
  have _ : Finite S := hfin.to_subtype
  let P : Group.Generators Γ S := ⟨Subtype.val, by simpa using hgen⟩
  have hacyl : ∀ (T : Set Γ) [Fact (SimpleGraph.mulCayley T).Connected], Set.range P.val = T →
      MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley T).toUnitMetricGraph.Point := by
    rintro T _ rfl; exact P.isAcylindrical_mulCayley_of_finite
  exact hacyl S Subtype.range_coe
private lemma dist_vertex_one_smul_eq_cayleyWordLength' {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected] (g : Γ) :
    dist (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
      (g • (.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) =
      (Group.cayleyWordLength S g : ℝ) := by
  rw [SimpleGraph.smul_mulCayley_vertex, mul_one, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left]
private lemma dist_vertex_vertex_eq_cayleyWordLength {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected] (g₁ g₂ : Γ) :
    dist (MetricGraph.Point.vertex g₁ : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
      (.vertex g₂ : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) =
      (Group.cayleyWordLength S (g₁⁻¹ * g₂) : ℝ) := by
  rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
    Group.cayleyWordDist_def]
private lemma finite_of_isBounded_orbit_vertex_one' {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    (hbd : Bornology.IsBounded (Set.range fun g : Γ ↦
      g • (MetricGraph.Point.vertex (1 : Γ) :
        (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))) : Finite Γ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)).mp hbd
  have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨1, rfl⟩))
  have hball : ∀ g : Γ, g ∈ Group.cayleyBall S ⌊R⌋₊ := fun g ↦ by
    have hd : dist (g • (.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))
        (.vertex (1 : Γ)) ≤ R := Metric.mem_closedBall.mp (hR ⟨g, rfl⟩)
    rw [dist_comm, dist_vertex_one_smul_eq_cayleyWordLength' hS g] at hd
    exact hS.cayleyWordLength_le_iff.mp ((Nat.le_floor_iff hR0).mpr hd)
  have _ : Finite (Group.cayleyBall S ⌊R⌋₊) := (Group.finite_cayleyBall hS.finite ⌊R⌋₊).to_subtype
  exact Finite.of_injective (fun g : Γ ↦ (⟨g, hball g⟩ : Group.cayleyBall S ⌊R⌋₊))
    fun _ _ h ↦ congrArg Subtype.val h

/-- On `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` for finite symmetric generating `S ⊆ Γ`
(without requiring `1 ∈ S`), `γ ∈ Γ` acts loxodromically iff `¬ IsOfFinOrder γ`. -/
theorem isLoxodromic_mulCayley_iff_not_isOfFinOrder_of_symm {Γ : Type*} [Group Γ] {S : Set Γ}
    (hfin : S.Finite) (hSymm : S⁻¹ = S) (hgen : Subgroup.closure S = ⊤)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point] {γ : Γ} :
    MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point γ ↔
      ¬ IsOfFinOrder γ := by
  refine ⟨fun h ↦ h.not_isOfFinOrder, fun hγ ↦ ?_⟩
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hfin hgen
  let S₁ : Set Γ := insert (1 : Γ) S
  have hS₁ : Group.IsFiniteSymmGenSet S₁ := ⟨hfin.insert 1, Set.mem_insert 1 S,
    by rw [Set.inv_insert, inv_one, hSymm], by rw [Subgroup.closure_insert_one, hgen]⟩
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  rcases MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic (G := Γ) o γ with hbd | hlox
  · exfalso
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hbd
    have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨1, rfl⟩))
    have hball : ∀ n : ℕ, γ ^ n ∈ Group.cayleyBall S₁ ⌊R⌋₊ := fun n ↦ by
      have hd : dist ((γ ^ n) • o) o ≤ R := Metric.mem_closedBall.mp
        (hR ⟨⟨γ ^ n, Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), zpow_natCast γ n⟩⟩, rfl⟩)
      have hd_eq : dist o ((γ ^ n) • o) = (Group.cayleyWordLength S₁ (γ ^ n) : ℝ) := by
        dsimp only [o]; rw [SimpleGraph.smul_mulCayley_vertex, mul_one,
          SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, ← SimpleGraph.mulCayley_insert_one S,
          hS₁.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left]
      rw [dist_comm, hd_eq] at hd
      exact hS₁.cayleyWordLength_le_iff.mp ((Nat.le_floor_iff hR0).mpr hd)
    have _ : Finite (Group.cayleyBall S₁ ⌊R⌋₊) :=
      (Group.finite_cayleyBall hS₁.finite ⌊R⌋₊).to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨γ ^ n, hball n⟩ : Group.cayleyBall S₁ ⌊R⌋₊))
    have hpow_eq : γ ^ i = γ ^ j := congrArg Subtype.val heq
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm hpow_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine hγ (isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩)
    exact mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, hpow_eq, mul_one])
  · exact hlox

/-- On the unit-edge Cayley graph of `S` (`Group.IsFiniteSymmGenSet S`), `γ` acts loxodromically
iff `¬ IsOfFinOrder γ`. -/
theorem isLoxodromic_mulCayley_iff_not_isOfFinOrder {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point] {γ : Γ} :
    MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point γ ↔
      ¬ IsOfFinOrder γ :=
  isLoxodromic_mulCayley_iff_not_isOfFinOrder_of_symm hS.finite hS.inv_eq_self hS.closure_eq_top

/-- Attracting fixed point $P_a(\gamma) \in \partial \Gamma$ of non-torsion $\gamma$ on the Gromov
boundary of `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` based at `.vertex 1`. -/
noncomputable def attractingPt {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    Metric.GromovBoundary
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) :=
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
  ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).posFix (.vertex (1 : Γ))

/-- Repelling fixed point $P_r(\gamma) \in \partial \Gamma$ of non-torsion $\gamma$ on the Gromov
boundary of `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` based at `.vertex 1`. -/
noncomputable def repellingPt {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    Metric.GromovBoundary
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) :=
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
  ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).negFix (.vertex (1 : Γ))

/-- Definitional unfolding of `attractingPt` as `MulAction.IsLoxodromic.posFix`. -/
theorem attractingPt_def {Γ : Type*} [Group Γ] (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    attractingPt hΓ hS hγ =
      ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).posFix (.vertex (1 : Γ)) := rfl

/-- Definitional unfolding of `repellingPt` as `MulAction.IsLoxodromic.negFix`. -/
theorem repellingPt_def {Γ : Type*} [Group Γ] (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    repellingPt hΓ hS hγ =
      ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).negFix (.vertex (1 : Γ)) := rfl

/-- A non-torsion element `γ` fixes its attracting boundary point `attractingPt hΓ hS hγ`. -/
theorem smul_attractingPt {Γ : Type*} [Group Γ] (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    γ • attractingPt hΓ hS hγ = attractingPt hΓ hS hγ := by
  intro _ _; exact ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).smul_posFix (.vertex 1)

/-- A non-torsion element `γ` fixes its repelling boundary point `repellingPt hΓ hS hγ`. -/
theorem smul_repellingPt {Γ : Type*} [Group Γ] (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    γ • repellingPt hΓ hS hγ = repellingPt hΓ hS hγ := by
  intro _ _; exact ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).smul_negFix (.vertex 1)

/-- The attracting and repelling boundary points of a non-torsion element are distinct. -/
theorem attractingPt_ne_repellingPt {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    attractingPt hΓ hS hγ ≠ repellingPt hΓ hS hγ := by
  intro _ _; exact ((isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ).posFix_ne_negFix _

/-- North–South contraction on `∂Γ` for non-torsion `γ`: for open neighborhoods `U` of
`attractingPt hΓ hS hγ` and `V` of `repellingPt hΓ hS hγ`, some `N ≥ 1` satisfies `γ^n(∂Γ \ V) ⊆ U`
and `γ^{-n}(∂Γ \ U) ⊆ V` for all `n > N`. -/
theorem exists_forall_smul_mem_open_attractingPt_repellingPt {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    {γ : Γ} (hγ : ¬ IsOfFinOrder γ) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    ∀ {U V : Set (Metric.GromovBoundary o)}, IsOpen U → IsOpen V →
      attractingPt hΓ hS hγ ∈ U → repellingPt hΓ hS hγ ∈ V →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N < n →
        (∀ p : Metric.GromovBoundary o, p ∉ V → (γ ^ n) • p ∈ U) ∧
        (∀ p : Metric.GromovBoundary o, p ∉ U → (γ ^ (-(n : ℤ))) • p ∈ V) := by
  intro _ _ o U V hU hV haU hrV
  obtain ⟨U', hU', rfl⟩ := (Metric.isClosedEmbedding_inr o).isInducing.isOpen_iff.mp hU
  obtain ⟨V', hV', rfl⟩ := (Metric.isClosedEmbedding_inr o).isInducing.isOpen_iff.mp hV
  let hlox := (isLoxodromic_mulCayley_iff_not_isOfFinOrder hS).mpr hγ
  have haU' : Metric.GromovCompactification.inr o (hlox.posFix o) ∈ U' := haU
  have hrV' : Metric.GromovCompactification.inr o (hlox.negFix o) ∈ V' := hrV
  obtain ⟨N₁, hN₁⟩ := hlox.exists_forall_smul_mem_open o hU' hV' haU' hrV'
  obtain ⟨N₂, hN₂⟩ := hlox.inv.exists_forall_smul_mem_open o hV' hU'
    (by simpa only [hlox.posFix_inv o] using hrV') (by simpa only [hlox.negFix_inv o] using haU')
  refine ⟨max 1 (max N₁ N₂), le_max_left 1 _, fun n hn ↦ ⟨fun p hpV ↦ ?_, fun p hpU ↦ ?_⟩⟩
  · simpa only [Set.mem_preimage, MulAction.smul_inr] using hN₁ n
      (((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hn.le)
      (Metric.GromovCompactification.inr o p) hpV
  · rw [show γ ^ (-(n : ℤ)) = γ⁻¹ ^ n by rw [zpow_neg, zpow_natCast, inv_pow]]
    simpa only [Set.mem_preimage, MulAction.smul_inr] using hN₂ n
      (((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn.le)
      (Metric.GromovCompactification.inr o p) hpU

/-- For non-elementary word-hyperbolic `Γ` and `Group.IsFiniteSymmGenSet S`, `∂Γ` is infinite. -/
theorem infinite_gromovBoundary_of_isNonElementaryWordHyperbolic {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    Infinite (Metric.GromovBoundary
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) := by
  intro _ _; have hinf := (hΓ.isNonelementary_mulCayley hS).infinite_limitSet
  rw [SimpleGraph.limitSet_mulCayley_eq_univ S] at hinf; exact Set.infinite_univ_iff.mp hinf
private lemma negFix_eq_negFix {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [Metric.IsGromovHyperbolic X] {o : X} {g₁ g₂ : Γ}
    (h₁ : MulAction.IsLoxodromic X g₁) (h₂ : MulAction.IsLoxodromic X g₂) (heq : g₁ = g₂) :
    h₁.negFix o = h₂.negFix o := by subst heq; rfl

/-- For non-elementary word-hyperbolic `Γ`, `{(attractingPt hΓ hS hγ, repellingPt hΓ hS hγ)}` over
non-torsion `γ ∈ Γ` is dense in `∂Γ × ∂Γ`. -/
theorem dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    Dense {pq : Metric.GromovBoundary o × Metric.GromovBoundary o |
      ∃ (γ : Γ) (hγ : ¬ IsOfFinOrder γ),
        attractingPt hΓ hS hγ = pq.1 ∧ repellingPt hΓ hS hγ = pq.2} := by
  intro _ _ o
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  have hlim : MulAction.limitSet Γ o = Set.univ := SimpleGraph.limitSet_mulCayley_eq_univ S
  rw [dense_iff_inter_open]; rintro W hW ⟨⟨p, q⟩, hpq⟩
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := isOpen_prod_iff.mp hW p q hpq
  obtain ⟨γ, hlox, hpos, hneg⟩ := MulAction.IsAcylindrical.exists_isLoxodromic_mem_open
    (hΓ.isNonelementary_mulCayley hS) hU hV ⟨p, hpU, hlim ▸ Set.mem_univ p⟩
    ⟨q, hqV, hlim ▸ Set.mem_univ q⟩
  exact ⟨(attractingPt hΓ hS hlox.not_isOfFinOrder, repellingPt hΓ hS hlox.not_isOfFinOrder),
    hUV (Set.mem_prod.mpr ⟨hpos, hneg⟩), ⟨γ, hlox.not_isOfFinOrder, rfl, rfl⟩⟩

/-- For non-elementary hyperbolic `Γ`, `{attractingPt hΓ hS hγ | ¬ IsOfFinOrder γ}` is dense. -/
theorem dense_attractingPt_of_isNonElementaryWordHyperbolic {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    Dense {p : Metric.GromovBoundary o |
      ∃ (γ : Γ) (hγ : ¬ IsOfFinOrder γ), attractingPt hΓ hS hγ = p} := by
  intro _ _ o
  have _ : Infinite (Metric.GromovBoundary o) :=
    infinite_gromovBoundary_of_isNonElementaryWordHyperbolic hΓ hS
  obtain ⟨q₀⟩ := (inferInstance : Nonempty (Metric.GromovBoundary o))
  rw [dense_iff_inter_open]; rintro U hU ⟨p, hpU⟩
  obtain ⟨⟨p', _⟩, ⟨hp'U, -⟩, γ, hγ, ha, -⟩ := dense_iff_inter_open.mp
    (dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic hΓ hS)
    (U ×ˢ Set.univ) (hU.prod isOpen_univ) ⟨(p, q₀), hpU, Set.mem_univ q₀⟩
  exact ⟨p', hp'U, γ, hγ, ha⟩

/-- For non-elementary word-hyperbolic `Γ`, `{repellingPt hΓ hS hγ | ¬ IsOfFinOrder γ}` is dense. -/
theorem dense_repellingPt_of_isNonElementaryWordHyperbolic {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    Dense {p : Metric.GromovBoundary o |
      ∃ (γ : Γ) (hγ : ¬ IsOfFinOrder γ), repellingPt hΓ hS hγ = p} := by
  intro _ _ o
  have _ : Infinite (Metric.GromovBoundary o) :=
    infinite_gromovBoundary_of_isNonElementaryWordHyperbolic hΓ hS
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Metric.GromovBoundary o))
  rw [dense_iff_inter_open]; rintro V hV ⟨q, hqV⟩
  obtain ⟨⟨_, q'⟩, ⟨-, hq'V⟩, γ, hγ, -, hr⟩ := dense_iff_inter_open.mp
    (dense_attracting_repelling_prod_of_isNonElementaryWordHyperbolic hΓ hS)
    (Set.univ ×ˢ V) (isOpen_univ.prod hV) ⟨(p₀, q), Set.mem_univ p₀, hqV⟩
  exact ⟨q', hq'V, γ, hγ, hr⟩
private lemma boundaryPointwiseStabilizer_eq_limitSetPointwiseStabilizer_mulCayley
    {Γ : Type*} [Group Γ] {S : Set Γ} [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point] :
    MulAction.boundaryPointwiseStabilizer Γ
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) =
    MulAction.limitSetPointwiseStabilizer Γ
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) := by
  ext g; simp [MulAction.mem_boundaryPointwiseStabilizer_iff,
    MulAction.mem_limitSetPointwiseStabilizer_iff, SimpleGraph.limitSet_mulCayley_eq_univ S]

/-- For non-elementary word-hyperbolic `Γ`, the pointwise stabilizer of `∂Γ` is finite normal. -/
theorem finite_and_normal_boundaryPointwiseStabilizer {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    (MulAction.boundaryPointwiseStabilizer Γ o).Normal ∧
      Finite (MulAction.boundaryPointwiseStabilizer Γ o) := by
  intro _ _ o
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  refine ⟨MulAction.normal_boundaryPointwiseStabilizer o, ?_⟩
  dsimp only [o]; rw [boundaryPointwiseStabilizer_eq_limitSetPointwiseStabilizer_mulCayley]
  exact MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer
    (hΓ.isNonelementary_mulCayley hS)

/-- For non-elementary word-hyperbolic `Γ`, `K ◁ Γ` is finite iff `K` fixes `∂Γ` pointwise. -/
theorem finite_normal_iff_le_boundaryPointwiseStabilizer {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    (K : Subgroup Γ) [K.Normal] :
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    Finite K ↔ K ≤ MulAction.boundaryPointwiseStabilizer Γ o := by
  intro _ _ o
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  dsimp only [o]; rw [boundaryPointwiseStabilizer_eq_limitSetPointwiseStabilizer_mulCayley]
  exact MulAction.IsAcylindrical.finite_normal_iff_le_limitSetPointwiseStabilizer
    (hΓ.isNonelementary_mulCayley hS) K

end CayleyBoundary

/-! ### 2. Loxodromic Power Word-Length Growth Without Finite Normal Subgroups -/

section LoxodromicWordGrowth

private lemma infinite_of_isOpen_nonempty_gromovBoundary {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    {U : Set (Metric.GromovBoundary
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))}
    (hU : IsOpen U) (hneU : U.Nonempty) : U.Infinite := by
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  have hlim : MulAction.limitSet Γ o = Set.univ := SimpleGraph.limitSet_mulCayley_eq_univ S
  intro hfin; obtain ⟨p, hpU⟩ := hneU
  obtain ⟨q, ⟨⟨hqU, hqNot⟩, -⟩, hqp⟩ := MulAction.IsAcylindrical.noIsolatedPoints_limitSet
    (hΓ.isNonelementary_mulCayley hS) p (hlim ▸ Set.mem_univ p) (U ∩ (U \ {p})ᶜ)
    (hU.inter hfin.sdiff.isClosed.isOpen_compl) ⟨hpU, fun hmem ↦ hmem.2 rfl⟩
  exact hqNot ⟨hqU, hqp⟩
private lemma sep_smul_nhds_gromovBoundary {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] [Metric.IsGromovHyperbolic X] {o : X}
    {b : Γ} {p q : Metric.GromovBoundary o} (h : b • p ≠ q) :
    ∃ U₁ U₂ : Set (Metric.GromovBoundary o),
      IsOpen U₁ ∧ IsOpen U₂ ∧ p ∈ U₁ ∧ q ∈ U₂ ∧ ∀ x ∈ U₁, ∀ y ∈ U₂, b • x ≠ y := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hbpW₁, hqW₂, hdisj⟩ := t2_separation h
  exact ⟨(b • ·) ⁻¹' W₁, W₂, hW₁.preimage (continuous_const_smul b), hW₂, hbpW₁, hqW₂,
    fun x hx y hy hxy ↦ Set.disjoint_left.mp hdisj (hxy ▸ (hx : b • x ∈ W₁)) hy⟩
private lemma exists_not_smul_eq_of_isOpen {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    (hbot : MulAction.boundaryPointwiseStabilizer Γ
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) = ⊥)
    {b : Γ} (hb : b ≠ 1)
    {U : Set (Metric.GromovBoundary
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))}
    (hU : IsOpen U) (hneU : U.Nonempty) : ∃ p ∈ U, b • p ≠ p := by
  classical
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  have hne : MulAction.IsNonelementary Γ o := hΓ.isNonelementary_mulCayley hS
  have hlim : MulAction.limitSet Γ o = Set.univ := SimpleGraph.limitSet_mulCayley_eq_univ S
  by_contra! hfixU
  have hb_not_stab : b ∉ MulAction.boundaryPointwiseStabilizer Γ o := by
    rw [hbot, Subgroup.mem_bot]; exact hb
  rw [MulAction.mem_boundaryPointwiseStabilizer_iff] at hb_not_stab; push Not at hb_not_stab
  obtain ⟨q₀, hbq₀⟩ := hb_not_stab; obtain ⟨p₀, hp₀U⟩ := hneU
  obtain ⟨V₁, V₂, hV₁, hV₂, hqV₁, hqV₂, hsepV⟩ := sep_smul_nhds_gromovBoundary hbq₀
  obtain ⟨h, hh, hposU, hnegV⟩ := MulAction.IsAcylindrical.exists_isLoxodromic_mem_open hne
    hU (hV₁.inter hV₂) ⟨p₀, hp₀U, hlim ▸ Set.mem_univ p₀⟩ ⟨q₀, ⟨hqV₁, hqV₂⟩, hlim ▸ Set.mem_univ q₀⟩
  have _ : Infinite (Metric.GromovBoundary o) :=
    infinite_gromovBoundary_of_isNonElementaryWordHyperbolic hΓ hS
  have hinf_compl : (Set.univ \ {hh.negFix o} : Set (Metric.GromovBoundary o)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton _)
  obtain ⟨x₁, ⟨-, hx₁⟩, -⟩ := hinf_compl.exists_notMem_finset ∅
  obtain ⟨x₂, ⟨-, hx₂⟩, hx21⟩ := hinf_compl.exists_notMem_finset {x₁}
  obtain ⟨x₃, ⟨-, hx₃⟩, hx3⟩ := hinf_compl.exists_notMem_finset {x₁, x₂}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hx21 hx3
  let F₃ : Set (Metric.GromovBoundary o) := {x₁, x₂, x₃}
  have hnegW : hh.negFix o ∈ F₃ᶜ := by
    rintro (h1 | h2 | h3) <;> [exact hx₁ h1.symm; exact hx₂ h2.symm; exact hx₃ h3.symm]
  obtain ⟨U_ext, hU_ext, hU_pre⟩ := (Metric.isClosedEmbedding_inr o).isInducing.isOpen_iff.mp hU
  obtain ⟨W_ext, hW_ext, hW_pre⟩ := (Metric.isClosedEmbedding_inr o).isInducing.isOpen_iff.mp
    (Set.toFinite F₃).isClosed.isOpen_compl
  obtain ⟨N₀, hN₀⟩ := hh.exists_forall_smul_mem_open o hU_ext hW_ext
    ((Set.ext_iff.mp hU_pre _).mpr hposU) ((Set.ext_iff.mp hW_pre _).mpr hnegW)
  let H₃ : Subgroup Γ :=
    { carrier := {g : Γ | g • x₁ = x₁ ∧ g • x₂ = x₂ ∧ g • x₃ = x₃}
      one_mem' := ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩
      mul_mem' := fun ha hb' ↦ ⟨by rw [mul_smul, hb'.1, ha.1],
        by rw [mul_smul, hb'.2.1, ha.2.1], by rw [mul_smul, hb'.2.2, ha.2.2]⟩
      inv_mem' := fun ha ↦ ⟨inv_smul_eq_iff.mpr ha.1.symm, inv_smul_eq_iff.mpr ha.2.1.symm,
        inv_smul_eq_iff.mpr ha.2.2.symm⟩ }
  have _ : Finite H₃ := MulAction.IsAcylindrical.finite_of_forall_smul_eq_three
    (Ne.symm hx21) (Ne.symm hx3.1) (Ne.symm hx3.2) H₃ (fun _ hg ↦ hg)
  have hconj_mem : ∀ k : ℕ, (h ^ (N₀ + k))⁻¹ * b * h ^ (N₀ + k) ∈ H₃ := fun k ↦ by
    have hfix_pt : ∀ x ∈ F₃, ((h ^ (N₀ + k))⁻¹ * b * h ^ (N₀ + k)) • x = x := fun x hxF₃ ↦ by
      have hsmulU : (h ^ (N₀ + k)) • x ∈ U := (Set.ext_iff.mp hU_pre _).mp
        (by simpa only [Set.mem_preimage, MulAction.smul_inr] using
          (hN₀ (N₀ + k) (Nat.le_add_right N₀ k) _ fun hc ↦ ((Set.ext_iff.mp hW_pre x).mp hc) hxF₃))
      rw [mul_smul, mul_smul, hfixU _ hsmulU, inv_smul_smul]
    exact ⟨hfix_pt x₁ (.inl rfl), hfix_pt x₂ (.inr (.inl rfl)), hfix_pt x₃ (.inr (.inr rfl))⟩
  obtain ⟨k₁, k₂, hk12, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨(h ^ (N₀ + k))⁻¹ * b * h ^ (N₀ + k), hconj_mem k⟩ : H₃))
  have heq_val : (h ^ (N₀ + k₁))⁻¹ * b * h ^ (N₀ + k₁) =
      (h ^ (N₀ + k₂))⁻¹ * b * h ^ (N₀ + k₂) := congrArg Subtype.val heq
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hk12.symm heq.symm heq_val.symm (lt_of_le_of_ne (not_lt.mp hlt) hk12.symm)
  set d : ℕ := k₂ - k₁
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hsplit : h ^ (N₀ + k₂) = h ^ (N₀ + k₁) * h ^ d := by
    rw [← pow_add, show N₀ + k₁ + d = N₀ + k₂ by omega]
  have hb_eq : b = (h ^ d)⁻¹ * b * h ^ d := (by group :
    b = h ^ (N₀ + k₁) * ((h ^ (N₀ + k₁))⁻¹ * b * h ^ (N₀ + k₁)) * (h ^ (N₀ + k₁))⁻¹).trans
      (by rw [heq_val, hsplit]; group)
  have hconj_eq : b * h ^ (d : ℤ) * b⁻¹ = h ^ (d : ℤ) := by
    have hcomm : b * h ^ d = h ^ d * b :=
      (by group : b * h ^ d = h ^ d * ((h ^ d)⁻¹ * b * h ^ d)).trans (by rw [← hb_eq])
    rw [zpow_natCast, hcomm]; group
  let ha : MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
      (h ^ (d : ℤ)) := hh.zpow (ne_of_gt hd_pos)
  exact hsepV _ hnegV.1 _ hnegV.2 ((hh.negFix_zpow_of_pos o hd_pos) ▸
    (ha.negFix_conj o b).symm.trans (negFix_eq_negFix (ha.conj b) ha hconj_eq))
private lemma exists_disjoint_open_avoiding_finset {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    (hbot : MulAction.boundaryPointwiseStabilizer Γ
      (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) = ⊥)
    (F : Finset Γ) (hF1 : (1 : Γ) ∉ F) :
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    ∃ U V : Set (Metric.GromovBoundary o), IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ ∀ b ∈ F, ∀ s₁ ∈ U ∪ V, ∀ s₂ ∈ U ∪ V, b • s₂ ≠ s₁ := by
  classical
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  induction F using Finset.induction_on with
  | empty =>
    have _ : Infinite (Metric.GromovBoundary o) :=
      infinite_gromovBoundary_of_isNonElementaryWordHyperbolic hΓ hS
    obtain ⟨p₀, q₀, hpq₀⟩ := exists_pair_ne (Metric.GromovBoundary o)
    obtain ⟨U₀, V₀, hU₀, hV₀, hpU₀, hqV₀, hdisj⟩ := t2_separation hpq₀
    exact ⟨U₀, V₀, hU₀, hV₀, ⟨p₀, hpU₀⟩, ⟨q₀, hqV₀⟩, hdisj,
      fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩
  | @insert b F' _ ih =>
    have hb1 : b ≠ 1 := fun h ↦ hF1 (h ▸ Finset.mem_insert_self b F')
    obtain ⟨U, V, hU, hV, hneU, hneV, hdisjUV, ihF'⟩ :=
      ih (fun h ↦ hF1 (Finset.mem_insert_of_mem h))
    obtain ⟨p, hpU, hbp⟩ := exists_not_smul_eq_of_isOpen hΓ hS hbot hb1 hU hneU
    let bad : Set (Metric.GromovBoundary o) := {b • p, b⁻¹ • p}
    obtain ⟨q, ⟨hqV, hqNot⟩, hbq⟩ := exists_not_smul_eq_of_isOpen hΓ hS hbot hb1
      (hV.sdiff (Set.toFinite bad).isClosed)
      (((infinite_of_isOpen_nonempty_gromovBoundary hΓ hS hV hneV).sdiff
        (Set.toFinite bad)).nonempty)
    obtain ⟨A₁, A₂, hA₁, hA₂, hpA₁, hpA₂, hsepA⟩ := sep_smul_nhds_gromovBoundary hbp
    obtain ⟨B₁, B₂, hB₁, hB₂, hqB₁, hqB₂, hsepB⟩ := sep_smul_nhds_gromovBoundary hbq
    obtain ⟨C₁, C₂, hC₁, hC₂, hpC₁, hqC₂, hsepC⟩ :=
      sep_smul_nhds_gromovBoundary (fun hc ↦ hqNot (.inl hc.symm))
    obtain ⟨D₁, D₂, hD₁, hD₂, hqD₁, hpD₂, hsepD⟩ := sep_smul_nhds_gromovBoundary
      (fun hc ↦ hqNot (.inr (inv_smul_eq_iff.mpr hc.symm).symm))
    refine ⟨U ∩ (A₁ ∩ A₂ ∩ C₁ ∩ D₂), V ∩ (B₁ ∩ B₂ ∩ C₂ ∩ D₁),
      hU.inter (((hA₁.inter hA₂).inter hC₁).inter hD₂),
      hV.inter (((hB₁.inter hB₂).inter hC₂).inter hD₁),
      ⟨p, hpU, ⟨⟨⟨hpA₁, hpA₂⟩, hpC₁⟩, hpD₂⟩⟩, ⟨q, hqV, ⟨⟨⟨hqB₁, hqB₂⟩, hqC₂⟩, hqD₁⟩⟩,
      hdisjUV.mono Set.inter_subset_left Set.inter_subset_left, fun g hg s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · rcases hs₁ with ⟨-, ⟨⟨⟨_, hs₁A₂⟩, _⟩, hs₁D₂⟩⟩ | ⟨-, ⟨⟨⟨_, hs₁B₂⟩, hs₁C₂⟩, _⟩⟩ <;>
        rcases hs₂ with ⟨-, ⟨⟨⟨hs₂A₁, _⟩, hs₂C₁⟩, _⟩⟩ | ⟨-, ⟨⟨⟨hs₂B₁, _⟩, _⟩, hs₂D₁⟩⟩
      · exact hsepA s₂ hs₂A₁ s₁ hs₁A₂
      · exact hsepD s₂ hs₂D₁ s₁ hs₁D₂
      · exact hsepC s₂ hs₂C₁ s₁ hs₁C₂
      · exact hsepB s₂ hs₂B₁ s₁ hs₁B₂
    · exact ihF' g hg' s₁ (hs₁.imp (·.1) (·.1)) s₂ (hs₂.imp (·.1) (·.1))
private noncomputable def loxEndPt {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [Metric.IsGromovHyperbolic X] {o : X} {η : Γ} (hη : MulAction.IsLoxodromic X η) (ε : ℤ) :
    Metric.GromovBoundary o := if 0 ≤ ε then hη.posFix o else hη.negFix o
private lemma loxEndPt_mem_pair {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [Metric.IsGromovHyperbolic X] {o : X} {η : Γ} (hη : MulAction.IsLoxodromic X η) (ε : ℤ) :
    loxEndPt (o := o) hη ε ∈ ({hη.posFix o, hη.negFix o} : Set (Metric.GromovBoundary o)) := by
  change (if 0 ≤ ε then hη.posFix o else hη.negFix o) ∈ _
  split_ifs <;> [exact .inl rfl; exact .inr rfl]
private lemma tendsto_zpow_smul_loxEndPt {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [Metric.IsGromovHyperbolic X] (o : X) {η : Γ} (hη : MulAction.IsLoxodromic X η)
    {ε : ℤ} (hε : ε ∈ ({-1, 1} : Set ℤ)) :
    Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((η ^ (ε * (n : ℤ))) • o)) atTop
      (𝓝 (Metric.GromovCompactification.inr o (loxEndPt hη ε))) := by
  rcases hε with rfl | rfl
  · have hpow : ∀ n : ℕ, η ^ ((-1 : ℤ) * (n : ℤ)) = η⁻¹ ^ n := fun n ↦ by
      rw [neg_one_mul, zpow_neg, zpow_natCast, inv_pow]
    have hend : loxEndPt (o := o) hη (-1) = hη.negFix o := by
      change (if (0 : ℤ) ≤ -1 then hη.posFix o else hη.negFix o) = hη.negFix o; simp
    simp_rw [hpow, hend]; exact hη.tendsto_inv_pow_smul o
  · have hpow : ∀ n : ℕ, η ^ ((1 : ℤ) * (n : ℤ)) = η ^ n := fun n ↦ by rw [one_mul, zpow_natCast]
    have hend : loxEndPt (o := o) hη 1 = hη.posFix o := by
      change (if (0 : ℤ) ≤ 1 then hη.posFix o else hη.negFix o) = hη.posFix o; simp
    simp_rw [hpow, hend]; exact hη.tendsto_pow_smul o
private lemma dist_zpow_sign_smul_eq {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (o : X) (η : Γ) {ε : ℤ}
    (hε : ε ∈ ({-1, 1} : Set ℤ)) (n : ℕ) :
    dist o ((η ^ (ε * (n : ℤ))) • o) = dist o ((η ^ n) • o) := by
  rcases hε with rfl | rfl
  · rw [neg_one_mul, zpow_neg, zpow_natCast, ← dist_smul (η ^ n) o ((η ^ n)⁻¹ • o),
      smul_inv_smul, dist_comm]
  · rw [one_mul, zpow_natCast]
private lemma exists_two_mul_dist_sub_le_of_ne_smul_loxEndPt {Γ : Type*} [Group Γ]
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    {η : Γ} (hη : MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point η)
    (b : Γ) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ ∈ ({-1, 1} : Set ℤ)) (hε₂ : ε₂ ∈ ({-1, 1} : Set ℤ))
    (hne : loxEndPt (o := (.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))
        hη (-ε₁) ≠
      b • loxEndPt (o := (.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))
        hη ε₂) :
    ∃ (N₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ n : ℕ, N₀ ≤ n →
      2 * (Group.cayleyWordLength S (η ^ n) : ℝ) - D ≤
        (Group.cayleyWordLength S (η ^ (ε₁ * (n : ℤ)) * b * η ^ (ε₂ * (n : ℤ))) : ℝ) := by
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point; let o : X := .vertex (1 : Γ)
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  set p₁ : Metric.GromovBoundary o := loxEndPt hη (-ε₁)
  set p₂ : Metric.GromovBoundary o := b • loxEndPt hη ε₂
  have hfin : Metric.boundaryGromovProduct o p₁ p₂ ≠ ⊤ :=
    fun ht ↦ hne ((Metric.boundaryGromovProduct_eq_top_iff o p₁ p₂).mp ht)
  let r₀ : ℝ := (Metric.boundaryGromovProduct o p₁ p₂).toReal + 2 * δ + 1
  let C : ℝ := r₀ + 2 * δ + 1
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; linarith [ENNReal.toReal_nonneg (a := Metric.boundaryGromovProduct o p₁ p₂),
      hδ.nonneg]
  have hC_pos : 0 < C := by dsimp only [C]; linarith [hδ.nonneg]
  have hdisj : Disjoint (Metric.gromovNbhd o p₁ r₀) (Metric.gromovNbhd o p₂ r₀) := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    have htri := Metric.min_extGromovProduct_le hδ o
      (Metric.GromovCompactification.inr o p₁) z (Metric.GromovCompactification.inr o p₂)
    rw [Metric.extGromovProduct_inr_inr] at htri
    rw [Metric.mem_gromovNbhd_iff] at hz₁ hz₂; rw [Metric.extGromovProduct_comm] at hz₁
    have hle : Metric.boundaryGromovProduct o p₁ p₂ + ENNReal.ofReal (2 * δ) ≤
        ENNReal.ofReal r₀ := by
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (by linarith [hδ.nonneg])]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [r₀]; linarith)
    exact (lt_of_lt_of_le (lt_min hz₁ hz₂) (htri.trans hle)).false
  have hneg_ε₁ : -ε₁ ∈ ({-1, 1} : Set ℤ) := by rcases hε₁ with rfl | rfl <;> simp
  have ht₂ : Tendsto
      (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((b * η ^ (ε₂ * (n : ℤ))) • o)) atTop
      (𝓝 (Metric.GromovCompactification.inr o p₂)) := by
    simpa only [Function.comp_def, MulAction.gromovCompactificationHomeomorph_apply,
      MulAction.smul_inl, MulAction.smul_inr, ← mul_smul] using
      ((MulAction.gromovCompactificationHomeomorph o b).continuous.tendsto _).comp
        (tendsto_zpow_smul_loxEndPt o hη hε₂)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_zpow_smul_loxEndPt o hη hneg_ε₁).eventually (Metric.gromovNbhd_mem_nhds o p₁ C)).and
      (ht₂.eventually (Metric.gromovNbhd_mem_nhds o p₂ r₀)))
  refine ⟨N₀, dist o (b • o) + 2 * C, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨hm₁, hm₂⟩ := hN₀ n hn
  set x_n : X := (η ^ ((-ε₁) * (n : ℤ))) • o; set y_n : X := (b * η ^ (ε₂ * (n : ℤ))) • o
  have hgp_le : Metric.gromovProduct o x_n y_n ≤ C := by
    by_contra! hgt
    have h1 : ENNReal.ofReal C ≤ Metric.extGromovProduct o
        (Metric.GromovCompactification.inl o x_n) (Metric.GromovCompactification.inl o y_n) := by
      rw [Metric.extGromovProduct_inl_inl]; exact ENNReal.ofReal_le_ofReal hgt.le
    rw [Metric.extGromovProduct_comm] at hm₁
    have hstrict : ENNReal.ofReal r₀ + ENNReal.ofReal (2 * δ) < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_add hr₀_pos.le (by linarith [hδ.nonneg])]
      exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp only [C]; linarith)
    have hbad := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      (lt_of_lt_of_le (lt_min (hstrict.trans hm₁) (lt_of_lt_of_le hstrict h1))
        (Metric.min_extGromovProduct_le hδ o (Metric.GromovCompactification.inr o p₁)
          (Metric.GromovCompactification.inl o x_n) (Metric.GromovCompactification.inl o y_n)))
    rw [Metric.extGromovProduct_comm, ← Metric.mem_gromovNbhd_iff] at hbad
    exact Set.disjoint_left.mp hdisj hbad hm₂
  have hdx : dist o x_n = dist o ((η ^ n) • o) := dist_zpow_sign_smul_eq o η hneg_ε₁ n
  have hdy : dist o ((η ^ n) • o) - dist o (b • o) ≤ dist o y_n := by
    have htri := dist_triangle (b • o) o y_n
    rw [dist_comm (b • o) o, (by dsimp only [y_n]; rw [mul_smul, dist_smul,
      dist_zpow_sign_smul_eq o η hε₂ n] : dist (b • o) y_n = dist o ((η ^ n) • o))] at htri
    linarith
  have hdxy : dist x_n y_n =
      (Group.cayleyWordLength S (η ^ (ε₁ * (n : ℤ)) * b * η ^ (ε₂ * (n : ℤ))) : ℝ) := by
    have hiso := dist_smul (η ^ (ε₁ * (n : ℤ))) x_n y_n
    rw [(by dsimp only [x_n]; rw [← mul_smul, ← zpow_add,
      show ε₁ * (n : ℤ) + (-ε₁) * (n : ℤ) = 0 by ring, zpow_zero, one_smul] :
      (η ^ (ε₁ * (n : ℤ))) • x_n = o),
      (by dsimp only [y_n]; rw [← mul_smul, mul_assoc] :
      (η ^ (ε₁ * (n : ℤ))) • y_n = (η ^ (ε₁ * (n : ℤ)) * b * η ^ (ε₂ * (n : ℤ))) • o),
      dist_vertex_one_smul_eq_cayleyWordLength' hS] at hiso
    exact hiso.symm
  linarith [Metric.gromovProduct_eq o x_n y_n,
    dist_vertex_one_smul_eq_cayleyWordLength' hS (η ^ n)]
private lemma exists_loxodromic_uniform_word_growth {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥)
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    {F : Set Γ} (hF_fin : F.Finite) (hF1 : (1 : Γ) ∉ F) :
    ∃ η : Γ, MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point η ∧
      ∃ N₀ D : ℕ,
        (∀ n : ℕ, N₀ ≤ n → 2 * (Group.cayleyWordLength S (η ^ n) : ℝ) - (D : ℝ) ≤
          (Group.cayleyWordLength S ((η ^ n) ^ 2) : ℝ)) ∧
        (∀ b ∈ F, ∀ ε₁ ∈ ({-1, 1} : Set ℤ), ∀ ε₂ ∈ ({-1, 1} : Set ℤ), ∀ n : ℕ, N₀ ≤ n →
          2 * (Group.cayleyWordLength S (η ^ n) : ℝ) - (D : ℝ) ≤
            (Group.cayleyWordLength S (η ^ (ε₁ * (n : ℤ)) * b * η ^ (ε₂ * (n : ℤ))) : ℝ)) ∧
        0 < MulAction.stableTranslationLength
          (MetricGraph.Point.vertex (1 : Γ) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
          η := by
  classical
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  have hne : MulAction.IsNonelementary Γ o := hΓ.isNonelementary_mulCayley hS
  have hlim : MulAction.limitSet Γ o = Set.univ := SimpleGraph.limitSet_mulCayley_eq_univ S
  obtain ⟨hn_stab, hfin_stab⟩ := finite_and_normal_boundaryPointwiseStabilizer hΓ hS
  obtain ⟨U, V, hU, hV, ⟨p₀, hp₀U⟩, ⟨q₀, hq₀V⟩, _, hsep⟩ := exists_disjoint_open_avoiding_finset
    hΓ hS (hNoFinNorm _ hn_stab hfin_stab) hF_fin.toFinset (by simpa using hF1)
  obtain ⟨η, hη, hposU, hnegV⟩ := MulAction.IsAcylindrical.exists_isLoxodromic_mem_open hne
    hU hV ⟨p₀, hp₀U, hlim ▸ Set.mem_univ p₀⟩ ⟨q₀, hq₀V, hlim ▸ Set.mem_univ q₀⟩
  have hsq_ne : loxEndPt (o := o) hη (-(1 : ℤ)) ≠ (1 : Γ) • loxEndPt (o := o) hη 1 := by
    rw [one_smul]; change (if (0 : ℤ) ≤ -1 then hη.posFix o else hη.negFix o) ≠
      (if (0 : ℤ) ≤ 1 then hη.posFix o else hη.negFix o)
    simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, show (0 : ℤ) ≤ 1 by omega, ↓reduceIte]
    exact (hη.posFix_ne_negFix o).symm
  obtain ⟨N_sq, D_sq, _, hbound_sq⟩ := exists_two_mul_dist_sub_le_of_ne_smul_loxEndPt hS hη
    1 (.inr rfl) (.inr rfl) hsq_ne
  let signs : Finset ℤ := {-1, 1}
  let idx : Finset (Γ × ℤ × ℤ) := hF_fin.toFinset ×ˢ (signs ×ˢ signs)
  have hmem_UV : ∀ z ∈ ({hη.posFix o, hη.negFix o} : Set (Metric.GromovBoundary o)),
      z ∈ U ∪ V := by rintro z (rfl | rfl) <;> [exact .inl hposU; exact .inr hnegV]
  have hitem : ∀ t : idx, ∃ (N_t : ℕ) (D_t : ℝ), ∀ n : ℕ, N_t ≤ n →
      2 * (Group.cayleyWordLength S (η ^ n) : ℝ) - D_t ≤
        (Group.cayleyWordLength S
          (η ^ (t.1.2.1 * (n : ℤ)) * t.1.1 * η ^ (t.1.2.2 * (n : ℤ))) : ℝ) := fun t ↦ by
    obtain ⟨hbF, hpair⟩ := Finset.mem_product.mp t.2
    obtain ⟨hε₁', hε₂'⟩ := Finset.mem_product.mp hpair
    obtain ⟨Nt, Dt, -, hbt⟩ := exists_two_mul_dist_sub_le_of_ne_smul_loxEndPt hS hη t.1.1
      (by simpa [signs] using hε₁') (by simpa [signs] using hε₂')
      (hsep t.1.1 hbF _ (hmem_UV _ (loxEndPt_mem_pair hη (-t.1.2.1)))
        _ (hmem_UV _ (loxEndPt_mem_pair hη t.1.2.2))).symm
    exact ⟨Nt, Dt, hbt⟩
  choose Nfun Dfun hbound_fun using hitem
  let N_all : ℕ := max N_sq (idx.attach.sup Nfun)
  let D_all : ℕ := max ⌈D_sq⌉₊ (idx.attach.sup fun t ↦ ⌈Dfun t⌉₊)
  refine ⟨η, hη, N_all, D_all, fun n hn ↦ ?_, fun b hb ε₁ hε₁ ε₂ hε₂ n hn ↦ ?_,
    hη.stableTranslationLength_pos o⟩
  · have h1 := hbound_sq n ((le_max_left N_sq _).trans hn)
    rw [one_mul, zpow_natCast, mul_one, ← sq] at h1
    linarith [(Nat.le_ceil D_sq).trans (by exact_mod_cast le_max_left ⌈D_sq⌉₊ _ :
      (⌈D_sq⌉₊ : ℝ) ≤ (D_all : ℝ))]
  · let t : idx := ⟨(b, ε₁, ε₂), Finset.mem_product.mpr ⟨hF_fin.mem_toFinset.mpr hb,
      Finset.mem_product.mpr ⟨by simpa [signs] using hε₁, by simpa [signs] using hε₂⟩⟩⟩
    have hn_t : Nfun t ≤ n :=
      (Finset.le_sup (f := Nfun) (Finset.mem_attach idx t)).trans ((le_max_right N_sq _).trans hn)
    have hD_t : Dfun t ≤ (D_all : ℝ) := (Nat.le_ceil (Dfun t)).trans (Nat.cast_le.mpr
      ((Finset.le_sup (f := fun u : idx ↦ ⌈Dfun u⌉₊) (Finset.mem_attach idx t)).trans
        (le_max_right _ _)))
    linarith [hbound_fun t n hn_t]

/-- In non-elementary word-hyperbolic `Γ` without nontrivial finite normal subgroups, for finite
generating `S`, finite `B ⊆ Γ \ {1}`, and `N : ℕ`, some non-torsion `ξ ∈ Γ` satisfies
`|ξ^{m i} b ξ^{m j}|_S > N` for all `m ≥ 1`, `i, j ∈ {-1, 1}`, and `b ∈ B`. -/
theorem exists_not_isOfFinOrder_wordLength_gt {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥)
    {S : Set Γ} (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {B : Set Γ} (hB_fin : B.Finite) (hB1 : (1 : Γ) ∉ B) (N : ℕ) :
    ∃ ξ : Γ, ¬ IsOfFinOrder ξ ∧
      ∀ m : ℕ, 1 ≤ m → ∀ i ∈ ({-1, 1} : Set ℤ), ∀ j ∈ ({-1, 1} : Set ℤ), ∀ b ∈ B,
        N < Group.wordLength S (ξ ^ ((m : ℤ) * i) * b * ξ ^ ((m : ℤ) * j)) := by
  let S₁ : Set Γ := Group.symmUnit S
  have hS₁ : Group.IsFiniteSymmGenSet S₁ := Group.isFiniteSymmGenSet_symmUnit hS_fin hS_gen
  let _ : Fact (SimpleGraph.mulCayley S₁).Connected := ⟨hS₁.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S₁).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS₁).mp hΓ.isWordHyperbolicGroup
  let o : (SimpleGraph.mulCayley S₁).toUnitMetricGraph.Point := .vertex (1 : Γ)
  obtain ⟨η, hη, N₀, D, _, hbound_B, hτ_pos⟩ :=
    exists_loxodromic_uniform_word_growth hΓ hNoFinNorm hS₁ hB_fin hB1
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (((N : ℝ) + (D : ℝ) + 1) /
    MulAction.stableTranslationLength o η)
  set M₀ : ℕ := max 1 (max N₀ M₁); set ξ : Γ := η ^ M₀
  have hξ_lox : MulAction.IsLoxodromic (SimpleGraph.mulCayley S₁).toUnitMetricGraph.Point ξ := by
    change MulAction.IsLoxodromic _ (η ^ M₀); rw [← zpow_natCast]
    exact hη.zpow (Int.natCast_ne_zero.mpr (by omega))
  refine ⟨ξ, hξ_lox.not_isOfFinOrder, fun m hm i hi j hj b hb ↦ ?_⟩
  set n : ℕ := M₀ * m
  have hM₀_le_n : M₀ ≤ n := Nat.le_mul_of_pos_right M₀ (by omega)
  have hzpow_eq : ∀ s : ℤ, ξ ^ ((m : ℤ) * s) = η ^ (s * (n : ℤ)) := fun s ↦ by
    dsimp only [ξ, n]; rw [← zpow_natCast η M₀, ← zpow_mul, Nat.cast_mul]; congr 1; ring
  rw [hzpow_eq i, hzpow_eq j, Group.wordLength_def, ← Group.cayleyWordLength_eq_setWordLength]
  have hlin : (n : ℝ) * MulAction.stableTranslationLength o η ≤
      (Group.cayleyWordLength S₁ (η ^ n) : ℝ) :=
    (dist_vertex_one_smul_eq_cayleyWordLength' hS₁ _) ▸
      MulAction.mul_stableTranslationLength_le_dist_pow o η n
  have hlow : (N : ℝ) + (D : ℝ) + 1 ≤ (n : ℝ) * MulAction.stableTranslationLength o η :=
    (div_le_iff₀ hτ_pos).mp (hM₁.trans (Nat.cast_le.mpr
      (((le_max_right N₀ M₁).trans (le_max_right 1 _)).trans hM₀_le_n)))
  have hb_ineq := hbound_B b hb i hi j hj n
    (((le_max_left N₀ M₁).trans (le_max_right 1 _)).trans hM₀_le_n)
  exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) D] :
    (N : ℝ) < (Group.cayleyWordLength S₁ (η ^ (i * (n : ℤ)) * b * η ^ (j * (n : ℤ))) : ℝ))
private lemma finite_subgroup_eq_bot_freeGroup_fin_two
    (H : Subgroup (FreeGroup (Fin 2))) (_ : H.Normal) (hfin : Finite H) : H = ⊥ := by
  have hmem : H ∈ TauCeti.finiteSubgroupFamily (FreeGroup (Fin 2)) := hfin
  rwa [TauCeti.finiteSubgroupFamily_eq_trivialSubgroupFamily_of_isMulTorsionFree,
    TauCeti.mem_trivialSubgroupFamily_iff] at hmem

/-- Counterexample on `FreeGroup (Fin 2)` showing that choosing `p_a ∈ ∂Γ` with `a • p_a ≠ p_a`
and hyperbolic `η ≠ 1` with `(⋃ a' ∈ insert 1 A, a' • (p '' A)) ∩ Fix(η) = ∅` allows `η` commuting
with `b ∈ B`, leaving `|(η^l)^m b (η^l)^{-m}|_{S₀} = |b|_{S₀} = N` for all `l, m ≥ 1`. -/
theorem counterexample_lemma1_eta_selection_freeGroup_two :
    let Γ := FreeGroup (Fin 2)
    let hΓ := Group.isNonElementaryWordHyperbolic_freeGroup_fin_two
    let S₀ : Set Γ := Set.range (FreeGroup.of : Fin 2 → Γ)
    let S : Set Γ := Group.symmUnit S₀
    let hS : Group.IsFiniteSymmGenSet S := Group.isFiniteSymmGenSet_symmUnit (Set.finite_range _)
      (by simpa only [S₀, FreeGroup.basisGenerators_val] using
        (FreeGroup.basisGenerators (Fin 2)).closure_eq_top)
    let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
    let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
      (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
    let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
    ∃ (B : Set Γ) (N : ℕ) (p : Γ → Metric.GromovBoundary o) (η : Γ),
      B.Finite ∧ B.Nonempty ∧ (1 : Γ) ∉ B ∧ 1 ≤ N ∧
      (let A : Set Γ := B ∪ B⁻¹ ∪ {x : Γ | 0 < Group.wordLength S₀ x ∧ Group.wordLength S₀ x ≤ N}
       A.Finite ∧ (1 : Γ) ∉ A ∧
       MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point η ∧
       ¬ IsOfFinOrder η ∧ η ≠ 1 ∧ (∀ a ∈ A, a • p a ≠ p a) ∧
       Disjoint (⋃ a' ∈ insert (1 : Γ) A, a' • (p '' A)) (MulAction.boundaryFixSet o η) ∧
       ∃ b ∈ B, ∀ l : ℕ, 1 ≤ l → ∀ m : ℕ, 1 ≤ m →
         Group.wordLength S₀ (((η ^ l) ^ (m : ℤ)) * b * ((η ^ l) ^ (-(m : ℤ)))) ≤ N) := by
  classical
  intro Γ hΓ S₀ S hS _ _ o
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  obtain ⟨b, hb_lox⟩ := MulAction.IsAcylindrical.exists_isLoxodromic_of_nonempty_limitSet
    (hΓ.isNonelementary_mulCayley hS).nonempty_limitSet
  have hb_inf : ¬ IsOfFinOrder b := hb_lox.not_isOfFinOrder
  have hb1 : b ≠ 1 := fun h ↦ hb_inf (h ▸ IsOfFinOrder.one)
  have hwl : ∀ x : Γ, Group.wordLength S₀ x = Group.cayleyWordLength S x := fun x ↦ by
    dsimp only [S]; rw [Group.wordLength_def, Group.cayleyWordLength_eq_setWordLength]
  let N : ℕ := Group.wordLength S₀ b; let B : Set Γ := {b}
  have hN : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦
    hb1 ((hS.cayleyWordLength_eq_zero_iff b).mp ((hwl b).symm.trans h0))
  let A : Set Γ := B ∪ B⁻¹ ∪ {x : Γ | 0 < Group.wordLength S₀ x ∧ Group.wordLength S₀ x ≤ N}
  have hA_fin : A.Finite := ((Set.finite_singleton b).union (Set.finite_singleton b).inv).union
    ((Group.finite_cayleyBall hS.finite N).subset fun x hx ↦
      hS.cayleyWordLength_le_iff.mp ((hwl x) ▸ hx.2))
  have h1A : (1 : Γ) ∉ A := by
    rintro ((h | h) | ⟨h0, -⟩)
    · exact hb1 (Set.mem_singleton_iff.mp h).symm
    · exact hb1 (Set.mem_singleton_iff.mp (inv_one (G := Γ) ▸ Set.mem_inv.mp h)).symm
    · rw [Group.wordLength_one] at h0; omega
  have hFix_fin : (MulAction.boundaryFixSet o b).Finite :=
    (hb_lox.boundaryFixSet_eq_pair o) ▸ (Set.finite_singleton _).insert _
  let Bad : Set (Metric.GromovBoundary o) :=
    ⋃ a' ∈ insert (1 : Γ) A, a'⁻¹ • MulAction.boundaryFixSet o b
  have hBad_fin : Bad.Finite := (hA_fin.insert 1).biUnion fun _ _ ↦ hFix_fin.image _
  have _ : Infinite (Metric.GromovBoundary o) :=
    infinite_gromovBoundary_of_isNonElementaryWordHyperbolic hΓ hS
  have hNe : (Set.univ \ Bad).Nonempty := (Set.infinite_univ.sdiff hBad_fin).nonempty
  obtain ⟨hn_stab, hfin_stab⟩ := finite_and_normal_boundaryPointwiseStabilizer hΓ hS
  have hp_ex : ∀ a : Γ, ∃ q ∈ Set.univ \ Bad, a ≠ 1 → a • q ≠ q := fun a ↦ by
    by_cases ha1 : a = 1
    · exact ⟨hNe.some, hNe.some_mem, fun h ↦ absurd ha1 h⟩
    · obtain ⟨q, hq, hmove⟩ := exists_not_smul_eq_of_isOpen hΓ hS
        (finite_subgroup_eq_bot_freeGroup_fin_two _ hn_stab hfin_stab) ha1
        (isOpen_univ.sdiff hBad_fin.isClosed) hNe
      exact ⟨q, hq, fun _ ↦ hmove⟩
  choose p hp_mem hp_move using hp_ex
  refine ⟨B, N, p, b, Set.finite_singleton b, ⟨b, rfl⟩,
    fun h ↦ hb1 (Set.mem_singleton_iff.mp h).symm, hN, hA_fin, h1A, hb_lox, hb_inf, hb1,
    fun a ha ↦ hp_move a (fun h1 ↦ h1A (h1 ▸ ha)),
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_, b, rfl, fun l _ m _ ↦ ?_⟩
  · obtain ⟨a', ha', _, ⟨a, _, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hz1
    exact (hp_mem a).2 (Set.mem_iUnion₂.mpr ⟨a', ha', a' • p a, hz2, inv_smul_smul a' (p a)⟩)
  · rw [(((Commute.refl b).pow_left l).zpow_left (m : ℤ)).eq, mul_assoc, ← zpow_add,
      add_neg_cancel, zpow_zero, mul_one]

end LoxodromicWordGrowth

/-! ### 3. Single-Element Tile Extension Without Finite Normal Subgroups -/

section SingleElementTileExtension

private noncomputable def minWordElem {Γ : Type*} [Group Γ] (S R : Set Γ) (hR : R.Nonempty) : Γ :=
  by classical exact Classical.choose (Nat.find_spec (⟨Group.cayleyWordLength S hR.some, hR.some,
       hR.some_mem, rfl⟩ : ∃ m : ℕ, ∃ x ∈ R, Group.cayleyWordLength S x = m))
private lemma minWordElem_mem {Γ : Type*} [Group Γ] (S : Set Γ) {R : Set Γ} (hR : R.Nonempty) :
    minWordElem S R hR ∈ R := by
  classical exact (Classical.choose_spec (Nat.find_spec (⟨Group.cayleyWordLength S hR.some, hR.some,
    hR.some_mem, rfl⟩ : ∃ m : ℕ, ∃ x ∈ R, Group.cayleyWordLength S x = m))).1
private lemma cayleyWordLength_minWordElem_le {Γ : Type*} [Group Γ] (S : Set Γ) {R : Set Γ}
    (hR : R.Nonempty) {y : Γ} (hy : y ∈ R) :
    Group.cayleyWordLength S (minWordElem S R hR) ≤ Group.cayleyWordLength S y := by
  classical
  let hex : ∃ m : ℕ, ∃ x ∈ R, Group.cayleyWordLength S x = m :=
    ⟨Group.cayleyWordLength S hR.some, hR.some, hR.some_mem, rfl⟩
  dsimp only [minWordElem]; rw [(Classical.choose_spec (Nat.find_spec hex)).2]
  exact Nat.find_min' hex ⟨y, hy, rfl⟩
private noncomputable def greedyRem {Γ : Type*} [Group Γ] (S A F : Set Γ) (ξ : Γ) : ℕ → Set Γ
  | 0 => Set.univ \ A
  | n + 1 => by
    classical exact if h : (greedyRem S A F ξ n).Nonempty then
      greedyRem S A F ξ n \ (((minWordElem S (greedyRem S A F ξ n) h) * ξ⁻¹) • F) else ∅
private lemma greedyRem_succ_subset {Γ : Type*} [Group Γ] (S A F : Set Γ) (ξ : Γ) (n : ℕ) :
    greedyRem S A F ξ (n + 1) ⊆ greedyRem S A F ξ n := by
  classical change (if h : (greedyRem S A F ξ n).Nonempty then
    greedyRem S A F ξ n \ (((minWordElem S (greedyRem S A F ξ n) h) * ξ⁻¹) • F) else ∅) ⊆ _
  split_ifs <;> [exact Set.sdiff_subset; exact Set.empty_subset _]
private lemma antitone_greedyRem {Γ : Type*} [Group Γ] (S A F : Set Γ) (ξ : Γ) :
    Antitone (greedyRem S A F ξ) := antitone_nat_of_succ_le (greedyRem_succ_subset S A F ξ)
private lemma notMem_greedyRem_succ_of_mem_smul {Γ : Type*} [Group Γ] (S A F : Set Γ) (ξ : Γ)
    {n : ℕ} (hn : (greedyRem S A F ξ n).Nonempty) {y : Γ}
    (hy : y ∈ ((minWordElem S (greedyRem S A F ξ n) hn) * ξ⁻¹) • F) :
    y ∉ greedyRem S A F ξ (n + 1) := by
  classical change y ∉ (if h : (greedyRem S A F ξ n).Nonempty then
    greedyRem S A F ξ n \ (((minWordElem S (greedyRem S A F ξ n) h) * ξ⁻¹) • F) else ∅)
  split_ifs; exact fun hmem ↦ hmem.2 hy

private lemma exists_isTile_union_singleton_of_one_and_ne_one_mem {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥)
    {K : Set Γ} (hK_fin : K.Finite) (h1K : (1 : Γ) ∈ K) {v : Γ} (hvK : v ∈ K) (hv1 : v ≠ 1) :
    ∃ ξ : Γ, IsTile (K ∪ {ξ}) := by
  classical
  have hΓ' := hΓ; obtain ⟨S, hS, _⟩ := hΓ'
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith
    (X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
  let maxK : ℕ := hK_fin.toFinset.sup (Group.cayleyWordLength S)
  have hlen_K_le : ∀ w ∈ K, Group.cayleyWordLength S w ≤ maxK := fun w hw ↦
    Finset.le_sup (f := Group.cayleyWordLength S) (hK_fin.mem_toFinset.mpr hw)
  let r : ℕ := 4 * max maxK (⌈δ⌉₊ + 1) + 1
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hmaxK_lt_r : 4 * maxK < r := by
    have hle : maxK ≤ max maxK (⌈δ⌉₊ + 1) := le_max_left _ _; dsimp only [r]; omega
  let o₀ : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  let F₄ : Set Γ := {b : Γ | 1 ≤ Group.cayleyWordLength S b ∧ Group.cayleyWordLength S b ≤ 4 * r}
  obtain ⟨η, hη, N₀, D, hbound_sq, hbound_F, hτ_pos⟩ := exists_loxodromic_uniform_word_growth
    hΓ hNoFinNorm hS (F := F₄) ((Group.finite_cayleyBall hS.finite (4 * r)).subset fun _ hb ↦
      hS.cayleyWordLength_le_iff.mp hb.2)
    (fun h ↦ by have h0 := h.1; rw [Group.cayleyWordLength_one] at h0; omega)
  let target : ℝ := max (100 * ((r : ℝ) + δ + 1)) (10 * (D : ℝ) + 10) + 1
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (target / MulAction.stableTranslationLength o₀ η)
  set n₀ : ℕ := max 1 (max N₀ M₁); set ξ : Γ := η ^ n₀
  have hn_N₀ : N₀ ≤ n₀ := (le_max_left N₀ M₁).trans (le_max_right 1 _)
  have hξ_len : target ≤ (Group.cayleyWordLength S ξ : ℝ) :=
    ((div_le_iff₀ hτ_pos).mp (hM₁.trans (Nat.cast_le.mpr
      ((le_max_right N₀ M₁).trans (le_max_right 1 _))))).trans
      (by dsimp only [ξ]; rw [← dist_vertex_one_smul_eq_cayleyWordLength' hS]
          exact MulAction.mul_stableTranslationLength_le_dist_pow o₀ η n₀)
  have hξ_big : 100 * ((r : ℝ) + δ + 1) < (Group.cayleyWordLength S ξ : ℝ) :=
    lt_of_lt_of_le (by linarith [le_max_left (100 * ((r : ℝ) + δ + 1)) (10 * (D : ℝ) + 10)]) hξ_len
  have hbig2 : 10 * (D : ℝ) + 10 < (Group.cayleyWordLength S ξ : ℝ) :=
    lt_of_lt_of_le (by linarith [le_max_right (100 * ((r : ℝ) + δ + 1)) (10 * (D : ℝ) + 10)]) hξ_len
  have hξ_sq : (19 / 10 : ℝ) * (Group.cayleyWordLength S ξ : ℝ) <
      (Group.cayleyWordLength S (ξ ^ 2) : ℝ) := by linarith [hbound_sq n₀ hn_N₀]
  have hξ_sep : ∀ b : Γ, 1 ≤ Group.cayleyWordLength S b → Group.cayleyWordLength S b ≤ 4 * r →
      ∀ i ∈ ({-1, 1} : Set ℤ), ∀ j ∈ ({-1, 1} : Set ℤ),
        (19 / 10 : ℝ) * (Group.cayleyWordLength S ξ : ℝ) <
          (Group.cayleyWordLength S (ξ ^ i * b * ξ ^ j) : ℝ) := fun b hb1 hb4 i hi j hj ↦ by
    have hzpow : ∀ s : ℤ, ξ ^ s = η ^ (s * (n₀ : ℤ)) := fun s ↦ by
      dsimp only [ξ]; rw [← zpow_natCast η n₀, ← zpow_mul, mul_comm]
    rw [hzpow i, hzpow j]; linarith [hbound_F b ⟨hb1, hb4⟩ i hi j hj n₀ hn_N₀]
  have hξ_zpow_len : ∀ s ∈ ({-1, 1} : Set ℤ),
      Group.cayleyWordLength S (ξ ^ s) = Group.cayleyWordLength S ξ := by
    rintro s (rfl | rfl) <;> [rw [zpow_neg_one, hS.cayleyWordLength_inv]; rw [zpow_one]]
  let C_set : Set Γ := {x | Group.cayleyWordLength S (x * ξ⁻¹) < Group.cayleyWordLength S x + r}
  let S_set : Set Γ := {x | ∃ i ∈ ({-1, 1} : Set ℤ),
    Group.cayleyWordLength S (x * ξ ^ i) < Group.cayleyWordLength S x + r}
  have hC_sub_S : C_set ⊆ S_set := fun x
      (hx : Group.cayleyWordLength S (x * ξ⁻¹) < Group.cayleyWordLength S x + r) ↦
    ⟨-1, .inl rfl, by rwa [zpow_neg_one]⟩
  have hno_both : ∀ x : Γ, ¬ (Group.cayleyWordLength S (x * ξ) < Group.cayleyWordLength S x + r ∧
      Group.cayleyWordLength S (x * ξ⁻¹) < Group.cayleyWordLength S x + r) := by
    rintro x ⟨hpos, hneg⟩
    have h4 := hδ.dist_add_dist_le
      (MetricGraph.Point.vertex (1 : Γ)) (.vertex x) (.vertex (x * ξ)) (.vertex (x * ξ⁻¹))
    simp only [dist_vertex_vertex_eq_cayleyWordLength hS, inv_one, one_mul] at h4
    rw [show (x * ξ)⁻¹ * (x * ξ⁻¹) = (ξ ^ 2)⁻¹ by rw [sq]; group, hS.cayleyWordLength_inv,
      show x⁻¹ * (x * ξ⁻¹) = ξ⁻¹ by group, hS.cayleyWordLength_inv,
      show x⁻¹ * (x * ξ) = ξ by group] at h4
    have hp' : (Group.cayleyWordLength S (x * ξ) : ℝ) < (Group.cayleyWordLength S x : ℝ) + r := by
      exact_mod_cast hpos
    have hn' : (Group.cayleyWordLength S (x * ξ⁻¹) : ℝ) <
        (Group.cayleyWordLength S x : ℝ) + r := by exact_mod_cast hneg
    have hmax : max ((Group.cayleyWordLength S (x * ξ) : ℝ) + (Group.cayleyWordLength S ξ : ℝ))
        ((Group.cayleyWordLength S (x * ξ⁻¹) : ℝ) + (Group.cayleyWordLength S ξ : ℝ)) ≤
        (Group.cayleyWordLength S x : ℝ) + r + (Group.cayleyWordLength S ξ : ℝ) :=
      max_le (by linarith) (by linarith)
    linarith [hδ.nonneg, Nat.cast_nonneg (α := ℝ) r]
  have hS_sep : ∀ {y z : Γ}, y ∈ S_set → z ∈ S_set →
      Group.cayleyWordLength S (y⁻¹ * z) ≤ 4 * r → y = z := by
    intro y z ⟨i, hi, hy⟩ ⟨j, hj, hz⟩ hdist; by_contra hne
    have hb_pos : 1 ≤ Group.cayleyWordLength S (y⁻¹ * z) := Nat.pos_of_ne_zero fun hz0 ↦
      hne (inv_mul_eq_one.mp ((hS.cayleyWordLength_eq_zero_iff _).mp hz0))
    have hneg_i : -i ∈ ({-1, 1} : Set ℤ) := by rcases hi with rfl | rfl <;> simp
    have hsep := hξ_sep (y⁻¹ * z) hb_pos hdist (-i) hneg_i j hj
    have h4 := hδ.dist_add_dist_le
      (MetricGraph.Point.vertex (1 : Γ)) (.vertex y) (.vertex (y * ξ ^ i)) (.vertex (z * ξ ^ j))
    simp only [dist_vertex_vertex_eq_cayleyWordLength hS, inv_one, one_mul] at h4
    rw [show (y * ξ ^ i)⁻¹ * (z * ξ ^ j) = ξ ^ (-i) * (y⁻¹ * z) * ξ ^ j by
      rw [mul_inv_rev, ← zpow_neg]; group, show y⁻¹ * (y * ξ ^ i) = ξ ^ i by group,
      hξ_zpow_len i hi] at h4
    have hy' : (Group.cayleyWordLength S (y * ξ ^ i) : ℝ) <
        (Group.cayleyWordLength S y : ℝ) + r := by exact_mod_cast hy
    have hdy_zj : Group.cayleyWordLength S (y⁻¹ * (z * ξ ^ j)) ≤
        4 * r + Group.cayleyWordLength S ξ := by
      rw [show y⁻¹ * (z * ξ ^ j) = (y⁻¹ * z) * ξ ^ j by group, ← hξ_zpow_len j hj]
      exact (hS.cayleyWordLength_mul_le _ _).trans (Nat.add_le_add_right hdist _)
    have hdz_y : Group.cayleyWordLength S z ≤ Group.cayleyWordLength S y + 4 * r := by
      conv_lhs => rw [show z = y * (y⁻¹ * z) by group]
      exact (hS.cayleyWordLength_mul_le _ _).trans (Nat.add_le_add_left hdist _)
    have h1_zj : (Group.cayleyWordLength S (z * ξ ^ j) : ℝ) <
        (Group.cayleyWordLength S y : ℝ) + 5 * (r : ℝ) := by
      exact_mod_cast (show Group.cayleyWordLength S (z * ξ ^ j) <
        Group.cayleyWordLength S y + 5 * r by omega)
    have hdy_zj' : (Group.cayleyWordLength S (y⁻¹ * (z * ξ ^ j)) : ℝ) ≤
        4 * (r : ℝ) + (Group.cayleyWordLength S ξ : ℝ) := by exact_mod_cast hdy_zj
    have hmax : max
        ((Group.cayleyWordLength S (y * ξ ^ i) : ℝ) +
          (Group.cayleyWordLength S (y⁻¹ * (z * ξ ^ j)) : ℝ))
        ((Group.cayleyWordLength S (z * ξ ^ j) : ℝ) + (Group.cayleyWordLength S ξ : ℝ)) ≤
        (Group.cayleyWordLength S y : ℝ) + 5 * (r : ℝ) + (Group.cayleyWordLength S ξ : ℝ) :=
      max_le (by linarith) (by linarith)
    linarith [hδ.nonneg, Nat.cast_nonneg (α := ℝ) r]
  set g₀ : Γ := v⁻¹ * ξ
  have hv_len : Group.cayleyWordLength S v ≤ maxK := hlen_K_le v hvK
  have hv_lt_r : Group.cayleyWordLength S v < r := by omega
  have hg₀_inf : ¬ IsOfFinOrder g₀ := fun hfin ↦ by
    let H₀ : Subgroup Γ := Subgroup.zpowers g₀
    have hcard_pos : 0 < Nat.card H₀ := (Nat.card_zpowers g₀).symm ▸ orderOf_pos_iff.mpr hfin
    have _ : Finite H₀ := Nat.finite_of_card_ne_zero hcard_pos.ne'
    let S_orb : Set Γ := (H₀ : Set Γ) ∪ ((· * v⁻¹) '' (H₀ : Set Γ))
    have hS_orb_fin : S_orb.Finite :=
      (Set.toFinite (H₀ : Set Γ)).union ((Set.toFinite (H₀ : Set Γ)).image _)
    obtain ⟨θ, hθ_mem_fin, hθ_max⟩ := hS_orb_fin.toFinset.exists_max_image
      (Group.cayleyWordLength S) ⟨1, hS_orb_fin.mem_toFinset.mpr (.inl H₀.one_mem)⟩
    have hθ_max' : ∀ u ∈ S_orb, Group.cayleyWordLength S u ≤ Group.cayleyWordLength S θ :=
      fun u hu ↦ hθ_max u (hS_orb_fin.mem_toFinset.mpr hu)
    rcases hS_orb_fin.mem_toFinset.mp hθ_mem_fin with hθH | ⟨h, hhH, rfl⟩
    · have hx₁S : θ * v⁻¹ ∈ S_set := by
        refine ⟨1, .inr rfl, ?_⟩; rw [zpow_one, show θ * v⁻¹ * ξ = θ * g₀ by dsimp only [g₀]; group]
        have h1 := hθ_max' (θ * g₀) (.inl (H₀.mul_mem hθH (Subgroup.mem_zpowers g₀)))
        have h2 : Group.cayleyWordLength S θ ≤
            Group.cayleyWordLength S (θ * v⁻¹) + Group.cayleyWordLength S v := by
          simpa using hS.cayleyWordLength_mul_le (θ * v⁻¹) v
        omega
      have hx₂S : θ ∈ S_set := by
        refine ⟨-1, .inl rfl, ?_⟩; rw [zpow_neg_one]
        have hrew : θ * ξ⁻¹ = (θ * g₀⁻¹) * v⁻¹ := by dsimp only [g₀]; group
        have h1 := hθ_max' (θ * ξ⁻¹)
          (hrew ▸ .inr ⟨θ * g₀⁻¹, H₀.mul_mem hθH (H₀.inv_mem (Subgroup.mem_zpowers g₀)), rfl⟩)
        omega
      have hd_le : Group.cayleyWordLength S (θ⁻¹ * (θ * v⁻¹)) ≤ 4 * r := by
        rw [show θ⁻¹ * (θ * v⁻¹) = v⁻¹ by group, hS.cayleyWordLength_inv]; omega
      exact hv1 (inv_eq_one.mp (mul_left_cancel ((hS_sep hx₂S hx₁S hd_le).symm.trans
        (mul_one θ).symm)))
    · dsimp only at hθ_max'
      have hy₁S : h * v⁻¹ ∈ S_set := by
        refine ⟨1, .inr rfl, ?_⟩; rw [zpow_one, show h * v⁻¹ * ξ = h * g₀ by dsimp only [g₀]; group]
        have h1 := hθ_max' (h * g₀) (.inl (H₀.mul_mem hhH (Subgroup.mem_zpowers g₀))); omega
      have hy₂S : h ∈ S_set := by
        refine ⟨-1, .inl rfl, ?_⟩; rw [zpow_neg_one]
        have hrew : h * ξ⁻¹ = (h * g₀⁻¹) * v⁻¹ := by dsimp only [g₀]; group
        have h1 := hθ_max' (h * ξ⁻¹)
          (hrew ▸ .inr ⟨h * g₀⁻¹, H₀.mul_mem hhH (H₀.inv_mem (Subgroup.mem_zpowers g₀)), rfl⟩)
        have h2 : Group.cayleyWordLength S (h * v⁻¹) ≤
            Group.cayleyWordLength S h + Group.cayleyWordLength S v :=
          (hS.cayleyWordLength_inv v) ▸ hS.cayleyWordLength_mul_le h v⁻¹
        omega
      have hd_le : Group.cayleyWordLength S ((h * v⁻¹)⁻¹ * h) ≤ 4 * r := by
        rw [show (h * v⁻¹)⁻¹ * h = v by group]; omega
      exact hv1 (inv_eq_one.mp (mul_left_cancel ((hS_sep hy₁S hy₂S hd_le).trans
        (mul_one h).symm)))
  have hC_mul : ∀ s ∈ C_set, s * g₀ ∈ C_set := fun s hs ↦ by
    have hsv_not : s * v⁻¹ ∉ S_set := fun hsv ↦ by
      have hd : Group.cayleyWordLength S (s⁻¹ * (s * v⁻¹)) ≤ 4 * r := by
        rw [show s⁻¹ * (s * v⁻¹) = v⁻¹ by group, hS.cayleyWordLength_inv]; omega
      exact hv1 (inv_eq_one.mp (mul_left_cancel ((hS_sep (hC_sub_S hs) hsv hd).symm.trans
        (mul_one s).symm)))
    have hsv_ge : Group.cayleyWordLength S (s * v⁻¹) + r ≤
        Group.cayleyWordLength S (s * v⁻¹ * ξ) := by
      by_contra! hlt; exact hsv_not ⟨1, .inr rfl, by simpa [zpow_one, mul_assoc] using hlt⟩
    change Group.cayleyWordLength S (s * g₀ * ξ⁻¹) < Group.cayleyWordLength S (s * g₀) + r
    rw [show s * g₀ * ξ⁻¹ = s * v⁻¹ by dsimp only [g₀]; group,
      show s * g₀ = s * v⁻¹ * ξ by dsimp only [g₀]; group]; omega
  obtain ⟨T_C, hTC_sub, hTC_cov, hTC_disj, hTC_ne⟩ :=
    Group.exists_disjoint_pair_partition_of_mul_subset hC_mul
      (.inr (orderOf_eq_zero_iff.mpr hg₀_inf))
  let F : Set Γ := K ∪ {ξ}; let A : Set Γ := ⋃ s ∈ T_C, (s * v⁻¹) • F
  have hC_sub_A : C_set ⊆ A := fun x hx ↦ by
    rw [hTC_cov, Set.mem_iUnion₂] at hx; obtain ⟨s, hs, hxs | hxs⟩ := hx
    · exact hxs ▸ Set.mem_iUnion₂.mpr ⟨s, hs, v, .inl hvK, by change (s * v⁻¹) * v = s; group⟩
    · exact (Set.mem_singleton_iff.mp hxs) ▸ Set.mem_iUnion₂.mpr ⟨s, hs, ξ, .inr rfl,
        by change (s * v⁻¹) * ξ = s * g₀; dsimp only [g₀]; group⟩
  have hA_no_cross : ∀ {s₁ s₂ k : Γ}, s₁ ∈ T_C → s₂ ∈ T_C → k ∈ K →
      s₁ * v⁻¹ * k ≠ s₂ * v⁻¹ * ξ := fun {s₁ s₂ k} hs₁ hs₂ hk heq ↦ by
    have ht₂C : s₂ * g₀ ∈ C_set := hC_mul s₂ (hTC_sub hs₂)
    have hrel : s₁⁻¹ * (s₂ * g₀) = v⁻¹ * k :=
      (by dsimp only [g₀]; group : s₁⁻¹ * (s₂ * g₀) = s₁⁻¹ * (s₂ * v⁻¹ * ξ)).trans
        (by rw [← heq]; group)
    have hd : Group.cayleyWordLength S (s₁⁻¹ * (s₂ * g₀)) ≤ 4 * r := by
      rw [hrel]; have h1 := hS.cayleyWordLength_mul_le v⁻¹ k
      rw [hS.cayleyWordLength_inv v] at h1; have hk1 := hlen_K_le k hk; omega
    have hs_eq : s₁ = s₂ * g₀ := hS_sep (hC_sub_S (hTC_sub hs₁)) (hC_sub_S ht₂C) hd
    by_cases hs12 : s₁ = s₂
    · subst hs12; exact hTC_ne s₁ hs₁ hs_eq.symm
    · exact Set.disjoint_left.mp (hTC_disj hs₁ hs₂ hs12) (.inl rfl) (.inr hs_eq)
  have hA_eq : ∀ {s₁ s₂ : Γ}, s₁ ∈ T_C → s₂ ∈ T_C →
      ∀ {f₁ f₂ : Γ}, f₁ ∈ F → f₂ ∈ F → (s₁ * v⁻¹) * f₁ = (s₂ * v⁻¹) * f₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ f₁ f₂ hf₁ hf₂ heq
    rcases hf₁ with hf₁K | hf₁_eq <;> rcases hf₂ with hf₂K | hf₂_eq
    · refine hS_sep (hC_sub_S (hTC_sub hs₁)) (hC_sub_S (hTC_sub hs₂)) ?_
      have hrel : s₁⁻¹ * s₂ = v⁻¹ * f₁ * f₂⁻¹ * v :=
        (by group : s₁⁻¹ * s₂ = s₁⁻¹ * ((s₂ * v⁻¹ * f₂) * f₂⁻¹ * v)).trans (by rw [← heq]; group)
      rw [hrel]
      have h1 := hS.cayleyWordLength_mul_le (v⁻¹ * f₁ * f₂⁻¹) v
      have h2 := hS.cayleyWordLength_mul_le (v⁻¹ * f₁) f₂⁻¹
      have h3 := hS.cayleyWordLength_mul_le v⁻¹ f₁
      rw [hS.cayleyWordLength_inv f₂] at h2; rw [hS.cayleyWordLength_inv v] at h3
      have hk1 := hlen_K_le f₁ hf₁K; have hk2 := hlen_K_le f₂ hf₂K; omega
    · rw [Set.mem_singleton_iff] at hf₂_eq; subst f₂; exact (hA_no_cross hs₁ hs₂ hf₁K heq).elim
    · rw [Set.mem_singleton_iff] at hf₁_eq; subst f₁; exact (hA_no_cross hs₂ hs₁ hf₂K heq.symm).elim
    · rw [Set.mem_singleton_iff] at hf₁_eq hf₂_eq; subst f₁ f₂
      exact mul_right_cancel (mul_right_cancel heq)
  let rem := greedyRem S A F ξ; let IdxB : Type _ := {n : ℕ // (rem n).Nonempty}
  let xSeq : IdxB → Γ := fun i ↦ minWordElem S (rem i.1) i.2
  let cB : IdxB → Γ := fun i ↦ xSeq i * ξ⁻¹
  have hxSeq_mem : ∀ i : IdxB, xSeq i ∈ rem i.1 := fun i ↦ minWordElem_mem S i.2
  have hxSeq_notA : ∀ i : IdxB, xSeq i ∉ A := fun i ↦
    ((antitone_greedyRem S A F ξ (Nat.zero_le i.1)) (hxSeq_mem i)).2
  have hxSeq_notC : ∀ i : IdxB, Group.cayleyWordLength S (xSeq i) + r ≤
      Group.cayleyWordLength S (xSeq i * ξ⁻¹) := fun i ↦ by
    by_contra! hlt; exact hxSeq_notA i (hC_sub_A hlt)
  have hcB_mem_S : ∀ i : IdxB, cB i ∈ S_set := fun i ↦ by
    refine ⟨1, .inr rfl, ?_⟩; rw [zpow_one, show cB i * ξ = xSeq i by dsimp only [cB]; group]
    have hge := hxSeq_notC i
    change Group.cayleyWordLength S (xSeq i) < Group.cayleyWordLength S (xSeq i * ξ⁻¹) + r; omega
  have hxSeq_ne_of_lt : ∀ {i j : IdxB}, i.1 < j.1 → xSeq i ≠ xSeq j := fun {i j} hij heq ↦
    notMem_greedyRem_succ_of_mem_smul S A F ξ i.2
      (heq ▸ ⟨ξ, .inr rfl, by change cB i * ξ = xSeq i; dsimp only [cB]; group⟩)
      (antitone_greedyRem S A F ξ (Nat.succ_le_of_lt hij) (hxSeq_mem j))
  have hxSeq_len_mono : ∀ {i j : IdxB}, i.1 ≤ j.1 →
      Group.cayleyWordLength S (xSeq i) ≤ Group.cayleyWordLength S (xSeq j) := fun {i j} hij ↦
    cayleyWordLength_minWordElem_le S i.2 (antitone_greedyRem S A F ξ hij (hxSeq_mem j))
  have hcov_B : Set.univ \ A ⊆ ⋃ i : IdxB, (cB i) • F := fun y hy ↦ by
    by_contra hy_not; rw [Set.mem_iUnion] at hy_not; push Not at hy_not
    have hy_all : ∀ k : ℕ, y ∈ rem k := fun k ↦ by
      induction k with
      | zero => exact hy
      | succ k ih =>
        change y ∈ (if h : (rem k).Nonempty then
          rem k \ (((minWordElem S (rem k) h) * ξ⁻¹) • F) else ∅)
        split_ifs with h <;> [exact ⟨ih, hy_not ⟨k, h⟩⟩; exact False.elim (h ⟨y, ih⟩)]
    have hball : ∀ k : ℕ, xSeq ⟨k, ⟨y, hy_all k⟩⟩ ∈
        Group.cayleyBall S (Group.cayleyWordLength S y) := fun k ↦
      hS.cayleyWordLength_le_iff.mp (cayleyWordLength_minWordElem_le S ⟨y, hy_all k⟩ (hy_all k))
    have _ : Finite (Group.cayleyBall S (Group.cayleyWordLength S y)) :=
      (Group.finite_cayleyBall hS.finite _).to_subtype
    obtain ⟨k₁, k₂, hk12, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ ↦ (⟨xSeq ⟨k, ⟨y, hy_all k⟩⟩, hball k⟩ :
        Group.cayleyBall S (Group.cayleyWordLength S y)))
    rcases lt_or_gt_of_ne hk12 with hlt | hgt
    · exact hxSeq_ne_of_lt (i := ⟨k₁, ⟨y, hy_all k₁⟩⟩) (j := ⟨k₂, ⟨y, hy_all k₂⟩⟩) hlt
        (congrArg Subtype.val heq)
    · exact hxSeq_ne_of_lt (i := ⟨k₂, ⟨y, hy_all k₂⟩⟩) (j := ⟨k₁, ⟨y, hy_all k₁⟩⟩) hgt
        (congrArg Subtype.val heq).symm
  have hB_eq_of_lt : ∀ {i j : IdxB}, i.1 < j.1 →
      ∀ {f₁ f₂ : Γ}, f₁ ∈ F → f₂ ∈ F → cB i * f₁ ≠ cB j * f₂ := by
    intro i j hij f₁ f₂ hf₁ hf₂ heq
    rcases hf₁ with hf₁K | hf₁_eq <;> rcases hf₂ with hf₂K | hf₂_eq
    · refine hxSeq_ne_of_lt hij (mul_right_cancel (hS_sep (hcB_mem_S i) (hcB_mem_S j) ?_))
      have hrel : (cB i)⁻¹ * cB j = f₁ * f₂⁻¹ :=
        (by group : (cB i)⁻¹ * cB j = (cB i)⁻¹ * ((cB j * f₂) * f₂⁻¹)).trans (by rw [← heq]; group)
      rw [hrel]; have h1 := hS.cayleyWordLength_mul_le f₁ f₂⁻¹
      rw [hS.cayleyWordLength_inv f₂] at h1
      have hk1 := hlen_K_le f₁ hf₁K; have hk2 := hlen_K_le f₂ hf₂K; omega
    · rw [Set.mem_singleton_iff] at hf₂_eq; subst f₂
      have hj_eq : xSeq j = cB i * f₁ := (by dsimp only [cB]; group : xSeq j = cB j * ξ).trans
        heq.symm
      exact notMem_greedyRem_succ_of_mem_smul S A F ξ i.2 (hj_eq ▸ ⟨f₁, .inl hf₁K, rfl⟩)
        (antitone_greedyRem S A F ξ (Nat.succ_le_of_lt hij) (hxSeq_mem j))
    · rw [Set.mem_singleton_iff] at hf₁_eq; subst f₁
      have hi_eq : xSeq i = cB j * f₂ := (by dsimp only [cB]; group : xSeq i = cB i * ξ).trans heq
      have htri : Group.cayleyWordLength S (xSeq j * ξ⁻¹) ≤
          Group.cayleyWordLength S (xSeq i) + Group.cayleyWordLength S f₂ := by
        rw [show xSeq j * ξ⁻¹ = (cB j * f₂) * f₂⁻¹ by dsimp only [cB]; group, ← hi_eq,
          ← hS.cayleyWordLength_inv f₂]
        exact hS.cayleyWordLength_mul_le (xSeq i) f₂⁻¹
      have hj_ge := hxSeq_notC j; have hmono := hxSeq_len_mono hij.le
      have hk2 := hlen_K_le f₂ hf₂K; omega
    · rw [Set.mem_singleton_iff] at hf₁_eq hf₂_eq; subst f₁ f₂
      exact hxSeq_ne_of_lt hij (mul_right_cancel (by simpa only [cB, mul_assoc] using heq))
  have hcB_ne_C : ∀ (i : IdxB) {u : Γ}, u ∈ C_set → cB i ≠ u := fun i {u} hu hcu ↦ by
    have hx_eq : xSeq i = u * ξ := (by dsimp only [cB]; group : xSeq i = cB i * ξ).trans
      (congrArg (· * ξ) hcu)
    have hu_pos : Group.cayleyWordLength S u + r ≤ Group.cayleyWordLength S (u * ξ) := by
      by_contra! hlt; exact hno_both u ⟨hlt, hu⟩
    have hi_ge := hxSeq_notC i; rw [hx_eq, show u * ξ * ξ⁻¹ = u by group] at hi_ge; omega
  have hBA_disj : ∀ (i : IdxB) {s : Γ}, s ∈ T_C →
      ∀ {f₁ f₂ : Γ}, f₁ ∈ F → f₂ ∈ F → cB i * f₁ ≠ (s * v⁻¹) * f₂ := by
    intro i s hs f₁ f₂ hf₁ hf₂ heq
    rcases hf₁ with hf₁K | hf₁_eq
    · rcases hf₂ with hf₂K | hf₂_eq
      · refine hcB_ne_C i (hTC_sub hs) (hS_sep (hcB_mem_S i) (hC_sub_S (hTC_sub hs)) ?_)
        have hrel : (cB i)⁻¹ * s = f₁ * f₂⁻¹ * v :=
          (by group : (cB i)⁻¹ * s = (cB i)⁻¹ * ((s * v⁻¹ * f₂) * f₂⁻¹ * v)).trans
            (by rw [← heq]; group)
        rw [hrel]; have h1 := hS.cayleyWordLength_mul_le (f₁ * f₂⁻¹) v
        have h2 := hS.cayleyWordLength_mul_le f₁ f₂⁻¹; rw [hS.cayleyWordLength_inv f₂] at h2
        have hk1 := hlen_K_le f₁ hf₁K; have hk2 := hlen_K_le f₂ hf₂K; omega
      · rw [Set.mem_singleton_iff] at hf₂_eq; subst f₂
        have htC : s * g₀ ∈ C_set := hC_mul s (hTC_sub hs)
        refine hcB_ne_C i htC (hS_sep (hcB_mem_S i) (hC_sub_S htC) ?_)
        have hrel : (cB i)⁻¹ * (s * g₀) = f₁ :=
          (by dsimp only [g₀]; group : (cB i)⁻¹ * (s * g₀) = (cB i)⁻¹ * (s * v⁻¹ * ξ)).trans
            (by rw [← heq]; group)
        rw [hrel]; have hk1 := hlen_K_le f₁ hf₁K; omega
    · rw [Set.mem_singleton_iff] at hf₁_eq; subst f₁
      have hx_eq : xSeq i = (s * v⁻¹) * f₂ :=
        (by dsimp only [cB]; group : xSeq i = cB i * ξ).trans heq
      exact hxSeq_notA i (hx_eq ▸ Set.mem_iUnion₂.mpr ⟨s, hs, f₂, hf₂, rfl⟩)
  let Centers : Set Γ := ((· * v⁻¹) '' T_C) ∪ Set.range cB
  have hF_fin : F.Finite := hK_fin.union (Set.finite_singleton ξ)
  have hξ_ne_one : ξ ≠ 1 := fun h1 ↦ by
    rw [h1, Group.cayleyWordLength_one, Nat.cast_zero] at hξ_big
    linarith [hδ.nonneg, Nat.cast_nonneg (α := ℝ) r]
  have hF_ncard : 2 ≤ F.ncard := by
    have hsub : ({1, ξ} : Set Γ) ⊆ F := by rintro x (rfl | rfl) <;> [exact .inl h1K; exact .inr rfl]
    exact (Set.ncard_pair hξ_ne_one.symm) ▸ Set.ncard_le_ncard hsub hF_fin
  refine ⟨ξ, hF_fin, hF_ncard, Centers, isTilingCenterSet_iff.mpr ⟨fun g ↦ ?_,
    fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩⟩
  · by_cases hgA : g ∈ A
    · exact let ⟨s, hs, f, hf, hsf⟩ := Set.mem_iUnion₂.mp hgA
        ⟨s * v⁻¹, .inl ⟨s, hs, rfl⟩, f, hf, hsf⟩
    · exact let ⟨i, f, hf, hif⟩ := Set.mem_iUnion.mp (hcov_B ⟨Set.mem_univ g, hgA⟩)
        ⟨cB i, .inr ⟨i, rfl⟩, f, hf, hif⟩
  · have hc_eq : c₁ = c₂ := by
      rcases hc₁ with ⟨s₁, hs₁, rfl⟩ | ⟨i, rfl⟩ <;> rcases hc₂ with ⟨s₂, hs₂, rfl⟩ | ⟨j, rfl⟩
      · rw [hA_eq hs₁ hs₂ hf₁ hf₂ heq]
      · exact (hBA_disj j hs₁ hf₂ hf₁ heq.symm).elim
      · exact (hBA_disj i hs₂ hf₁ hf₂ heq).elim
      · rcases lt_trichotomy i.1 j.1 with hlt | hij_eq | hgt
        · exact (hB_eq_of_lt hlt hf₁ hf₂ heq).elim
        · rw [Subtype.ext hij_eq]
        · exact (hB_eq_of_lt hgt hf₂ hf₁ heq.symm).elim
    subst hc_eq; exact ⟨rfl, mul_left_cancel heq⟩

/-- In non-elementary word-hyperbolic `Γ` without nontrivial finite normal subgroups, every
nonempty finite `K ⊆ Γ` extends to a tile `K ∪ {ξ}`. -/
theorem exists_isTile_union_singleton {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥)
    {K : Set Γ} (hK_fin : K.Finite) (hK_ne : K.Nonempty) : ∃ ξ : Γ, IsTile (K ∪ {ξ}) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ((Set.ncard_pos hK_fin).mpr hK_ne)) with hcard1 | hcard2
  · obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp hcard1.symm
    obtain ⟨S, _, htop, hall_inf⟩ := hΓ.exists_finite_closure_eq_top_not_isOfFinOrder
    obtain ⟨x, hxS⟩ : S.Nonempty := by
      by_contra hS_emp; rw [Set.not_nonempty_iff_eq_empty.mp hS_emp, Subgroup.closure_empty] at htop
      have _ : Subsingleton Γ := ⟨fun a b ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)).trans
        (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)).symm⟩
      exact Group.not_isNonElementaryWordHyperbolic_of_finite Γ hΓ
    have hx_inf : ¬ IsOfFinOrder x := hall_inf x hxS
    refine ⟨u * x, ?_⟩; rw [Set.singleton_union]
    exact (isTile_pair_iff fun h : u = u * x ↦ hx_inf
      ((mul_left_cancel ((mul_one u).trans h).symm) ▸ IsOfFinOrder.one)).mpr
      (.inl (by simpa using hx_inf))
  · obtain ⟨u₀, hu₀K⟩ := hK_ne; let K₀ : Set Γ := u₀⁻¹ • K
    have hK₀_ncard : 2 ≤ K₀.ncard :=
      (Set.ncard_image_of_injective K (mul_right_injective u₀⁻¹)).symm ▸ hcard2
    obtain ⟨v, hvK₀, hv1⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < K₀.ncard) (1 : Γ)
    obtain ⟨ξ₀, hTile₀⟩ := exists_isTile_union_singleton_of_one_and_ne_one_mem hΓ hNoFinNorm
      (hK_fin.map _) ⟨u₀, hu₀K, inv_mul_cancel u₀⟩ hvK₀ hv1
    refine ⟨u₀ * ξ₀, ?_⟩
    exact (by rw [Set.smul_set_union, smul_inv_smul, Set.smul_set_singleton, smul_eq_mul] :
      u₀ • (K₀ ∪ {ξ₀}) = K ∪ {u₀ * ξ₀}) ▸ hTile₀.smul u₀

/-- Unconditional `Group.IsLeftTile` counterpart of `exists_isTile_union_singleton` holding for
all finite subsets `K ⊆ Γ` including `K = ∅`. -/
theorem exists_isLeftTile_union_singleton {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥)
    {K : Set Γ} (hK_fin : K.Finite) : ∃ ξ : Γ, Group.IsLeftTile (K ∪ {ξ}) := by
  by_cases hK_ne : K.Nonempty
  · exact let ⟨ξ, hTile⟩ := exists_isTile_union_singleton hΓ hNoFinNorm hK_fin hK_ne
      ⟨ξ, hTile.isLeftTile⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]
    exact ⟨1, by rw [Set.empty_union]; exact Group.isLeftTile_singleton 1⟩

/-- Sharpness counterexample for `K = ∅`: `FreeGroup (Fin 2)` is non-elementary word-hyperbolic
without nontrivial finite normal subgroups, yet no `ξ` makes `∅ ∪ {ξ}` an `IsTile`. -/
theorem not_exists_isTile_empty_union_singleton_freeGroup_two :
    Group.IsNonElementaryWordHyperbolic (FreeGroup (Fin 2)) ∧
      (∀ H : Subgroup (FreeGroup (Fin 2)), H.Normal → Finite H → H = ⊥) ∧
      ¬ ∃ ξ : FreeGroup (Fin 2), IsTile ((∅ : Set (FreeGroup (Fin 2))) ∪ {ξ}) :=
  ⟨Group.isNonElementaryWordHyperbolic_freeGroup_fin_two,
    finite_subgroup_eq_bot_freeGroup_fin_two, fun ⟨ξ, hTile⟩ ↦
      not_isTile_singleton ξ (Set.empty_union {ξ} ▸ hTile)⟩

/-- Every non-elementary word-hyperbolic group without nontrivial finite normal subgroups satisfies
`HasPropertyP`. -/
theorem hasPropertyP_of_isNonElementaryWordHyperbolic_of_no_finite_normal {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ)
    (hNoFinNorm : ∀ H : Subgroup Γ, H.Normal → Finite H → H = ⊥) : HasPropertyP Γ :=
  (hasPropertyP_def Γ).mpr fun K hK_fin ↦
    let ⟨ξ, hTile⟩ := exists_isTile_union_singleton hΓ hNoFinNorm
      (hK_fin.insert 1) (Set.insert_nonempty 1 K)
    ⟨insert (1 : Γ) K ∪ {ξ}, (Set.subset_insert 1 K).trans Set.subset_union_left, hTile⟩
end SingleElementTileExtension

/-! ### 4. Property `(P)` for All Non-Elementary and General Word-Hyperbolic Groups -/

section AllWordHyperbolicGroups
private lemma image_cayleyBall_quotient {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    (S : Set Γ) (n : ℕ) : (QuotientGroup.mk' N) '' Group.cayleyBall S n =
      Group.cayleyBall ((QuotientGroup.mk' N) '' S) n := by
  induction n with
  | zero => rw [Group.cayleyBall_zero, Group.cayleyBall_zero, Set.image_singleton, map_one]
  | succ n ih =>
    rw [Group.cayleyBall_succ, Group.cayleyBall_succ, ← ih]; ext q; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_mul (QuotientGroup.mk' N) a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul (QuotientGroup.mk' N) a b⟩
private lemma isFiniteSymmGenSet_quotient_image {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    Group.IsFiniteSymmGenSet ((QuotientGroup.mk' N) '' S) := by
  refine ⟨hS.finite.image _, ⟨1, hS.one_mem, map_one _⟩, ?_, ?_⟩
  · ext q; simp only [Set.mem_inv, Set.mem_image]; constructor
    · rintro ⟨x, hx, hxq⟩
      exact ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv], by rw [map_inv, hxq, inv_inv]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv], by rw [map_inv]⟩
  · rw [← MonoidHom.map_closure, hS.closure_eq_top,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
private lemma isNonElementaryWordHyperbolic_quotient_of_finite {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) (H₁ : Subgroup Γ) [H₁.Normal] [Finite H₁] :
    Group.IsNonElementaryWordHyperbolic (Γ ⧸ H₁) := by
  classical
  obtain ⟨S, hS, hne_S⟩ := hΓ; let π : Γ →* Γ ⧸ H₁ := QuotientGroup.mk' H₁
  let Sbar : Set (Γ ⧸ H₁) := π '' S; let _ : Fintype H₁ := Fintype.ofFinite H₁
  have hSbar : Group.IsFiniteSymmGenSet Sbar := isFiniteSymmGenSet_quotient_image H₁ hS
  let D : ℕ := Finset.univ.sup fun h : H₁ ↦ Group.cayleyWordLength S h.1
  have hlen_up : ∀ g : Γ, Group.cayleyWordLength Sbar (π g) ≤ Group.cayleyWordLength S g :=
    fun g ↦ Group.cayleyWordLength_le_of_mem
      (image_cayleyBall_quotient H₁ S _ ▸ ⟨g, hS.mem_cayleyBall_cayleyWordLength g, rfl⟩)
  have hlen_lo : ∀ g : Γ, Group.cayleyWordLength S g ≤ Group.cayleyWordLength Sbar (π g) + D :=
    fun g ↦ by
      obtain ⟨g', hg', hπ_eq⟩ : π g ∈ π '' Group.cayleyBall S (Group.cayleyWordLength Sbar (π g)) :=
        image_cayleyBall_quotient H₁ S _ ▸ hSbar.mem_cayleyBall_cayleyWordLength (π g)
      conv_lhs => rw [show g = g' * (g'⁻¹ * g) by group]
      exact (hS.cayleyWordLength_mul_le _ _).trans (Nat.add_le_add
        (Group.cayleyWordLength_le_of_mem hg')
        (Finset.le_sup (f := fun k : H₁ ↦ Group.cayleyWordLength S k.1)
          (Finset.mem_univ ⟨_, QuotientGroup.eq.mp hπ_eq⟩)))
  have hqi : @Metric.IsQuasiIsometry Γ (Γ ⧸ H₁)
      hS.wordMetricSpace.toPseudoMetricSpace hSbar.wordMetricSpace.toPseudoMetricSpace
      1 (D : ℝ) π := ⟨⟨le_rfl, Nat.cast_nonneg D, fun x y ↦ by
    change (1⁻¹ : ℝ) * (Group.cayleyWordDist S x y : ℝ) - (D : ℝ) ≤
        (Group.cayleyWordDist Sbar (π x) (π y) : ℝ) ∧
      (Group.cayleyWordDist Sbar (π x) (π y) : ℝ) ≤ 1 * (Group.cayleyWordDist S x y : ℝ) + (D : ℝ)
    rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, ← map_inv, ← map_mul, inv_one, one_mul]
    have hu : (Group.cayleyWordLength Sbar (π (x⁻¹ * y)) : ℝ) ≤
        (Group.cayleyWordLength S (x⁻¹ * y) : ℝ) := by exact_mod_cast hlen_up (x⁻¹ * y)
    have hl : (Group.cayleyWordLength S (x⁻¹ * y) : ℝ) ≤
        (Group.cayleyWordLength Sbar (π (x⁻¹ * y)) : ℝ) + (D : ℝ) := by
      exact_mod_cast hlen_lo (x⁻¹ * y)
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) D]⟩⟩, fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H₁ q
    exact ⟨x, by change (Group.cayleyWordDist Sbar (π x) (π x) : ℝ) ≤ (D : ℝ)
                 rw [Group.cayleyWordDist_self, Nat.cast_zero]; exact Nat.cast_nonneg D⟩⟩
  exact ⟨Sbar, hSbar, (@Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff Γ (Γ ⧸ H₁)
    hS.wordMetricSpace.toPseudoMetricSpace hSbar.wordMetricSpace.toPseudoMetricSpace
    hS.isRoughlyGeodesic hSbar.isRoughlyGeodesic 1 (D : ℝ) π hqi).mp hne_S⟩

/-- **Property `(P)` for All Non-Elementary Word-Hyperbolic Groups**: every non-elementary
word-hyperbolic group `Γ` satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_isNonElementaryWordHyperbolic {Γ : Type*} [Group Γ]
    (hΓ : Group.IsNonElementaryWordHyperbolic Γ) : HasPropertyP Γ := by
  have hΓ' := hΓ; obtain ⟨S, hS, _⟩ := hΓ'
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hΓ.isWordHyperbolicGroup
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  have hne : MulAction.IsNonelementary Γ o := hΓ.isNonelementary_mulCayley hS
  let H₁ : Subgroup Γ := MulAction.limitSetPointwiseStabilizer Γ o
  have _ : Finite H₁ := MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer hne
  have hQ_no_fin : ∀ Nbar : Subgroup (Γ ⧸ H₁), Nbar.Normal → Finite Nbar → Nbar = ⊥ := by
    intro Nbar hNbar_norm hNbar_fin
    let π : Γ →* Γ ⧸ H₁ := QuotientGroup.mk' H₁; let N : Subgroup Γ := Nbar.comap π
    have _ : N.Normal := ⟨fun n hn g ↦ by
      change π (g * n * g⁻¹) ∈ Nbar
      simpa only [map_mul, map_inv] using hNbar_norm.conj_mem (π n) hn (π g)⟩
    let ψ : N →* Nbar := ⟨⟨fun x ↦ ⟨π x.1, x.2⟩, Subtype.ext (map_one π)⟩,
      fun x y ↦ Subtype.ext (map_mul π x.1 y.1)⟩
    have hker_fin : Finite ψ.ker := Finite.of_injective
      (fun x : ψ.ker ↦ (⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩ :
        H₁)) fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : H₁ → Γ) h))
    have _ : Finite (N ⧸ ψ.ker) :=
      @Finite.of_injective (N ⧸ ψ.ker) Nbar hNbar_fin _ (QuotientGroup.kerLift_injective ψ)
    have _ : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hN_le : N ≤ H₁ := MulAction.IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal
      hne N ((Subgroup.finite_iff_finite_and_finiteIndex ψ.ker).mpr ⟨hker_fin, inferInstance⟩)
    rw [eq_bot_iff]; intro q hq; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H₁ q
    exact (QuotientGroup.eq_one_iff g).mpr (hN_le hq)
  have _ : Nontrivial Γ := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact Group.not_isNonElementaryWordHyperbolic_of_finite Γ hΓ
  exact hasPropertyP_of_hasTilingProperty_normal_quotient (Group.hasTilingProperty_of_finite H₁)
    (hasPropertyP_of_isNonElementaryWordHyperbolic_of_no_finite_normal
      (isNonElementaryWordHyperbolic_quotient_of_finite hΓ H₁) hQ_no_fin).hasTilingProperty

/-- **Tiling Property for All Word-Hyperbolic Groups**: every word-hyperbolic group `Γ` satisfies
`Group.HasTilingProperty Γ`. -/
theorem hasTilingProperty_of_isWordHyperbolicGroup {Γ : Type*} [Group Γ]
    (hΓ : TauCeti.IsWordHyperbolicGroup Γ) : Group.HasTilingProperty Γ := by
  obtain ⟨_, S, hS, hS_hyp⟩ := hΓ
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp ⟨hS.fg, S, hS, hS_hyp⟩
  have _ : MulAction.IsAcylindrical Γ (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_finite_gen hS.finite hS.closure_eq_top
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : Γ)
  by_cases hne : MulAction.IsNonelementary Γ o
  · exact (hasPropertyP_of_isNonElementaryWordHyperbolic
      (Group.isNonElementaryWordHyperbolic_of_isNonelementary_mulCayley hS hne)).hasTilingProperty
  · rw [MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic,
      not_and_or, not_not, not_not] at hne
    rcases hne with hbd | hvc
    · have _ : Finite Γ := finite_of_isBounded_orbit_vertex_one' hS hbd
      exact Group.hasTilingProperty_of_finite Γ
    · obtain ⟨H, _, _, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal Γ
      have _ : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      exact Group.hasTilingProperty_of_normal_quotient
        (Group.hasTilingProperty_of_isCyclic H) (Group.hasTilingProperty_of_finite (Γ ⧸ H))

/-- **Property `(P)` for All Nontrivial Word-Hyperbolic Groups**: every nontrivial word-hyperbolic
group `Γ` satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_isWordHyperbolicGroup {Γ : Type*} [Group Γ] [Nontrivial Γ]
    (hΓ : TauCeti.IsWordHyperbolicGroup Γ) : HasPropertyP Γ :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty Γ).mpr
    ⟨inferInstance, hasTilingProperty_of_isWordHyperbolicGroup hΓ⟩

/-- Explicit finite-subset formulation: if `Γ` is a nontrivial word-hyperbolic group and `K ⊆ Γ` is
finite, then `Γ` admits a tile `F` containing `K`. -/
theorem exists_isTile_superset_of_isWordHyperbolicGroup {Γ : Type*} [Group Γ] [Nontrivial Γ]
    (hΓ : TauCeti.IsWordHyperbolicGroup Γ) {K : Set Γ} (hK : K.Finite) :
    ∃ F : Set Γ, K ⊆ F ∧ IsTile F :=
  (hasPropertyP_def Γ).mp (hasPropertyP_of_isWordHyperbolicGroup hΓ) K hK

/-- Concrete intended-domain non-vacuity witness on `FreeGroup (Fin 2)`. -/
theorem hasPropertyP_freeGroup_fin_two_wordHyperbolic :
    Group.IsNonElementaryWordHyperbolic (FreeGroup (Fin 2)) ∧
      TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) ∧
      (∀ H : Subgroup (FreeGroup (Fin 2)), H.Normal → Finite H → H = ⊥) ∧
      (∃ ξ : FreeGroup (Fin 2),
        IsTile (({1, FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) ∪ {ξ})) ∧
      HasPropertyP (FreeGroup (Fin 2)) ∧ Group.HasTilingProperty (FreeGroup (Fin 2)) := by
  have hne := Group.isNonElementaryWordHyperbolic_freeGroup_fin_two
  have hwh := hne.isWordHyperbolicGroup
  have _ : Nontrivial _ := (hasPropertyP_of_isNonElementaryWordHyperbolic hne).nontrivial
  exact ⟨hne, hwh, finite_subgroup_eq_bot_freeGroup_fin_two,
    exists_isTile_union_singleton hne finite_subgroup_eq_bot_freeGroup_fin_two
      (((Set.finite_singleton _).insert _).insert _) ⟨1, .inl rfl⟩,
    hasPropertyP_of_isWordHyperbolicGroup hwh, hasTilingProperty_of_isWordHyperbolicGroup hwh⟩
end AllWordHyperbolicGroups
end Papers.arxiv_2309_02607
